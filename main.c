// shiro 3DS: chip / noise / ambient synth + step sequencer.
// Everything is controlled with the stylus on the bottom screen.
#include <3ds.h>
#include <citro2d.h>
#include <math.h>
#include <stdio.h>
#include <string.h>

#define RATE 32728.0f
#define SPB 512
#define NBUF 4
#define NSTEP 16
#define MASK 65535
#define NT 4
#define IMIN(a,b) ((a)<(b)?(a):(b))
#define C_BG C2D_Color32(255,255,255,255)
#define C_FG C2D_Color32(0,0,0,255)
#define C_G1 C2D_Color32(243,243,243,255)
#define C_G2 C2D_Color32(228,228,228,255)
#define C_G3 C2D_Color32(190,190,190,255)
#define C_G4 C2D_Color32(110,110,110,255)

enum { PG_SEQ, PG_SND, PG_FX, PG_MOD, PG_MORE, PG_AMB, PG_NOI, PG_SONG };
static const char *TN[NT] = {"LEAD", "HARM", "BASS", "NOISE"};
static const char *TONEN[NT] = {"PULSE", "DETUNE", "SAW", "PITCH"};
static const char *PN[6] = {"VOL", "CUTOFF", "DRIVE", "CRUSH", "DECAY", "TONE"};
static const char *KN[12] = {"C","C#","D","D#","E","F","F#","G","G#","A","A#","B"};
static const char *SN[6] = {"Major","Minor","Pentatonic","Dorian","Lydian","Phrygian"};
static const char *PRN[3] = {"MELODY", "AMBIENT", "NOISE"};
static const int ROWS[NT] = {8, 8, 8, 6};
static const int BASE[NT] = {60, 48, 36, 0};
static const int SL[6] = {7, 7, 5, 7, 7, 7};
static const int SI[6][7] = {{0,2,4,5,7,9,11},{0,2,3,5,7,8,10},{0,3,5,7,10,0,0},{0,2,3,5,7,9,10},{0,2,4,6,7,9,11},{0,1,3,5,7,8,10}};
static const float DB[6] = {.25f, .14f, .045f, .11f, .6f, .8f};

typedef struct { float p[6]; u16 cell[NSTEP]; int mute; float f1, f2; } Track;
typedef struct { float ph, ph2, f, env; int up; } Voice;
typedef struct { float env, dec, ph, lp, hold; int cnt; } Drum;
typedef struct { float bpm; int scale; float em, ef; float p[NT][6]; } Pre;

static const Pre PR[3] = {
 {112, 1, .25f, .40f, {{.55f,1,0,0,.25f,.4f},{.45f,.8f,0,0,.55f,.3f},{.6f,.6f,0,0,.35f,0},{.5f,1,0,0,.3f,.5f}}},
 {66, 4, .50f, .62f, {{.4f,.7f,0,0,.7f,.2f},{.5f,.5f,0,0,.95f,.5f},{.55f,.4f,0,0,.9f,0},{.3f,.5f,0,0,.8f,.5f}}},
 {150, 5, .35f, .55f, {{.4f,.8f,.7f,.5f,.15f,.9f},{.3f,.6f,.6f,0,.2f,.6f},{.6f,.4f,.9f,0,.4f,1},{.7f,1,.7f,.5f,.5f,.8f}}}
};

static Track tr[NT];
static Voice vc[3];
static Drum dr[6];
static float bpm = 112, echoMix = .25f, echoFb = .4f, master = .8f;
static int key = 9, scale = 1, preset = 0, playing = 0, step = 0, cnt = 0, curStep = -1;
static int page = PG_SEQ, ct = 0;
static float dly[MASK + 1];
static int wp = 0;
static float cdelay[2048];
static int cwp = 0;
static float chorusMix = .0f, chorusDepth = .35f, chorusRate = .22f;
static float flangeMix = .0f, phaserMix = .0f, bitMix = .0f, bitRate = .5f;
static float lfoRate = .18f, lfoDepth = .0f, lfoPhase = 0;
static float droneLevel = .35f, droneNote = .5f, noiseDensity = .55f, noiseColor = .5f;
static int droneOn = 0;
static float scope[SPB];
static float cA[NT], cG[NT], cL[NT], cV[NT], cD[NT];
static u32 rs = 2463534242u;

static inline u32 rnd32(void) { rs ^= rs << 13; rs ^= rs >> 17; rs ^= rs << 5; return rs; }
static inline float rndf(void) { return (rnd32() >> 8) * (2.0f / 16777216.0f) - 1.0f; }
static int rn(int n) { return (int)(rnd32() % (u32)n); }

/* ---------------- Synth ---------------- */
static float hz(int m) { return 440.f * exp2f((m - 69) / 12.f); }
static int midiOf(int t, int r) { int L = SL[scale]; return BASE[t] + key + 12 * (r / L) + SI[scale][r % L]; }
static inline float tri(float p) { return p < .5f ? p * 4 - 1 : 3 - p * 4; }

static void prep(void) {
 for (int t = 0; t < NT; t++) {
  float *p = tr[t].p;
  cA[t] = 0.003f + 0.997f * p[1] * p[1] * p[1];
  cG[t] = p[2] > 0.01f ? 1 + p[2] * 15 : 0;
  cL[t] = p[3] > 0.02f ? exp2f(11 - p[3] * 9.5f) : 0;
  cV[t] = tr[t].mute ? 0 : p[0];
  if (t < 3) cD[t] = expf(-4.6f / (0.05f * exp2f(p[4] * 8) * RATE));
  else cD[t] = 0.3f * powf(10, p[4]);
 }
}

static inline float chain(int t, float x) {
 Track *k = &tr[t];
 k->f1 += cA[t] * (x - k->f1);
 k->f2 += cA[t] * (k->f1 - k->f2);
 x = k->f2;
 if (cG[t] > 0) { x *= cG[t]; x = x / (1 + fabsf(x)) * 1.3f; }
 if (cL[t] > 0) x = floorf(x * cL[t] + .5f) / cL[t];
 return x * cV[t];
}

static float voiceOut(int t) {
 Voice *v = &vc[t];
 if (v->env < .0005f && !v->up) return 0;
 float inc = v->f / RATE, tone = tr[t].p[5], o;
 v->ph += inc; if (v->ph >= 1) v->ph -= 1;
 if (t == 0) o = v->ph < .125f + tone * .375f ? .5f : -.5f;
 else if (t == 1) { v->ph2 += inc * (1 + tone * .012f); if (v->ph2 >= 1) v->ph2 -= 1; o = (tri(v->ph) + tri(v->ph2)) * .3f; }
 else o = (tri(v->ph) * (1 - tone) + (v->ph * 2 - 1) * tone) * .6f;
 if (v->up) { v->env += .01f; if (v->env >= 1) { v->env = 1; v->up = 0; } }
 else if (!(droneOn && t < 3)) v->env *= cD[t];
 return o * v->env;
}

static float drumOut(void) {
 float s = 0, n = rndf() * (.35f + noiseDensity * .9f), tone = tr[3].p[5] * (.35f + noiseColor * .9f);
 for (int i = 0; i < 6; i++) {
  Drum *d = &dr[i];
  if (d->env < .001f) continue;
  float o;
  switch (i) {
   case 0: d->ph += (40 + 160 * d->env * d->env) * (.5f + tone) / RATE; o = sinf(6.2832f * d->ph) * .9f; break;
   case 1: d->ph += (150 + 120 * tone) / RATE; o = n * .45f + sinf(6.2832f * d->ph) * .3f; break;
   case 2: o = (n - d->lp) * .4f; d->lp = n; break;
   case 3: if (--d->cnt <= 0) { d->hold = n; d->cnt = 8 + (int)(rnd32() & 255) * (1 + (int)(tone * 3)); } o = d->hold * .6f; break;
   case 4: o = n * .7f; break;
   default: d->lp += (n - d->lp) * (.02f + .5f * (1 - d->env)); o = d->lp * 2.2f; break;
  }
  s += o * d->env;
  d->env *= d->dec;
 }
 return s;
}

static void playNote(int t, int r) {
 if (t < 3) { vc[t].f = hz(midiOf(t, r)); vc[t].up = 1; }
 else { Drum *d = &dr[r]; d->env = 1; d->ph = 0; d->lp = 0; d->cnt = 0; d->dec = expf(-4.6f / (DB[r] * cD[3] * RATE)); }
}

static void trigger(int s) {
 for (int t = 0; t < NT; t++) {
  u16 c = tr[t].cell[s];
  if (!c || tr[t].mute) continue;
  if (t < 3) { int r = 0; while (!((c >> r) & 1)) r++; playNote(t, r); }
  else for (int r = 0; r < 6; r++) if ((c >> r) & 1) playNote(3, r);
 }
}

static void render(s16 *out, int n) {
 prep();
 int sl = (int)(RATE * 15.0f / bpm);
 int ed = (int)(RATE * 60.0f / bpm * .75f); if (ed > MASK) ed = MASK;
 for (int i = 0; i < n; i++) {
  if (playing && --cnt <= 0) { curStep = step; trigger(step); step = (step + 1) % NSTEP; cnt += sl; }
  float m = 0;
  for (int t = 0; t < 3; t++) m += chain(t, voiceOut(t));
  m += chain(3, drumOut());
  float e = dly[(wp - ed) & MASK];
  dly[wp] = m + e * echoFb;
  wp = (wp + 1) & MASK;
  float o = (m + e * echoMix) * master;
  o = o / (1 + .5f * fabsf(o));
  if (o > 1) o = 1;
  if (o < -1) o = -1;
  out[i] = (s16)(o * 30000); scope[i] = o;
 }
}

/* ---------------- Patterns ---------------- */
static void gen(int m) {
 for (int t = 0; t < NT; t++) memset(tr[t].cell, 0, sizeof tr[t].cell);
 int L = SL[scale], r = IMIN(7, L + rn(L));
 int pr[4] = {0, 5 % L, 3 % L, 4 % L};
 static const int W[7] = {-2,-1,-1,0,1,1,2}, A[4] = {0,2,4,2};
 for (int s = 0; s < NSTEP; s++) {
  int p = pr[s >> 2]; u16 *n = &tr[3].cell[s];
  if (m == 0) {
   if (s % 2 == 0 ? rn(100) < 70 : rn(100) < 18) { r += W[rn(7)]; r = r < 0 ? 0 : r > 7 ? 7 : r; tr[0].cell[s] = 1 << r; }
   if (s % 2 == 0) tr[1].cell[s] = 1 << IMIN(7, p + A[(s >> 1) % 4]);
   if (s % 8 == 0 || (s % 8 == 6 && rn(2))) tr[2].cell[s] = 1 << p;
   if (s % 8 == 0 || (s % 8 == 5 && rn(100) < 40)) *n |= 1;
   if (s % 8 == 4) *n |= 2;
   if (s % 2 == 0 && rn(100) < 85) *n |= 4;
   if (s % 2 && rn(100) < 8) *n |= 8;
   if (s == 0 && rn(100) < 60) *n |= 32;
  } else if (m == 1) {
   if (s % 4 == 0 && rn(100) < 45) { r += (rn(2) ? 1 : -1) * (1 + rn(2)); r = r < 0 ? 0 : r > 7 ? 7 : r; tr[0].cell[s] = 1 << r; }
   if (s % 4 == 0 && rn(100) < 65) tr[1].cell[s] = 1 << IMIN(7, p + A[rn(3)]);
   if (s == 0 || s == 8) tr[2].cell[s] = 1 << p;
   if (s == 0) *n |= 32; else if (rn(100) < 6) *n |= 8;
  } else {
   if (rn(100) < 35) tr[0].cell[s] = 1 << rn(8);
   if (rn(100) < 20) tr[1].cell[s] = 1 << rn(8);
   if (s % 4 == 0) tr[2].cell[s] = 1 << rn(4);
   if (s % 8 == 0) *n |= 1;
   if (rn(100) < 50) *n |= 1 << (1 + rn(5));
   if (s == 0) *n |= 16;
  }
 }
}

static void applyPreset(int i) {
 const Pre *P = &PR[i];
 preset = i; bpm = P->bpm; scale = P->scale; echoMix = P->em; echoFb = P->ef;
 for (int t = 0; t < NT; t++) { memcpy(tr[t].p, P->p[t], sizeof tr[t].p); tr[t].mute = 0; }
 gen(i);
}

static void setCell(int s, int r, int on) {
 u16 *c = &tr[ct].cell[s];
 if (ct < 3) { if (on) *c = 1 << r; else if (*c == (1 << r)) *c = 0; }
 else { if (on) *c |= 1 << r; else *c &= ~(1 << r); }
}

/* ---------------- UI ---------------- */
static C2D_TextBuf tbuf;
static int tDown, tHeld, tx, ty, zone, act = -1;

static void txt(float x, float y, float s, u32 c, const char *str) {
 C2D_Text t; C2D_TextParse(&t, tbuf, str); C2D_TextOptimize(&t);
 C2D_DrawText(&t, C2D_WithColor, x, y, 0.0f, s, s, c);
}
static void txtc(float x, float y, float w, float h, float s, u32 c, const char *str) {
 C2D_Text t; float tw, th;
 C2D_TextParse(&t, tbuf, str); C2D_TextOptimize(&t); C2D_TextGetDimensions(&t, s, s, &tw, &th);
 C2D_DrawText(&t, C2D_WithColor, x + (w - tw) / 2, y + (h - th) / 2, 0.0f, s, s, c);
}
static int inside(float x, float y, float w, float h) { return tx >= x && tx < x + w && ty >= y && ty < y + h; }

static int btn(float x, float y, float w, float h, const char *l, int sel) {
 int in = inside(x, y, w, h);
 u32 bg = sel ? C_FG : (in && tHeld ? C_G3 : C_G1);
 C2D_DrawRectSolid(x + 1, y + 1, 0, w - 2, h - 2, bg);
 txtc(x, y, w, h, .5f, sel ? C_BG : C_FG, l);
 return tDown && in;
}

static int slider(int id, float x, float y, float w, float h, const char *l, float *v, const char *vt) {
 float lx = x + 70, lw = w - 70 - 6; int ch = 0;
 if (tDown && inside(lx - 6, y, lw + 12, h)) act = id;
 if (tHeld && act == id) { float n = (tx - lx) / lw; *v = n < 0 ? 0 : n > 1 ? 1 : n; ch = 1; }
 txt(x + 4, y, .42f, C_FG, l);
 txt(x + 4, y + 12, .36f, C_G4, vt);
 C2D_DrawRectSolid(lx, y + 3, 0, lw, h - 6, C_G1);
 C2D_DrawRectSolid(lx, y + 3, 0, lw * (*v), h - 6, C_FG);
 return ch;
}

static int paintOn = 1;
static void drawSeq(void) {
 int R = ROWS[ct]; float gy = 54;
 if (tHeld && zone == 2 && ty >= gy && ty < gy + R * 20) {
  int s = tx / 20; if (s > NSTEP - 1) s = NSTEP - 1;
  int r = R - 1 - (int)((ty - gy) / 20), id = r * NSTEP + s;
  if (tDown) { paintOn = !((tr[ct].cell[s] >> r) & 1); act = -1; }
  if (id != act) { setCell(s, r, paintOn); if (paintOn) playNote(ct, r); act = id; }
 }
 for (int r = 0; r < R; r++) for (int s = 0; s < NSTEP; s++) {
  int on = (tr[ct].cell[s] >> r) & 1, head = playing && s == curStep;
  u32 col = on ? (head ? C_G4 : C_FG) : head ? C_G3 : ((s & 3) == 0 || (ct < 3 && r % SL[scale] == 0)) ? C_G2 : C_G1;
  C2D_DrawRectSolid(s * 20 + 1, gy + (R - 1 - r) * 20 + 1, 0, 18, 18, col);
 }
 if (ct == 3) txt(6, 182, .4f, C_G4, "K kick  S snare  H hat  G glitch  X harsh  W wash");
 if (ct == 3) { static const char *LB = "KSHGXW"; char b[2] = {0, 0}; for (int r = 0; r < 6; r++) { b[0] = LB[r]; txt(7, gy + (5 - r) * 20 + 2, .4f, C_G4, b); } }
 if (btn(0, 216, 64, 24, "CLEAR", 0)) memset(tr[ct].cell, 0, sizeof tr[ct].cell);
 if (btn(64, 216, 64, 24, "MUTATE", 0)) for (int k = 0; k < 4; k++) {
  int s = rn(NSTEP);
  if (tr[ct].cell[s] && rn(2)) tr[ct].cell[s] = 0; else tr[ct].cell[s] = 1 << rn(ROWS[ct]);
 }
 if (btn(128, 216, 64, 24, "<", 0)) { u16 f = tr[ct].cell[0]; memmove(tr[ct].cell, tr[ct].cell + 1, (NSTEP - 1) * sizeof(u16)); tr[ct].cell[NSTEP - 1] = f; }
 if (btn(192, 216, 64, 24, ">", 0)) { u16 l = tr[ct].cell[NSTEP - 1]; memmove(tr[ct].cell + 1, tr[ct].cell, (NSTEP - 1) * sizeof(u16)); tr[ct].cell[0] = l; }
 if (btn(256, 216, 64, 24, tr[ct].mute ? "MUTED" : "MUTE", tr[ct].mute)) tr[ct].mute = !tr[ct].mute;
}

static void drawSnd(void) {
 char vt[16];
 for (int i = 0; i < 6; i++) {
  snprintf(vt, sizeof vt, "%d%%", (int)(tr[ct].p[i] * 100 + .5f));
  slider(10 + i, 0, 54 + i * 26, 320, 24, i == 5 ? TONEN[ct] : PN[i], &tr[ct].p[i], vt);
 }
 if (btn(0, 214, 160, 24, "RANDOM KNOBS", 0))
  for (int i = 1; i < 6; i++) { float u = (rnd32() % 1000) / 1000.f; tr[ct].p[i] = i == 1 ? .4f + .6f * u : .7f * u; }
 if (btn(160, 214, 160, 24, "RESET", 0)) memcpy(tr[ct].p, PR[preset].p[ct], sizeof tr[ct].p);
}


static void drawFx(void) {
 char vt[16];
 snprintf(vt,sizeof vt,"%d%%",(int)(chorusMix*100)); slider(30,0,52,320,22,"CHORUS",&chorusMix,vt);
 snprintf(vt,sizeof vt,"%d%%",(int)(chorusDepth*100)); slider(31,0,76,320,22,"DEPTH",&chorusDepth,vt);
 snprintf(vt,sizeof vt,"%d%%",(int)(chorusRate*100)); slider(36,0,100,320,22,"RATE",&chorusRate,vt);
 snprintf(vt,sizeof vt,"%d%%",(int)(flangeMix*100)); slider(32,0,124,320,22,"FLANGER",&flangeMix,vt);
 snprintf(vt,sizeof vt,"%d%%",(int)(phaserMix*100)); slider(33,0,148,320,22,"PHASER",&phaserMix,vt);
 snprintf(vt,sizeof vt,"%d%%",(int)(bitMix*100)); slider(34,0,172,320,22,"BITCRUSH",&bitMix,vt);
 snprintf(vt,sizeof vt,"%d%%",(int)(bitRate*100)); slider(35,0,196,320,22,"CRUSH RATE",&bitRate,vt);
}

static void drawMod(void) {
 char vt[16];
 snprintf(vt,sizeof vt,"%d%%",(int)(lfoRate*100)); slider(40,0,70,320,28,"LFO RATE",&lfoRate,vt);
 snprintf(vt,sizeof vt,"%d%%",(int)(lfoDepth*100)); slider(41,0,106,320,28,"FILTER WOBBLE",&lfoDepth,vt);
 txt(8,150,.48f,C_G4,"LFO: sine -> filter cutoff on all channels");
 txt(8,174,.42f,C_G4,"Hold and drag the sliders with the stylus.");
 if (btn(0,210,160,26,"LFO OFF",lfoDepth==0)) lfoDepth=0;
 if (btn(160,210,160,26,"RANDOM MOD",0)) { lfoRate=.05f+(rnd32()%900)/1000.f; lfoDepth=(rnd32()%850)/1000.f; }
}

static void drawAmbient(void) {
 char vt[16];
 if (btn(0,58,154,30,droneOn?"DRONE ON":"START DRONE",droneOn)) droneOn=!droneOn;
 if (btn(166,58,154,30,"NEW TEXTURE",0)) {
  droneNote=(rnd32()%1000)/1000.f; lfoRate=.03f+(rnd32()%300)/1000.f;
  lfoDepth=.15f+(rnd32()%650)/1000.f; chorusMix=.2f+(rnd32()%500)/1000.f;
 }
 snprintf(vt,sizeof vt,"%d%%",(int)(droneNote*100)); slider(50,0,104,320,28,"DRONE PITCH",&droneNote,vt);
 snprintf(vt,sizeof vt,"%d%%",(int)(droneLevel*100)); slider(51,0,140,320,28,"DRONE SPACE",&droneLevel,vt);
 txt(8,184,.42f,C_G4,"Sustained chord voices; use FX + MOD for evolving pads.");
 if (btn(0,210,320,26,"AMBIENT PRESET",0)) { applyPreset(1); droneOn=1; chorusMix=.45f; phaserMix=.25f; lfoDepth=.35f; }
}

static void drawNoise(void) {
 char vt[16];
 snprintf(vt,sizeof vt,"%d%%",(int)(noiseDensity*100)); slider(60,0,68,320,28,"DENSITY",&noiseDensity,vt);
 snprintf(vt,sizeof vt,"%d%%",(int)(noiseColor*100)); slider(61,0,106,320,28,"NOISE COLOR",&noiseColor,vt);
 txt(8,150,.44f,C_G4,"Use the NOISE track grid for six per-step drum voices.");
 if (btn(0,184,154,28,"NOISE PRESET",0)) { applyPreset(2); droneOn=0; }
 if (btn(166,184,154,28,"CHAOS",0)) {
  noiseDensity=.25f+(rnd32()%750)/1000.f; noiseColor=(rnd32()%1000)/1000.f;
  for(int s=0;s<NSTEP;s++) if(rn(100)<(int)(noiseDensity*100)) tr[3].cell[s] |= (u16)(1<<rn(6));
 }
}

static void drawSong(void) {
 char b[32], vt[16]; float n;
 if (btn(0, 54, 48, 24, "-", 0)) key = (key + 11) % 12;
 snprintf(b, sizeof b, "KEY   %s", KN[key]); txtc(48, 54, 224, 24, .5f, C_FG, b);
 if (btn(272, 54, 48, 24, "+", 0)) key = (key + 1) % 12;
 if (btn(0, 82, 48, 24, "<", 0)) scale = (scale + 5) % 6;
 snprintf(b, sizeof b, "SCALE   %s", SN[scale]); txtc(48, 82, 224, 24, .5f, C_FG, b);
 if (btn(272, 82, 48, 24, ">", 0)) scale = (scale + 1) % 6;
 n = (bpm - 30) / 210; snprintf(vt, sizeof vt, "%d", (int)bpm);
 if (slider(20, 0, 114, 320, 24, "BPM", &n, vt)) bpm = floorf(30 + n * 210 + .5f);
 snprintf(vt, sizeof vt, "%d%%", (int)(echoMix * 100 + .5f));
 slider(21, 0, 142, 320, 24, "ECHO", &echoMix, vt);
 n = echoFb / .92f; snprintf(vt, sizeof vt, "%d%%", (int)(echoFb * 100 + .5f));
 if (slider(22, 0, 170, 320, 24, "FEEDBACK", &n, vt)) echoFb = n * .92f;
 snprintf(vt, sizeof vt, "%d%%", (int)(master * 100 + .5f));
 slider(23, 0, 198, 320, 24, "MASTER", &master, vt);
}

static void drawBottom(void) {
 static const float xs[7] = {0,48,98,154,198,246,320};
 static const char *nav[6] = {"PLAY","SEQ","SOUND","FX","MOD","MORE"};
 int pages[6] = {-1,PG_SEQ,PG_SND,PG_FX,PG_MOD,PG_MORE};
 for(int i=0;i<6;i++) {
  int sel=(i==0&&playing)||(i>0&&page==pages[i]);
  if(btn(xs[i],0,xs[i+1]-xs[i],26,nav[i],sel)) {
   if(i==0){playing=!playing;if(playing){step=0;cnt=0;}else curStep=-1;}
   else page=pages[i];
  }
 }
 if(page==PG_MORE) {
  if(btn(0,28,106,24,"AMBIENT",0)) page=PG_AMB;
  if(btn(107,28,106,24,"NOISE",0)) page=PG_NOI;
  if(btn(214,28,106,24,"SONG",0)) page=PG_SONG;
 } else if(page==PG_SONG) {
  for(int i=0;i<3;i++) if(btn(i*107,28,i==1?106:107,24,PRN[i],preset==i)) applyPreset(i);
  drawSong();
 } else if(page==PG_AMB) drawAmbient();
 else if(page==PG_NOI) drawNoise();
 else if(page==PG_MOD) drawMod();
 else if(page==PG_FX) drawFx();
 else {
  for(int i=0;i<NT;i++) if(btn(i*80,28,80,24,TN[i],ct==i)) ct=i;
  if(page==PG_SEQ) drawSeq(); else drawSnd();
 }
}

static void drawTop(int audio) {
 char b[96];
 txt(14, 4, .9f, C_FG, "shiro");
 txt(110, 20, .42f, C_G4, "chip / noise / ambient / experimental effects");
 snprintf(b, sizeof b, "%s   %d BPM   %s %s   %s%s", playing ? "PLAYING" : "STOPPED", (int)bpm, KN[key], SN[scale], PRN[preset], audio ? "" : "   NO DSP FIRMWARE");
 txt(14, 42, .5f, C_FG, b);
 if (playing && curStep >= 0) C2D_DrawRectSolid(52 + curStep * 20 - 1, 66, 0, 20, NT * 24, C_G2);
 for (int t = 0; t < NT; t++) {
  txt(10, 70 + t * 24, .4f, C_G4, TN[t]);
  for (int s = 0; s < NSTEP; s++)
   C2D_DrawRectSolid(52 + s * 20, 68 + t * 24, 0, 18, 20, tr[t].cell[s] ? (tr[t].mute ? C_G3 : C_FG) : C_G1);
 }
 for (int x = 0; x < 199; x++) {
  float a0 = scope[x * SPB / 200], a1 = scope[(x + 1) * SPB / 200];
  C2D_DrawLine(x * 2, 204 - a0 * 30, C_FG, x * 2 + 2, 204 - a1 * 30, C_FG, 1.0f, 0.0f);
 }
}

int main(void) {
 gfxInitDefault();
 C3D_Init(C3D_DEFAULT_CMDBUF_SIZE);
 C2D_Init(8192);
 C2D_Prepare();
 C3D_RenderTarget *top = C2D_CreateScreenTarget(GFX_TOP, GFX_LEFT);
 C3D_RenderTarget *bot = C2D_CreateScreenTarget(GFX_BOTTOM, GFX_LEFT);
 tbuf = C2D_TextBufNew(4096);
 osSetSpeedupEnable(true);

 int audio = R_SUCCEEDED(ndspInit());
 s16 *abuf = NULL; ndspWaveBuf wb[NBUF];
 if (audio) {
  ndspSetOutputMode(NDSP_OUTPUT_STEREO);
  ndspChnSetInterp(0, NDSP_INTERP_LINEAR);
  ndspChnSetRate(0, RATE);
  ndspChnSetFormat(0, NDSP_FORMAT_MONO_PCM16);
  float mix[12]; memset(mix, 0, sizeof mix); mix[0] = mix[1] = 1.0f;
  ndspChnSetMix(0, mix);
  abuf = (s16 *)linearAlloc(SPB * NBUF * sizeof(s16));
  memset(wb, 0, sizeof wb);
  for (int i = 0; i < NBUF; i++) { wb[i].data_vaddr = abuf + i * SPB; wb[i].nsamples = SPB; wb[i].status = NDSP_WBUF_DONE; }
 }
 applyPreset(0);
 prep();
 int nb = 0;

 while (aptMainLoop()) {
  hidScanInput();
  u32 kd = hidKeysDown(), kh = hidKeysHeld();
  touchPosition tp; hidTouchRead(&tp);
  tDown = (kd & KEY_TOUCH) != 0; tHeld = (kh & KEY_TOUCH) != 0; tx = tp.px; ty = tp.py;
  if (!tHeld) act = -1;
  if (tDown) zone = ty < 28 ? 0 : ty < 54 ? 1 : 2;
  if (kd & KEY_START) break;

  if (audio) {
   while (wb[nb].status == NDSP_WBUF_DONE) {
    render(abuf + nb * SPB, SPB);
    DSP_FlushDataCache(abuf + nb * SPB, SPB * sizeof(s16));
    ndspChnWaveBufAdd(0, &wb[nb]);
    nb = (nb + 1) % NBUF;
   }
  }

  C3D_FrameBegin(C3D_FRAME_SYNCDRAW);
  C2D_TextBufClear(tbuf);
  C2D_TargetClear(top, C_BG); C2D_SceneBegin(top); drawTop(audio);
  C2D_TargetClear(bot, C_BG); C2D_SceneBegin(bot); drawBottom();
  C3D_FrameEnd(0);
 }

 if (audio) { ndspChnWaveBufClear(0); ndspExit(); linearFree(abuf); }
 C2D_TextBufDelete(tbuf);
 C2D_Fini(); C3D_Fini(); gfxExit();
 return 0;
}
