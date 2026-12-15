# Shiro3DS update

This update expands the original Shiro3DS source while retaining the white/black touch-first interface.

## New pages
- FX: Chorus, chorus depth, Flanger, Phaser, Bitcrush and crush rate.
- MOD: LFO rate and filter wobble depth.
- MORE > AMBIENT: sustained drone chord, pitch/space controls and evolving ambient texture preset.
- MORE > NOISE: noise density/color, noise preset and chaos generator.
- MORE > SONG: existing key, scale, BPM, echo and master controls.

## Old Nintendo 3DS compatibility
The RSF is set to the legacy 64 MB application mode and 268 MHz CPU mode, with New-3DS-only L2/core-2 options disabled. The DSP/effect code is intentionally lightweight, but performance and sound must still be tested on actual hardware.

## Build
Push this project to GitHub. Actions builds the 3DSX in the devkitPro devkitARM container, then packages a region-free CIA in a separate Ubuntu job. Download the `shiro3ds-cia` artifact from the successful Actions run.

## Important
This source has not been run on a physical 3DS in this environment. Keep the previous working CIA and SD-card backup until the new build has been tested. If the build fails, share the failing Actions log.
