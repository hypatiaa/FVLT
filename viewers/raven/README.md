# The Raven

[Play the drawing with pen vectors and stereo sound](https://hypatiaa.github.io/FVLT/raven/) or download [RavenPlayer.html](./RavenPlayer.html) for offline playback. The player's **Download standalone Lean** button exports the source for the complete still image.

![The completed Raven](./Raven.png)

To generate [the full vector drawing](./Raven.svg), download [RavenStandalone.lean](./RavenStandalone.lean) and run it with Lean 4.35.0 in an empty directory.

```sh
lean --run RavenStandalone.lean
```

The program writes `Raven.svg` with 505 ink lines, 70,316 tone strokes, 2,142 reserve strokes, 177 hatch strokes, and 576 tips.

[RavenDrawing.lean](./RavenDrawing.lean) contains the playback score. [RavenFinishing.lean](./RavenFinishing.lean) generates the finishing commands used in the player. The [replay archive](./lean-replay.zip) contains the inputs and instructions for comparing them with the [original v0.5.3 viewer](../../viewers_latest/raven_viewer_v0_5_3_reserve.html). The [comparison report](./stroke-check.json) records the results.
