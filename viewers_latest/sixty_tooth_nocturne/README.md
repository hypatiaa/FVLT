# The sixty-tooth nocturne

[Open the offline viewer](nocturne.html) · [Play the recording](nocturne.wav)

At denominator 35, two Möbius terms have arrived. The prime 31 contributes −1 and the semiprime 35 contributes +1. Their signed sum is zero. Switch to conductor 60 and the pens still draw a figure. Its full energy is exactly **7/15**.

## Playing the score

Press **Play from start** to follow the ten eligible denominators of the fixed band \(30<n\le60\), \(\gcd(n,6)=1\). **Step** advances one eligible denominator. **Hear this denominator** replays the current one, including while the picture is paused. The recording has ten beats of 0.65 seconds each. The pitch class comes from \(n\bmod 12\). A negative coefficient plays a sine tone, and a positive coefficient plays a triangle tone one octave higher. These are musical choices.

**37 sounds; 49 rests.** Denominator 37 is the third beat, beginning 1.30 seconds into the recording. Denominator 49 is the seventh beat, beginning at 3.90 seconds. Since \(7^2\mid49\), its Möbius coefficient is zero and every pen stays where it was. All three viewing modes use the same soundtrack. If an embedded player is silent at 37, the WAV above can be played directly.

## What the wheel computes

Fix a cutoff \(t\) within this band. Let \(w_t(n)=\mu(n)\) on eligible denominators through \(t\) and zero elsewhere on the 60-tooth wheel. The endpoint at frequency \(k\) is

\[
F_t(k)=\sum_{n=1}^{60}w_t(n)e^{2\pi i kn/60}.
\]

The signed band sum is \(F_t(0)\). Its frequency has conductor **one**. In the final frame \(t=59\) already includes all terms of the band, so \(F_{59}(0)=V(60)=-5\). At intermediate frames the left endpoint stays fixed at 30.

Conductor 60 has sixteen primitive frequencies \(U=\{k\bmod 60:\gcd(k,60)=1\}\). The full energy and the energy in the single Ramanujan direction use different operations:

\[
E_{\rm full}=\frac1{60}\sum_{k\in U}|F_t(k)|^2,\qquad
E_{\rm line}=\frac1{60\cdot16}\left|\sum_{k\in U}F_t(k)\right|^2.
\]

Every active \(n\) is odd. Adding 30 to \(k\) multiplies its step by \(e^{\pi i n}=-1\). The map \(k\mapsto k+30\bmod60\) pairs the sixteen primitive frequencies, so their complex endpoints cancel in pairs at **every** cutoff. Consequently \(E_{\rm line}=0\). The two squared magnitudes within each pair add in \(E_{\rm full}\). The twin view isolates frequencies 1 and 31 on screen; its full-energy readout still covers all sixteen.

## Two exact checks

At 35, \(F_{35}(k)=e^{2\pi i35k/60}-e^{2\pi i31k/60}\). Define the Ramanujan sum \(c_{60}(h)=\sum_{k\in U}e^{2\pi ikh/60}\). The divisor formula gives \(c_{60}(4)=\mu(60)+2\mu(30)+4\mu(15)=0-2+4=2\). Thus \(60E_{\rm full}=2\cdot16-2c_{60}(4)=28\), giving **7/15**.

At the end, the seven primes 31, 37, 41, 43, 47, 53 and 59 contribute −7. The semiprimes 35 and 55 contribute +2. Denominator 49 contributes zero. The conductor-one energy is therefore \((-5)^2/60=5/12\). For conductor 60 the exact integer quadratic sum \(\sum_{m,n}w(m)w(n)c_{60}(m-n)\) is 216, giving **18/5**.

| Denominator reached | Möbius step | Running band sum | Conductor-60 full energy |
|---:|---:|---:|---:|
| 31 | −1 | −1 | 4/15 |
| 35 | +1 | 0 | 7/15 |
| 37 | −1 | −1 | 14/15 |
| 41 | −1 | −2 | 7/5 |
| 43 | −1 | −3 | 23/15 |
| 47 | −1 | −4 | 37/15 |
| 49 | 0 | −4 | 37/15 |
| 53 | −1 | −5 | 43/15 |
| 55 | +1 | −4 | 46/15 |
| 59 | −1 | −5 | 18/5 |

## Consequence for the cancellation study

The frequency pairing works for **any** weights on this odd support. For a control, give each of the nine nonzero entries weight +1. The primitive line still vanishes at every cutoff, yet the final band sum becomes +9. More generally, along \(X=60m\), giving every denominator coprime to six in \((X/2,X]\) weight +1 produces exactly \(X/6\) at zero frequency. The primitive endpoints on the period-\(X\) wheel still pair under \(k\mapsto k+X/2\): the shift preserves coprimality with \(X\) because \(4\mid X\) and every odd prime factor of \(X\) divides \(X/2\).

This supplies a control for a proposed proof step. An argument using only odd support and these mirrored primitive endpoints would also apply to the control with linear growth. To bound the actual Möbius band at square-root scale, a further estimate has to use its arithmetic weights or another property that distinguishes them. The rest at 49 is a single exact coefficient, while a playback failure at 37 is an audio issue.

The energy values use the complete-period normalization in [FVLT Fourier v0.2.1](../fvlt_fourier_mcp_v0_2_1_20261202/README.md). The identities and controls in this note use finite sums and assume neither RH nor GRH.
