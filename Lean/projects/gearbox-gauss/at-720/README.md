# Exact 720-tooth Gearbox Gauss specialization

The proof adds four declarations in `Ratioque.GearboxGauss`. All use the positive Fourier step and the even-wheel phase from the original proof. [General Lean proof](GearboxGauss.lean)

| Declaration | Claim |
| --- | --- |
| [gauss720](GearboxGauss720.lean#L177) | $G_{720}=6(1+i)\sqrt{10}$ in $\mathbb C$. |
| [gearbox720_cube](GearboxGauss720.lean#L202) | $U^3=\tau^{180} I_{720}$, where $\tau=e^{\pi i/720}$ and $U=(F/\sqrt{720})D$. |
| [gearbox720_pow_twelve](GearboxGauss720.lean#L222) | $U^{12}=-I_{720}$. |
| [gearbox720_prop839_sign](GearboxGauss720.lean#L229) | $U^{12}=\omega^{360} I_{720}$, where $\omega=e^{2\pi i/720}$. |

The proof reindexes $j$ as $45a+80b+144c\pmod{720}$ with $a<16$, $b<9$, and $c<5$. Every cross term in the square is divisible by $1440$. The three sums are $-4\tau^{180}$, $3$, and $-\sqrt{5}$. Their product is $\sqrt{720}\,\tau^{180}$. Combining this identity with the general gearbox cube yields the normalized matrix powers.

Proposition 8.39 in Part V / V.13 of the locked FVLT v3.5.0 kernel gives the arithmetic sign $\omega^{360}=-1$. The last declaration identifies that scalar with the scalar of the gearbox operator $U^{12}$ on the 720-tooth wheel. The proposition leaves the physical double-cover identification open.

Nucleus compiled both sources with warnings treated as errors and replayed both modules with `leanchecker`. The four declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. [Nucleus transcript](NUCLEUS_REPLAY.log) · [Replay script](replay.sh) · [SHA-256 manifest](SHA256SUMS)

## Weyl covariance

For every integer pair the positive Fourier/chirp Gearbox conjugates the Weyl matrix at (a,b) to the one at (−a−b,a). The proof tracks indices modulo 720 and phases modulo 1440. It verifies the two-sided inverse supplied by the scalar cube. Nucleus compiled and kernel replayed the module. [Lean proof](GearboxWeyl720.lean) · [Nucleus receipt](NUCLEUS_WEYL_REPLAY.log)
