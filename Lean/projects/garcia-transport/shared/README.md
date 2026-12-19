# What shared prime indices recover

[Lean](Shared.lean) · [Nucleus replay](shared.log) · [Frozen predictions](frozen.csv) · [Full sieve check](check.txt) · [Sweep](sweep.txt) · [Boundary check](boundary.txt)

## Three distinct questions

1. Can a prime in (N/2,N] divide a composite in that band? No. Its first larger multiple is already outside. This is no_shared_band_prime.
2. Can small divisors reconstruct both populations without reading any sign above the square root? Yes. The reconstruction is exact for the Möbius function.
3. Do shared primes within that reconstruction always reduce the absolute band imbalance? No. They correct precisely the non-squarefree inputs. Their aggregate can move in either direction.

## Masking the upper band

Let h = floor(sqrt(N)) and f be μ restricted to 1 through h and zero elsewhere. Use Dirichlet convolution and the constant-one function ζ. For the tail g = μ−f, the convolution g*g vanishes below (h+1)² because each supported factor exceeds h. Expanding g*g*ζ and applying μ*ζ = identity gives

    K_h(n) = −(f*f*ζ)(n) = μ(n) − 2 f(n),    n < (h+1)².

Thus K_h equals μ throughout the hidden upper band for N ≥ 4. This is a truncated Möbius inversion identity. No novelty claim is made. It excludes the prime-flipped control from the previous scale experiment because that control violates the Möbius inversion law.

The masked predictor sums before revealing the upper band. For each i,j ≤ h coprime to six, use weight −μ(i)μ(j) times the number of k coprime to six with N/2 < ijk ≤ N. A separate quotient-bin sieve counts band primes P from the small primes alone. With V the reconstruction, the predicted signed composite sum is P+V. Here composite sum means the sum of μ over composite entries coprime to six. All tested cutoffs exceed 4.

The experiment is a deterministic JEPA-style representation prediction with fixed arithmetic rules. It has no training stage. predict.py uses no upper-band signs. check.py checks the frozen hash, then uses a full sieve. The 19 cases include familiar controls and two offset geometric sequences. The full signed prediction and prime counts matched in every case. Removing overlapping terms missed all 19, as did halving h or substituting smooth volume for the discrete count. The reconstruction can still cost order N operations. Exact computability alone provides no estimate at the square-root scale.

## What disappears when indices are disjoint

Only squarefree i and j carry weight. Their product is squarefree exactly when they are coprime. Deleting terms sharing a prime therefore retains exactly the squarefree divisors of n in the outer convolution. They are the divisors of rad(n), the product of its distinct primes.

    D_h(n) = K_h(rad(n))
           = μ(rad(n)) if rad(n) > h, and −μ(rad(n)) otherwise.

Overlap is zero on squarefree entries. Everywhere else it cancels a spurious unit exactly, restoring μ(n)=0. Thus shared indices make a necessary pointwise correction. They do not pair a surviving band prime with a surviving squarefree composite.

For the band sums D and O of the disjoint and overlapping terms, V=D+O. Including the overlap strictly reduces |D| exactly when O(2D+O)<0. At 900, D=6 and O=−14, so the magnitude grows to 8. At 720720, D=464 and O=−375, leaving 89. The direction of O by itself cannot decide this.

## Finite sweep

The C++ sweep covers all 99,999,101 integer cutoffs from 900 through 100,000,000. It uses the radical formula with an update at every square, including retained terms that change orientation when h increments. The signed correction was negative through 10,682,224, zero for the next 18 cutoffs, and positive at 10,682,243. There were further changes. Including the overlap improved absolute imbalance at 56,309,801 cutoffs, tied at 64,848, and worsened it at 43,624,452. These overlapping windows are a finite census, not independent samples.

scan.py checks the first million with Python. boundary.py recomputes the two transitions and the last cutoff from the small-index sum, with columns in frozen.csv order. The 14 Lean results cover the pointwise identity, band transfer, radical mask, and sign criterion. The numerical runs and the quotient-bin prime sieve are outside Lean.

## Reproduction

Run python predict.py then python check.py (NumPy), preserving CSV line endings for the hash. Run python scan.py and python boundary.py. Compile sweep.cpp with g++ -std=c++17 -O3 and run the binary. The Nucleus replay uses Lean 4.35 after building Scale and its prerequisites. The independent uniform bound is open.
