# Two Möbius factors at the same physical frequency

**Hand proof for review.** This is a uniform estimate for the full population. No new Lean theorem is claimed. It improves the exponential constant from a specified single-prefix argument. It gives no fixed power saving in n and no claim of priority.

Let f(a) equal μ(a) on n < a ≤ √3 n with (a,6)=1 and zero elsewhere. Set L = log n, U = L^(3/5) (log L)^(−1/5). For every fixed positive b below

    b₂ = ( (2/57.54) (5/3)^(1/3) )^(3/5) = 0.147572635…,

the ordered sum obeys

    |W(f)| ≪_b n² exp(−b U).

The same bound holds uniformly if the strip is translated by any phase and averaged over any number of equally spaced translations, retaining the constant kernel. This includes all folds 3·2^j. It assumes no original estimate, principal window, RH or GRH.

## Truncate the physical strip

Use [SharpPhase](SharpPhase.md) coordinates t(a) = log(a⁴/(3n⁴))/(6 log(16/9)) in turns and H the indicator of circular distance below 1/6, half at equality. Then H(t(a)+t(d)) detects 3n² < 2ad ≤ 4n² exactly. Indeed the unwrapped sum has absolute value below 2/3 and the endpoints would require 3 or 2 to divide ad. Write G(k) = Σ f(a) exp(2π i k t(a)).

For an integer K between 2 and n and any shift s the translated sum with kernel 1+H is

    4G(0)²/3 + 2 Re Σ_{k=1}^K sin(πk/3) exp(2π i k s) G(k)²/(πk)
       + O(n + n² log(2K)/K).

Here is a direct check at variable K. For either jump the sawtooth Fourier tail at distance r is O(min(1,1/(Kr))), interpreted as O(1) at r=0. For Kr≥1 use geometric summation and partial summation on the sine series. For Kr<1 the partial sum is bounded by summing 2πr through K, and the sawtooth is bounded. The two sawtooth jumps give H with its midpoint convention. In each row t(d) has circular spacing at least 1/n by the derivative and odd spacing, with wrap gap above 1/3. Within 1/K of a jump there are O(1+n/K) sites. In successive doubled distance shells the costs are O(2^(−j)+n/K) for j starting at zero. Sum over both jumps and at most n rows. No endpoint is matched. Each ordered pair is evaluated once, and fold averaging is normalized.

## Uniform sharp twists

Fix 0 < c < 1/57.54. Put v = log K and η = c v^(−2/3)(log v)^(−1/3). For K = floor(exp(β U)) with fixed β>0, uniformly for 0≤k≤K,

    |G(k)| ≪ n L^C (exp(−η L) + 1/K).

For detail, use [Ford, Theorem 1 and application (i)](https://arxiv.org/pdf/1910.08209#page=1) and the [ShiftMean](ShiftMean.md) contour argument with the following margin. On 1−η ≤ σ ≤ 1+1/L at heights |y| ≤ 20K the reciprocal of ζ is bounded by a fixed power of L. Choose c' strictly between c and 1/57.54 and define η' by replacing c with c'. For |y|≥4 take the disk centered at 1+η+iy with radius η+η'. It is zero-free for large K since log(20K+1)=v+O(1). On its left portion Ford gives log|ζ| ≪ log v as (η')^(3/2)(v+O(1)) is bounded. On the right use the elementary Euler summation bound O(log(2+|y|)) for |ζ| at σ≥1 in this disk. The Euler series bounds the center value of log ζ by log ζ(1+η). Borel–Carathéodory on radius 2η now costs a fixed factor depending on the margin. Compact heights use classical nonvanishing on Re s=1 and the removable zero of 1/ζ at the pole.

Apart from a constant phase the twist is a^(iτ), τ=4πk/(3 log(16/9)). Apply truncated Perron at height K on 1+1/L to each prefix with half-integer cutoff X = floor(x)+1/2 for x=n,√3 n. The series is

    1/[ζ(w−iτ)(1−2^(−w+iτ))(1−3^(−w+iτ))].

The two extra reciprocals are bounded and K+|τ|<20K. The truncation error is O(nL/K): outside [X/2,2X] sum (X/m)^(1+1/L)/K absolutely, and inside sum O(min(1,n/(K|X−m|))). Move to 1−η with no poles. The horizontals cost O(n L^C/K), and integrating 1/|w| vertically costs at most another logarithm, absorbed into C. This proves the twist estimate.

## Balance both factors

Choose b < β < b₂, then c sufficiently close to 1/57.54 that 2c(5/3)^(1/3) β^(−2/3) > β. Since log v ∼ (3/5) log L,

    2η L / U → 2c (5/3)^(1/3) β^(−2/3).

Thus the squared twist estimate summed against 1/k, including the separate constant mode, costs O(n² L^C (exp(−2η L)+K^(−2))). The jump error costs O(n+n² log(2K)/K). The strict margin absorbs all logarithms. Averaging translated sums preserves the bound.

Applying the same rectangular Perron argument to just one prefix per row and summing rows absolutely balances ηL against v instead. It yields any constant below b₁ = b₂/2^(3/5) = 0.097361629… . The gain here comes from two identical arithmetic twist estimates before summing harmonics. No extra independence between sites or modes is used. This comparison is limited to these two arguments with the same zero-free input.

## What remains

Since U=o(L), the bound is n^(2−o(1)). It does not establish the linear target or control arbitrary deletions. The estimate takes absolute values after the two factors meet and therefore cannot exploit cancellation between distinct low harmonics. In particular the zero mode remains a square of a single sum.
