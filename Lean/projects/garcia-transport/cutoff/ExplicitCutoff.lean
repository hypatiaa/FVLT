import Height

/-!
Fixed-height transfer, Lean 4.35.0.
Coefficient enclosures, the stronger sieve and weighted certificates
are explicit hypotheses wherever used.
-/

namespace AtlasPairs
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

-- PairHeight.expand_low is private; reproduce its short algebraic adapter.
theorem explicit_expand_low (X : ℝ) (Y : ℕ) :
    lowPairs X Y - X * pairCoefficient Y =
      ∑ b ∈ Icc 1 Y, ∑ a ∈ rows b, 2*(μ a:ℝ)*(μ b:ℝ)*
        (count (6*a*b) (X/b)-count (6*a*b) (X/(2*a))-
          (X/b-X/(2*a))*density (6*a*b)) := by
  unfold lowPairs pairCoefficient
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl; intro b _; apply sum_congr rfl; intro a _; ring

theorem lowMass_eq_lowPairs (N Y : ℕ) : lowMass N Y = lowPairs N Y := by
  unfold lowMass
  change (∑ z ∈ actualPairs N Y, 2*(μ z.1:ℝ)*(μ z.2:ℝ)) = _
  exact actual_reindex N Y

/-- Unchanged ratio_budget, instantiated with the published sieve. -/
theorem explicit_uniform_ratio (X W : ℝ) (Y : ℕ)
    (hX : 2*(Y:ℝ) ≤ X) (hW : 0 ≤ W)
    (wt : ∀ b ∈ Icc 1 Y, ∀ a ∈ Ico 1 b,
       (2:ℝ)^(6*a*b).primeFactors.card ≤ W) :
    |lowPairs X Y-X*pairCoefficient Y| ≤ Y*(48*W*Real.sqrt X*Real.sqrt Y) := by
  rw [explicit_expand_low]
  simpa only [rows, show (4:ℝ)*12=48 by norm_num] using
    ratio_budget X 12 W Y hX (by norm_num) hW uniform_squarefree wt

/-- Strengthened sieve contract, restricted to exactly the needed moduli. -/
def SixSieve (c : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → 6 ∣ m → ∀ t : ℝ, 1 ≤ t →
    |count m t - t*density m| ≤ c*(2:ℝ)^m.primeFactors.card*Real.sqrt t

theorem published_six_sieve : SixSieve 12 := by
  intro m hm _ t ht
  exact uniform_squarefree m hm t ht

/-- Arithmetic endpoint of the new direct sieve proof. Here `k` is the
number of prime factors other than 2 and 3. Truncation and tail bounds
must be discharged by the divisor identity and Euler-product lemmas. -/
theorem six_sieve_combine {q trunc target t : ℝ} {k : ℕ} (_ht : 0 ≤ t)
    (htrunc : |q-trunc| ≤ (2/3:ℝ)*(2:ℝ)^k*Real.sqrt t)
    (htail : |trunc-target| ≤ (2/3:ℝ)*Real.sqrt t) :
    |q-target| ≤ (1/3:ℝ)*(2:ℝ)^(k+2)*Real.sqrt t := by
  have hk : (1:ℝ) ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num) 
  calc
    _ ≤ |q-trunc| + |trunc-target| := by
      rw [show q-target = (q-trunc)+(trunc-target) by ring]
      exact abs_add_le ..
    _ ≤ (2/3:ℝ)*(2:ℝ)^k*Real.sqrt t+(2/3:ℝ)*Real.sqrt t :=
      add_le_add htrunc htail
    _ ≤ _ := by
      rw [pow_add]; norm_num
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) (Real.sqrt_nonneg t)]

/-- Keep the actual Möbius support instead of replacing every weight by W. -/
def cellWeight (a b : ℕ) : ℝ :=
  |(μ a:ℝ)| * |(μ b:ℝ)| * (2:ℝ)^(6*a*b).primeFactors.card

def weightedRows (Y : ℕ) : ℝ :=
  ∑ b ∈ Icc 1 Y, ∑ a ∈ rows b, cellWeight a b / Real.sqrt b

/-- Same two-prefix and two-order proof as ratio_budget, but with no max
weight and no assumption about moduli not divisible by six. -/
theorem weighted_ratio_budget (X c : ℝ) (Y : ℕ)
    (hX : 2*(Y:ℝ) ≤ X) (hc : 0 ≤ c) (sieve : SixSieve c) :
    |lowPairs X Y-X*pairCoefficient Y| ≤ 4*c*Real.sqrt X*weightedRows Y := by
  have hx : 0 ≤ X := (by positivity : 0 ≤ 2*(Y:ℝ)).trans hX
  let err (b a : ℕ) : ℝ :=
    2*(μ a:ℝ)*(μ b:ℝ)*(count (6*a*b) (X/b)-count (6*a*b) (X/(2*a))-
      (X/b-X/(2*a))*density (6*a*b))
  have per (b : ℕ) (hb : b ∈ Icc 1 Y) (a : ℕ) (ha : a ∈ rows b) :
      |err b a| ≤ (4*c*Real.sqrt X)*(cellWeight a b / Real.sqrt b) := by
    obtain ⟨har,hlt,_,_⟩ := mem_filter.mp ha
    obtain ⟨ha1,hab⟩ := mem_Ico.mp har
    obtain ⟨hb1,hby⟩ := mem_Icc.mp hb
    have hbr : (0:ℝ)<b := by exact_mod_cast hb1
    have har' : (0:ℝ)<a := by exact_mod_cast ha1
    have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab.le
    have hba : (b:ℝ) ≤ 2*a := by exact_mod_cast hlt.le
    have hx' : 2*(b:ℝ) ≤ X := (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hby) (by norm_num : (0:ℝ)≤2)).trans hX
    let m := 6*a*b
    let u := X/(b:ℝ)
    let l := X/(2*(a:ℝ))
    have hm : 1 ≤ m := Nat.mul_pos (Nat.mul_pos (by decide) ha1) hb1
    have hm6 : 6 ∣ m := ⟨a*b, by dsimp [m]; ring⟩
    have hu : 1 ≤ u := (le_div_iff₀ hbr).2 (by linarith)
    have hl : 1 ≤ l := (le_div_iff₀ (by positivity : 0<2*(a:ℝ))).2 (by linarith)
    have hlu : l ≤ u := div_le_div_of_nonneg_left hx hbr hba
    have eu := sieve m hm hm6 u hu
    have el := (sieve m hm hm6 l hl).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hlu) (by positivity : 0 ≤ c*(2:ℝ)^m.primeFactors.card))
    have mid : |count m u-count m l-(u-l)*density m| ≤
        2*(c*(2:ℝ)^m.primeFactors.card*Real.sqrt u) := by
      rw [show count m u-count m l-(u-l)*density m =
        (count m u-u*density m)-(count m l-l*density m) by ring]
      linarith [abs_sub (count m u-u*density m) (count m l-l*density m)]
    change |2*(μ a:ℝ)*(μ b:ℝ)*(count m u-count m l-(u-l)*density m)| ≤ _
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    calc
      _ ≤ 2*|(μ a:ℝ)| *|(μ b:ℝ)| *(2*(c*(2:ℝ)^m.primeFactors.card*Real.sqrt u)) :=
        mul_le_mul_of_nonneg_left mid (by positivity)
      _ = _ := by dsimp [u,m,cellWeight]; rw [Real.sqrt_div hx]; ring
  rw [explicit_expand_low]
  change |∑ b ∈ Icc 1 Y, ∑ a ∈ rows b, err b a| ≤ _
  calc
    _ ≤ ∑ b ∈ Icc 1 Y, |∑ a ∈ rows b, err b a| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ b ∈ Icc 1 Y, ∑ a ∈ rows b, |err b a| :=
      sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ b ∈ Icc 1 Y, ∑ a ∈ rows b,
        (4*c*Real.sqrt X)*(cellWeight a b / Real.sqrt b) :=
      sum_le_sum fun b hb => sum_le_sum fun a ha => per b hb a ha
    _ = _ := by simp only [weightedRows, mul_sum]

/-- Natural weight for a finite integer certificate. -/
def cellWeightNat (a b : ℕ) : ℕ :=
  if μ a = 0 ∨ μ b = 0 then 0 else 2^(6*a*b).primeFactors.card

theorem cellWeight_cast (a b : ℕ) : cellWeight a b = (cellWeightNat a b:ℝ) := by
  rcases moebius_eq_or a with ha|ha|ha <;>
    rcases moebius_eq_or b with hb|hb|hb <;>
    norm_num [cellWeight,cellWeightNat,ha,hb]

/-- Certificate interface: only integer inequalities, including the safe
reciprocal-root rounding. The large inner sum should be evaluated using
prefix tables, not an uncompressed Cartesian product. -/
theorem weightedRows_of_integer_certificate (Y R S : ℕ) (q : ℕ → ℕ)
    (hR : 0 < R)
    (hq : ∀ b ∈ Icc 1 Y, R^2 ≤ b*(q b)^2)
    (hS : (∑ b ∈ Icc 1 Y, ∑ a ∈ rows b, cellWeightNat a b*q b) ≤ S) :
    weightedRows Y ≤ (S:ℝ)/R := by
  have hr : (0:ℝ)<R := by exact_mod_cast hR
  have reciprocal (b : ℕ) (hb : b ∈ Icc 1 Y) :
      (1:ℝ)/Real.sqrt b ≤ (q b:ℝ)/R := by
    have hp : (0:ℝ)<b := by exact_mod_cast (mem_Icc.mp hb).1
    have hs := Real.sqrt_pos.2 hp
    have hqr : (R:ℝ)^2 ≤ (b:ℝ)*(q b:ℝ)^2 := by exact_mod_cast hq b hb
    have hsq : ((q b:ℝ)*Real.sqrt b)^2 = (b:ℝ)*(q b:ℝ)^2 := by
      rw [mul_pow, Real.sq_sqrt hp.le]; ring
    have leq : (R:ℝ) ≤ (q b:ℝ)*Real.sqrt b := by
      by_contra! h
      have hh := mul_pos (sub_pos.mpr h) (show 0 < (R:ℝ)+(q b:ℝ)*Real.sqrt b by positivity)
      nlinarith
    exact (div_le_div_iff₀ hs hr).2 (by simpa [mul_comm] using leq)
  unfold weightedRows
  calc
    _ ≤ ∑ b ∈ Icc 1 Y, ∑ a ∈ rows b, (cellWeightNat a b:ℝ)*(q b:ℝ)/R := by
      apply sum_le_sum; intro b hb; apply sum_le_sum; intro a _
      rw [cellWeight_cast]
      calc
        _ = (cellWeightNat a b:ℝ)*(1/Real.sqrt b) := by ring
        _ ≤ (cellWeightNat a b:ℝ)*((q b:ℝ)/R) :=
          mul_le_mul_of_nonneg_left (reciprocal b hb) (by positivity)
        _ = _ := by ring
    _ = (↑(∑ b ∈ Icc 1 Y, ∑ a ∈ rows b, cellWeightNat a b*q b):ℝ)/R := by
      push_cast; simp only [sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hS) hr.le

/-- Exact sufficient threshold; avoids rounding the quadratic root. -/
theorem cutoff_arithmetic {N K D : ℝ}
    (hN : 0 ≤ N) (hK : 0 ≤ K) (hD : 0 < D)
    (hcut : (D*K)^2+8*D ≤ N) :
    K*Real.sqrt N+4 < N/D := by
  let A := D*K
  let s := Real.sqrt N
  change A^2+8*D ≤ N at hcut
  have hs : s^2=N := Real.sq_sqrt hN
  have hAs : 0 ≤ A*s := by dsimp [A,s]; positivity
  have hpos : 0 < N-4*D := by nlinarith [sq_nonneg A]
  have hgap : 0 < (N-4*D)^2-(A*s)^2 := by
    rw [mul_pow,hs]
    rw [show (N-4*D)^2-A^2*N = N*(N-(A^2+8*D))+16*D^2 by ring]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hN (sub_nonneg.mpr hcut)) (by positivity)
  have hlt : A*s < N-4*D := by
    by_contra! h
    have hh := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ A*s+(N-4*D) by linarith)
    nlinarith
  apply (lt_div_iff₀ hD).2
  calc
    _ = A*s+4*D := by dsimp [A,s]; ring
    _ < N := by linarith

/-- The published exception and ledger hypotheses are unchanged. -/
theorem explicit_cutoff_transfer {N Y : ℕ} {d : Ledger N Y}
    (ex : Exceptions d) {K D : ℝ} (hK : 0 ≤ K) (hD : 0 < D)
    (hc : pairCoefficient Y ≤ -(1/6:ℝ)-1/D)
    (he : |lowMass N Y - N*pairCoefficient Y| ≤ K*Real.sqrt N)
    (hcut : (D*K)^2+8*D ≤ (N:ℝ)) : 0 < crossingNet d := by
  apply negative_density_transfer (one_div_pos.mpr hD) hc _ ex
  calc
    _ ≤ K*Real.sqrt N+4 := add_le_add he le_rfl
    _ < (N:ℝ)/D := cutoff_arithmetic (by positivity) hK hD hcut
    _ = (N:ℝ)*(1/D) := by ring

def checkpointUpper : ℝ :=
  (-288989263793060087905784590731679120390206058112 : ℝ) / (10:ℝ)^48

/-- A rational consequence of the supplied enclosure; hT is not silently
replaced by a decimal or by a Python success receipt. -/
theorem checkpoint_margin149
    (hpi : Real.pi^2 < 10)
    (hT : (Real.pi^2/6)*pairCoefficient 92149 ≤ checkpointUpper) :
    pairCoefficient 92149 < -(1/6:ℝ)-1/149 := by
  have hp : 0 < Real.pi^2/6 := by positivity
  have hU : checkpointUpper < 0 := by norm_num [checkpointUpper]
  have hneg : pairCoefficient 92149 < 0 := by
    by_contra! h
    linarith [mul_nonneg hp.le h]
  have hh := mul_lt_mul_of_neg_right (show Real.pi^2/6 < (5/3:ℝ) by linarith) hneg
  have hr : (3/5:ℝ)*checkpointUpper < -(1/6:ℝ)-1/149 := by norm_num [checkpointUpper]
  linarith

theorem checkpoint_margin150
    (hpi : Real.pi^2 < 10)
    (hT : (Real.pi^2/6)*pairCoefficient 92149 ≤ checkpointUpper) :
    pairCoefficient 92149 ≤ -(1/6:ℝ)-1/150 := by
  linarith [checkpoint_margin149 hpi hT]

/-- Conservative route: only the published counting theorem is used.
The factor bound is stated explicitly for this adapter. -/
theorem reversal92149_published {N : ℕ} {d : Ledger N 92149}
    (ex : Exceptions d) (hpi : Real.pi^2 < 10)
    (hT : (Real.pi^2/6)*pairCoefficient 92149 ≤ checkpointUpper)
    (wt : ∀ b ∈ Icc 1 (92149:ℕ), ∀ a ∈ Ico 1 b,
      (2:ℝ)^(6*a*b).primeFactors.card ≤ 1024)
    (hN : 42657296400308139133501441200 ≤ N) : 0 < crossingNet d := by
  have hn : (42657296400308139133501441200:ℝ) ≤ N := by exact_mod_cast hN
  have hy : 2*(92149:ℝ) ≤ N := by linarith
  have bound := explicit_uniform_ratio (N:ℝ) 1024 92149 hy (by norm_num) wt
  have hs : Real.sqrt (92149:ℝ) ≤ 304 := by
    calc
      _ ≤ Real.sqrt ((304:ℝ)^2) := Real.sqrt_le_sqrt (by norm_num)
      _ = _ := by rw [Real.sqrt_sq_eq_abs]; norm_num
  have he : |lowMass N 92149-N*pairCoefficient 92149| ≤
      (1376909524992:ℝ)*Real.sqrt N := by
    rw [lowMass_eq_lowPairs]
    apply bound.trans
    calc
      _ ≤ (92149:ℝ)*(48*1024*Real.sqrt N*304) := by norm_num; gcongr
      _ = _ := by ring
  apply explicit_cutoff_transfer ex (K:=1376909524992) (D:=150)
    (by norm_num) (by norm_num) (checkpoint_margin150 hpi hT) he
  norm_num; exact hN

/-- Tight route. `sieve` and `cert` are the two new arithmetic proof
obligations; `hT` is the published coefficient certificate obligation. -/
theorem reversal92149_weighted {N : ℕ} {d : Ledger N 92149}
    (ex : Exceptions d) (hpi : Real.pi^2 < 10)
    (hT : (Real.pi^2/6)*pairCoefficient 92149 ≤ checkpointUpper)
    (sieve : SixSieve (1/3))
    (cert : weightedRows 92149 ≤ (54383466611638624:ℝ)/1000000000)
    (hN : 118302458229934223700 ≤ N) : 0 < crossingNet d := by
  have hn : (118302458229934223700:ℝ) ≤ N := by exact_mod_cast hN
  have hy : 2*(92149:ℝ) ≤ N := by linarith
  have bound := weighted_ratio_budget (N:ℝ) (1/3) 92149 hy (by norm_num) sieve
  have hc : (4*(1/3:ℝ)) * ((54383466611638624:ℝ)/1000000000) ≤ 72511289 := by norm_num
  have he : |lowMass N 92149-N*pairCoefficient 92149| ≤ (72511289:ℝ)*Real.sqrt N := by
    rw [lowMass_eq_lowPairs]
    apply bound.trans
    calc
      _ ≤ 4*(1/3:ℝ)*Real.sqrt N*((54383466611638624:ℝ)/1000000000) :=
        mul_le_mul_of_nonneg_left cert (by positivity)
      _ = (4*(1/3:ℝ)*((54383466611638624:ℝ)/1000000000))*Real.sqrt N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
  apply explicit_cutoff_transfer ex (K:=72511289) (D:=150)
    (by norm_num) (by norm_num) (checkpoint_margin150 hpi hT) he
  norm_num; exact hN

-- Exact rational / natural arithmetic smoke tests for the transfer.
example : (150*72511289:ℕ)^2+1200 = 118302458229934223700 := by decide
example : (149*72511289:ℕ)^2+1192 = 116730350007234208913 := by decide
example : (150*1376909524992:ℕ)^2+1200 = 42657296400308139133501441200 := by decide
example : (4*(54383466611638624:ℚ))/(3*1000000000) ≤ 72511289 := by norm_num
example : (3/5:ℝ)*checkpointUpper < -(1/6:ℝ)-1/149 := by norm_num [checkpointUpper]

end
end AtlasPairs
