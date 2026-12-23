import Signed
open Finset
namespace WindCap
noncomputable section
set_option maxHeartbeats 1800000

def gapIndex (e f : ℕ) := (f-e) / Nat.gcd e f
def closePairs (x d K : ℕ) := (S x d ×ˢ S x d).filter fun p =>
  p.1 < p.2 ∧ clock x d p.1 = clock x d p.2 ∧ gapIndex p.1 p.2 ≤ K
def encode (p : ℕ × ℕ) := (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, gapIndex p.1 p.2)
def decode (t : ℕ × ℕ × ℕ) := (t.2.1*t.1, t.2.1*t.1 + t.2.2*t.1)

theorem decodePair (p : ℕ × ℕ) (hp : p.1 < p.2) : decode (encode p) = p := by
  unfold decode encode gapIndex
  dsimp
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
      Nat.div_mul_cancel (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)),
      Nat.add_sub_of_le hp.le]

theorem codeRange (x d K : ℕ) (p : ℕ × ℕ) (hp : p ∈ closePairs x d K) :
    encode p ∈ Icc 1 (ht x) ×ˢ (Icc 1 (ht x) ×ˢ Icc 1 K) := by
  obtain ⟨hs,lt,_,hk⟩ := mem_filter.mp hp
  have he := (mem_product.mp hs).1
  obtain ⟨pos,hi⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp he).1).1
  have gd := Nat.gcd_dvd_left p.1 p.2
  have g := Nat.gcd_pos_of_pos_left p.2 pos
  have gp : Nat.gcd p.1 p.2 ≤ p.1 := Nat.le_of_dvd pos gd
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨g,gp.trans hi⟩,mem_product.mpr
    ⟨mem_Icc.mpr ⟨Nat.div_pos gp g,(Nat.div_le_self _ _).trans hi⟩,
    mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt lt)
      (Nat.dvd_sub (Nat.gcd_dvd_right _ _) gd)) g,hk⟩⟩⟩

def harmonicRow (x : ℕ) := ∑ i ∈ Icc 1 (ht x), (i:ℝ)⁻¹
def nearMass (x K : ℕ) := 2 * ∑ d ∈ Icc 1 (ht x),
  ∑ p ∈ closePairs x d K, (clock x d p.1 : ℝ)
def nearCross (x K : ℕ) := 2 * ∑ d ∈ Icc 1 (ht x),
  ∑ p ∈ closePairs x d K, (clock x d p.1 : ℝ) * inner ℝ (vec x d p.1) (vec x d p.2)

theorem rowMass (x d K : ℕ) (hd : 0 < d) :
    ∑ p ∈ closePairs x d K, (clock x d p.1 : ℝ) ≤
      6*x*(d:ℝ)⁻¹ * (harmonicRow x * (harmonicRow x * K)) := by
  let cost (t : ℕ × ℕ × ℕ) := 6*(x:ℝ)*(d:ℝ)⁻¹ * ((t.1:ℝ)⁻¹ * (t.2.1:ℝ)⁻¹)
  have inj : Set.InjOn encode ↑(closePairs x d K) := by
    intro p hp q hq eq
    exact (decodePair p (mem_filter.mp hp).2.1).symm.trans
      ((congrArg decode eq).trans (decodePair q (mem_filter.mp hq).2.1))
  calc
    _ ≤ ∑ p ∈ closePairs x d K, cost (encode p) := by
      apply sum_le_sum
      intro p hp
      have he := (mem_product.mp (mem_filter.mp hp).1).1
      have ep := (mem_Icc.mp (mem_filter.mp (mem_filter.mp he).1).1).1
      have t : (encode p).1 * (encode p).2.1 = p.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      unfold cost
      rw [← mul_inv, ← Nat.cast_mul,t,mul_assoc,← mul_inv,← div_eq_mul_inv,
          le_div_iff₀ (by positivity)]
      exact_mod_cast (Nat.div_mul_le_self (6*x) (d*p.1))
    _ = ∑ t ∈ (closePairs x d K).image encode, cost t := (sum_image inj).symm
    _ ≤ ∑ t ∈ Icc 1 (ht x) ×ˢ (Icc 1 (ht x) ×ˢ Icc 1 K), cost t := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
        exact codeRange x d K p hp
      · intro t _ _; unfold cost; positivity
    _ = _ := by
      simp only [sum_product, cost, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      unfold harmonicRow
      simp only [sum_mul, mul_sum]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro k _
      ring

theorem massCap (x K : ℕ) : nearMass x K ≤ 12*(x:ℝ)*K*(harmonicRow x)^3 := by
  unfold nearMass
  have r := sum_le_sum (s:=Icc 1 (ht x)) (fun d hd => rowMass x d K (mem_Icc.mp hd).1)
  apply (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← sum_mul, ← mul_sum]
  change 2*(6*(x:ℝ)*harmonicRow x*(harmonicRow x*(harmonicRow x*K))) ≤ _
  exact le_of_eq (by ring)

theorem crossCap (x K : ℕ) : |nearCross x K| ≤ nearMass x K := by
  unfold nearCross nearMass
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p _
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) ((abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (unit x d p.1) (unit x d p.2) (norm_nonneg _) (by norm_num)).trans (by norm_num)))

theorem nearU (K : ℕ) : U (fun x => nearMass x K) := by
  intro k hk
  refine ⟨(12*(K:ℝ))^k * ((3*k).factorial:ℝ) * Real.exp 1 * 3,by positivity,?_⟩
  intro x hx
  have hh := (heightRules x hx).1
  have hl := Real.log_nonneg (show (1:ℝ) ≤ ht x by exact_mod_cast hh)
  have he := Real.pow_div_factorial_le_exp _ (show 0 ≤ 1+Real.log (ht x) by positivity) (3*k)
  rw [Real.exp_add,Real.exp_log (by exact_mod_cast (show 0 < ht x by omega))] at he
  have a := (div_le_iff₀ (by positivity : 0 < ((3*k).factorial:ℝ))).mp he
  have b : (ht x:ℝ) ≤ 3*x := by exact_mod_cast (heightRules x hx).2
  have h := harmonic_le_one_add_log (ht x)
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  have t : 0 ≤ nearMass x K := by unfold nearMass; positivity
  apply (pow_le_pow_left₀ t (massCap x K) k).trans
  rw [mul_pow,← pow_mul]
  have z : 0 ≤ harmonicRow x := by unfold harmonicRow; positivity
  have q : harmonicRow x ≤ 1+Real.log (ht x) := h
  calc
    _ ≤ (12*(x:ℝ)*K)^k * ((Real.exp 1*(3*x))*(3*k).factorial) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (pow_le_pow_left₀ z q _).trans (a.trans (by gcongr))
    _ = _ := by ring

def rest (K x : ℕ) := max (excess x - nearCross x K) 0
theorem reducedTransfer (K : ℕ) (h : U (rest K)) : U A := by
  apply positiveSuffices
  intro k hk
  obtain ⟨C,hc,c⟩ := nearU K k hk
  obtain ⟨D,hd,u⟩ := h k hk
  refine ⟨2^k*(C+D),by positivity,?_⟩
  intro x hx
  have r := (le_abs_self _).trans (crossCap x K)
  have s : excess x - nearCross x K ≤ rest K x := le_max_left _ _
  have w : 0 ≤ rest K x := le_max_right _ _
  have p : 0 ≤ surplus x := le_max_right _ _
  have q : 0 ≤ nearMass x K := (abs_nonneg _).trans (crossCap x K)
  rw [mul_assoc,add_mul]
  rcases le_total (rest K x) (nearMass x K) with h1|h1
  · have b : surplus x ≤ 2 * nearMass x K := max_le (by linarith) (by positivity)
    apply (pow_le_pow_left₀ p b k).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left ((c x hx).trans (le_add_of_nonneg_right (by positivity))) (by positivity)
  · have b : surplus x ≤ 2 * rest K x := max_le (by linarith) (by positivity)
    apply (pow_le_pow_left₀ p b k).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left ((u x hx).trans (le_add_of_nonneg_left (by positivity))) (by positivity)
#print axioms decodePair
#print axioms massCap
#print axioms crossCap
#print axioms nearU
#print axioms reducedTransfer

def partNet (x d n : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :=
  ∑ e ∈ members x d n, ∑ f ∈ members x d n,
    if P e f then (if e = f then (0:ℝ) else inner ℝ (vec x d e) (vec x d f)) else 0
def shared (x d n : ℕ) := partNet x d n (fun e f => 1 < Nat.gcd e f)
def other (x d n : ℕ) := partNet x d n (fun e f => ¬1 < Nat.gcd e f)

theorem pairSplit (x d n : ℕ) : shared x d n + other x d n = cross x d n := by
  unfold shared other partNet cross
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  by_cases h : 1 < Nat.gcd e f <;> simp [h]

-- Equal clock weight within a packet. Pair indices below min(P,N) are used once.
theorem noReuse (P N : ℕ) :
    (∃ f : Fin (min P N) ↪ Fin P, ∃ g : Fin (min P N) ↪ Fin N,
      ∀ i, (f i).val = (g i).val) ∧
    (∀ k : ℕ, (Fin k ↪ Fin P) → (Fin k ↪ Fin N) → k ≤ min P N) ∧
    ((P - min P N : ℕ):ℝ) = max ((P:ℝ)-N) 0 := by
  refine ⟨⟨Fin.castLEEmb (min_le_left _ _),Fin.castLEEmb (min_le_right _ _),fun _ => rfl⟩,?_,?_⟩
  · intro k f g
    have a := Fintype.card_le_of_injective f f.injective
    have b := Fintype.card_le_of_injective g g.injective
    simp only [Fintype.card_fin] at a b
    exact le_min a b
  · rw [Nat.cast_sub (min_le_left _ _),Nat.cast_min]
    rcases le_total (P:ℝ) N with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_self]
    · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]

def separated (x : ℕ) := ∑ d ∈ Icc 1 (ht x), ∑ n ∈ ticks x d,
  (n:ℝ) * (max (shared x d n) 0 + max (other x d n) 0)
def pooled (x : ℕ) := ∑ d ∈ Icc 1 (ht x), ∑ n ∈ ticks x d,
  (n:ℝ) * max (cross x d n) 0

theorem exactLoss (x : ℕ) :
    2 * (separated x - pooled x) = ∑ d ∈ Icc 1 (ht x), ∑ n ∈ ticks x d,
      (n:ℝ) * (|shared x d n| + |other x d n| - |cross x d n|) := by
  unfold separated pooled
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro d _
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro n _
  rw [← pairSplit]
  have z (a b : ℝ) : 2*(max a 0 + max b 0 - max (a+b) 0) = |a|+|b|-|a+b| := by
    simp only [abs_eq_max_neg]
    grind
  rw [← z]
  ring

theorem costOrder (x : ℕ) : surplus x ≤ pooled x ∧ pooled x ≤ separated x := by
  unfold surplus pooled separated
  rw [signedPairs]
  constructor
  · refine max_le (sum_le_sum ?_) (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ =>
      mul_nonneg (by positivity) (le_max_right _ _))))
    intro d _
    exact sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  · apply sum_le_sum
    intro d _
    apply sum_le_sum
    intro n _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← pairSplit]
    exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem separateTransfer (h : U separated) : U A := by
  apply positiveSuffices
  intro k hk
  obtain ⟨c,hc,u⟩ := h k hk
  exact ⟨c,hc,fun x hx => (pow_le_pow_left₀ (le_max_right _ _) ((costOrder x).1.trans
    (costOrder x).2) k).trans (u x hx)⟩
#print axioms pairSplit
#print axioms noReuse
#print axioms exactLoss
#print axioms costOrder
#print axioms separateTransfer

theorem sameGcdBothSigns :
    355 ∈ members 49409 77 10 ∧ 365 ∈ members 49409 77 10 ∧ 385 ∈ members 49409 77 10 ∧
    Nat.gcd 355 365 = 5 ∧ Nat.gcd 365 385 = 5 ∧
    inner ℝ (vec 49409 77 355) (vec 49409 77 365) = 1 ∧
    inner ℝ (vec 49409 77 365) (vec 49409 77 385) = -1 := by
  have mem : 355 ∈ members 49409 77 10 ∧ 365 ∈ members 49409 77 10 ∧
      385 ∈ members 49409 77 10 := by
    simp only [members,S,slow,supp,mem_filter,mem_Icc]
    decide +kernel
  refine ⟨mem.1,mem.2.1,mem.2.2,by decide,by decide,?_⟩
  have a : clock 49409 77 355 = 10 := by decide
  have b : clock 49409 77 365 = 10 := by decide
  have c : clock 49409 77 385 = 10 := by decide
  have u : (77:ℕ).primeFactors.card = 2 := by decide +kernel
  have v : (355:ℕ).primeFactors.card = 2 := by decide +kernel
  have w : (365:ℕ).primeFactors.card = 2 := by decide +kernel
  have z : (385:ℕ).primeFactors.card = 3 := by decide +kernel
  norm_num [vec,a,b,c,u,v,w,z,EuclideanSpace.inner_single_left]
#print axioms sameGcdBothSigns

theorem fiveMembers : members 3334 35 6 = {83,85,89,91,95} := by
  ext e
  constructor
  · intro h
    have original := h
    obtain ⟨hs,c⟩ := mem_filter.mp h
    have he := (mem_filter.mp (mem_filter.mp hs).1).1
    have ep := (mem_Icc.mp he).1
    have a : 6*(35*e) ≤ 6*3334 := (Nat.le_div_iff_mul_le (by omega : 0 < 35*e)).mp c.ge
    have b : 6*3334 < 7*(35*e) := (Nat.div_lt_iff_lt_mul (by omega : 0 < 35*e)).mp
      (show clock 3334 35 e < 7 by omega)
    have l : 82 ≤ e := by omega
    have u : e ≤ 95 := by omega
    interval_cases e <;> first | decide | (exfalso; revert original; simp only [members,S,slow,supp,mem_filter,mem_Icc]; decide +kernel)
  · intro h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> simp only [members,S,slow,supp,mem_filter,mem_Icc] <;> decide +kernel

set_option maxRecDepth 6000 in
theorem localDeficit : shared 3334 35 6 = 2 ∧ other 3334 35 6 = -6 := by
  have u : (35:ℕ).primeFactors.card = 2 := by decide +kernel
  have a : (83:ℕ).primeFactors.card = 1 := by decide +kernel
  have b : (85:ℕ).primeFactors.card = 2 := by decide +kernel
  have c : (89:ℕ).primeFactors.card = 1 := by decide +kernel
  have d : (91:ℕ).primeFactors.card = 2 := by decide +kernel
  have e : (95:ℕ).primeFactors.card = 2 := by decide +kernel
  norm_num [shared, other, partNet, fiveMembers, sum_insert, vec,clock,
    EuclideanSpace.inner_single_left,u,a,b,c,d,e]
#print axioms localDeficit
theorem onlyShared :
    ((members 3334 35 6 ×ˢ members 3334 35 6).filter
      (fun p => p.1 ≠ p.2 ∧ 1 < Nat.gcd p.1 p.2)) = {(85,95),(95,85)} := by
  rw [fiveMembers]
  decide +kernel

theorem sameClockSign (x d n e f : ℕ) (he : e ∈ members x d n) (hf : f ∈ members x d n) :
    inner ℝ (vec x d e) (vec x d f) =
    (-1:ℝ)^(e.primeFactors.card + f.primeFactors.card) := by
  have a := (mem_filter.mp he).2
  have b := (mem_filter.mp hf).2
  have z : ((-1:ℝ)^d.primeFactors.card)^2 = 1 := by
    rw [← pow_mul,mul_comm,pow_mul]; norm_num
  by_cases h : n % 72 < 36 <;> simp [vec,a,b,h,EuclideanSpace.inner_single_left,pow_add] <;>
    linear_combination ((-1:ℝ)^e.primeFactors.card * (-1:ℝ)^f.primeFactors.card) * z

#print axioms onlyShared
#print axioms sameClockSign
end
end WindCap
