import Scale
namespace AtlasPairs
open Finset ArithmeticFunction UniqueFactorizationMonoid
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

def prefixMu (h : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≤ h then μ n else 0, by simp⟩

def kernelMu (h n : ℕ) : ℤ :=
  -∑ d ∈ n.divisors, (prefixMu h * prefixMu h) d

theorem tail_vanish {h n : ℕ} (hn : n < (h+1)^2) :
    ((μ - prefixMu h) * (μ - prefixMu h) * (ζ : ArithmeticFunction ℤ)) n = 0 := by
  rw [coe_mul_zeta_apply]
  apply sum_eq_zero
  intro d hd
  have le := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  rintro ⟨a,b⟩ hb
  have ab : a * b = d := (Nat.mem_divisorsAntidiagonal.mp hb).1
  have sm (x : ℕ) (hx : x ≤ h) : (μ - prefixMu h) x = 0 := by
    change μ x - (if x ≤ h then μ x else 0) = 0
    simp [hx]
  by_cases ha : a ≤ h
  · exact mul_eq_zero_of_left (sm a ha) _
  have hb' : b ≤ h := by
    by_contra! hlt
    have := Nat.mul_le_mul (show h+1 ≤ a by omega) (show h+1 ≤ b by omega)
    rw [sq] at hn
    omega
  exact mul_eq_zero_of_right _ (sm b hb')

theorem reconstruction {h n : ℕ} (hn : n < (h+1)^2) :
    kernelMu h n = μ n - 2 * prefixMu h n := by
  have idz : (μ - prefixMu h) * (μ - prefixMu h) * (ζ : ArithmeticFunction ℤ) =
      μ - prefixMu h - prefixMu h + prefixMu h * prefixMu h * ζ := by
    calc
      _ = μ * (μ * ζ) - prefixMu h * (μ * ζ) - prefixMu h * (μ * ζ) +
          prefixMu h * prefixMu h * ζ := by ring
      _ = _ := by rw [moebius_mul_coe_zeta]; simp
  have ht := tail_vanish hn
  rw [idz,ArithmeticFunction.add_apply,coe_mul_zeta_apply] at ht
  change μ n - prefixMu h n - prefixMu h n +
    (∑ d ∈ n.divisors, (prefixMu h * prefixMu h) d) = 0 at ht
  unfold kernelMu
  linarith

theorem masked_exact {h n : ℕ} (lo : h < n) (hi : n < (h+1)^2) :
    kernelMu h n = μ n := by
  rw [reconstruction hi]
  have : prefixMu h n = 0 := by
    change (if n ≤ h then μ n else 0) = 0
    simp [lo.not_ge]
  rw [this]; ring

theorem band_prediction {N h : ℕ} (lo : 2*h ≤ N) (hi : N < (h+1)^2) :
    (∑ n ∈ denominatorBand N, (kernelMu h n : ℝ)) = bandSum N := by
  apply sum_congr rfl
  intro n hn
  simp only [denominatorBand,mem_filter,mem_Icc] at hn
  rw [masked_exact (by omega : h < n) (by omega)]

theorem composite_prediction {N h : ℕ} (lo : 2*h ≤ N) (hi : N < (h+1)^2) :
    (∑ n ∈ otherBand N, (kernelMu h n : ℝ)) = otherSum N := by
  apply sum_congr rfl
  intro n hn
  have b := (mem_sdiff.mp hn).1
  simp only [denominatorBand,mem_filter,mem_Icc] at b
  rw [masked_exact (by omega : h < n) (by omega)]

theorem no_shared_band_prime {N p n : ℕ}
    (hp : p ∈ primeBand N) (hn : n ∈ otherBand N) : ¬ p ∣ n := by
  have ne : n ≠ p := fun e => (mem_sdiff.mp hn).2 (e.symm ▸ hp)
  have hb := (mem_sdiff.mp hn).1
  have h := (mem_filter.mp hp).1
  simp only [denominatorBand,mem_filter,mem_Icc] at hb h
  rintro ⟨k,hk⟩
  have h2 : 2 ≤ k := by
    by_contra! hh
    interval_cases k <;> simp_all
  have := Nat.mul_le_mul_left p h2
  omega

def disjointMu (h n : ℕ) : ℤ :=
  -∑ d ∈ (n.divisors.filter Squarefree), (prefixMu h * prefixMu h) d

theorem prefix_support {h a : ℕ} (ha : prefixMu h a ≠ 0) : Squarefree a := by
  by_contra hns
  apply ha
  change (if a ≤ h then μ a else 0) = 0
  simp [moebius_eq_zero_of_not_squarefree hns]

theorem disjoint_criterion {h a b : ℕ} (ha : prefixMu h a ≠ 0) (hb : prefixMu h b ≠ 0) :
    Squarefree (a*b) ↔ a.Coprime b := by
  exact ⟨Nat.coprime_of_squarefree_mul, fun hc =>
    (Nat.squarefree_mul hc).mpr ⟨prefix_support ha,prefix_support hb⟩⟩

theorem radical_mask {n : ℕ} (hn : 0 < n) (h : ℕ) :
    disjointMu h n = kernelMu h (radical n) := by
  have e : n.divisors.filter Squarefree = (radical n).divisors := by
    ext a
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd,_⟩,hs⟩
      exact ⟨(dvd_radical_iff hs.isRadical hn.ne').mpr hd,radical_ne_zero⟩
    · rintro ⟨hd,_⟩
      exact ⟨⟨hd.trans radical_dvd_self,hn.ne'⟩,squarefree_radical.squarefree_of_dvd hd⟩
  unfold disjointMu kernelMu
  rw [e]

theorem squarefree_agree {n : ℕ} (hs : Squarefree n) (h : ℕ) :
    disjointMu h n = kernelMu h n := by
  have e : n.divisors.filter Squarefree = n.divisors :=
    filter_true_of_mem fun _ hd => hs.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
  unfold disjointMu kernelMu
  rw [e]

theorem radical_value {n h : ℕ} (lo : h < n) (hi : n < (h+1)^2) :
    disjointMu h n = if radical n ≤ h then -μ (radical n) else μ (radical n) := by
  have hn : 0 < n := by omega
  have hr : radical n < (h+1)^2 := lt_of_le_of_lt (Nat.le_of_dvd hn radical_dvd_self) hi
  rw [radical_mask hn, reconstruction hr]
  change μ (radical n) - 2 * (if radical n ≤ h then μ (radical n) else 0) = _
  split <;> ring

theorem overlap_exact {n h : ℕ} (lo : h < n) (hi : n < (h+1)^2) :
    |kernelMu h n - disjointMu h n| = if Squarefree n then 0 else 1 := by
  by_cases hs : Squarefree n
  · rw [squarefree_agree hs,sub_self,abs_zero,ite_eq_left hs]
  · rw [masked_exact lo hi,moebius_eq_zero_of_not_squarefree hs,zero_sub,abs_neg,
      radical_value lo hi,ite_eq_right hs]
    split <;> simp only [abs_neg, abs_moebius_eq_one_of_squarefree squarefree_radical]

def disjointBand (N h : ℕ) : ℝ :=
  ∑ n ∈ denominatorBand N, (disjointMu h n : ℝ)
def overlapBand (N h : ℕ) : ℝ :=
  ∑ n ∈ denominatorBand N, ((kernelMu h n : ℝ) - disjointMu h n)

theorem signed_repair {N h : ℕ} (lo : 2*h ≤ N) (hi : N < (h+1)^2) :
    bandSum N = disjointBand N h + overlapBand N h := by
  unfold overlapBand disjointBand
  rw [sum_sub_distrib, band_prediction lo hi]
  ring

theorem repair_improves {N h : ℕ} (lo : 2*h ≤ N) (hi : N < (h+1)^2) :
    |bandSum N| < |disjointBand N h| ↔
      overlapBand N h * (2 * disjointBand N h + overlapBand N h) < 0 := by
  rw [signed_repair lo hi, ← sq_lt_sq]
  constructor <;> intro e <;> nlinarith

end
end AtlasPairs

