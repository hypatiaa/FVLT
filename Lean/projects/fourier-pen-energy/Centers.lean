import FourierHelix
open FourierHelix Finset
namespace Centers
-- b/q is the reduced offset t₂/Q. s and a=t₁ are integers.
def crossing (b q s : ℤ) := ∃ k : ℤ, 2*b*s = q*(2*k+1)
noncomputable def offset (b q s : ℤ) : ℝ := (b:ℝ)*s/q
noncomputable def center (a s : ℤ) : ℂ := phase (a*(s:ℝ))
noncomputable def comb (a b q s : ℤ) : ℂ :=
  phase (a*(s:ℝ) - offset b q s) + center a s + phase (a*(s:ℝ) + offset b q s)

lemma zero_iff (x : ℝ) : phase (-x) + phase x = 0 ↔ ∃ k : ℤ, 2*x = 2*k+1 := by
  have hu : phase x ≠ 0 := Complex.exp_ne_zero _
  have h1 : phase (-1) = -1 := by
    rw [phase_neg]
    have h : phase 1 = -1 := by simp [phase]
    rw [h]; norm_num
  have idn : phase (2*x + -1) = -(phase x * phase x) := by
    rw [two_mul, phase_add, phase_add, h1]; ring
  have eq : phase (-x) + phase x = 0 ↔ phase (2*x + -1) = 1 := by
    rw [idn, phase_neg, ← mul_eq_zero_iff_right hu]
    rw [add_mul, inv_mul_cancel₀ hu]
    constructor <;> intro h <;> linear_combination -h
  rw [eq, phase_eq_one_iff]
  exact exists_congr fun k => by constructor <;> intro h <;> linarith

theorem outer_iff {b q s : ℤ} (hq : q ≠ 0) :
    phase (-(offset b q s)) + phase (offset b q s) = 0 ↔ crossing b q s := by
  rw [zero_iff, crossing]
  have hn : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  refine exists_congr fun k => ?_
  unfold offset
  rw [← mul_div_assoc, div_eq_iff hn, mul_comm _ (q:ℝ), ← mul_assoc]
  norm_cast

theorem odd_index {b q s : ℤ} (hq : q ≠ 0) (hc : IsCoprime b q) (hs : crossing b q s) :
    ∃ j : ℤ, 2*s = q*(2*j+1) := by
  obtain ⟨k,hk⟩ := hs
  obtain ⟨u,v,h⟩ := hc
  let r := u*(2*k+1)+v*(2*s)
  have hr : 2*s = q*r := by unfold r; linear_combination u*hk - 2*s*h
  have he : b*r = 2*k+1 := by
    apply mul_left_cancel₀ hq
    linear_combination hk - b*hr
  have ho : r%2 = 1 := by
    by_contra hn
    have h0 : r%2 = 0 := by omega
    have hm := congrArg (fun z : ℤ => z%2) he
    rw [Int.mul_emod, h0] at hm
    omega
  exact ⟨r/2,by rw [show 2*(r/2)+1=r by omega]; exact hr⟩

theorem coherent {b q s : ℤ} (hq : q ≠ 0) (hc : IsCoprime b q)
    (hs : crossing b q s) (a : ℤ) : comb a b q s = center a (q/2) := by
  have ho := (outer_iff hq).mpr hs
  have hz : comb a b q s = center a s := by
    unfold comb center
    rw [sub_eq_add_neg, phase_add, phase_add]
    linear_combination phase ((a:ℝ)*s) * ho
  obtain ⟨j,hj⟩ := odd_index hq hc hs
  have he : 2*s = 2*(q*j)+q := by linear_combination hj
  have hi : a*s = a*(q/2) + 2*(a*(s-q*j)*j) := by
    have hq2 : q=2*(s-q*j) := by omega
    have hh : q/2=s-q*j := by omega
    rw [hh]
    linear_combination a*j*hq2
  have hr : (a:ℝ)*s = (a:ℝ)*((q/2:ℤ):ℝ) + 2*((a*(s-q*j)*j:ℤ):ℝ) := by exact_mod_cast hi
  rw [hz, center, center, hr, phase_add, (phase_eq_one_iff _).mpr ⟨a*(s-q*j)*j,rfl⟩, mul_one]

theorem sum_crossings {b q : ℤ} (hq : q ≠ 0) (hc : IsCoprime b q)
    (a : ℤ) (S : Finset ℤ) (hS : ∀ s ∈ S, crossing b q s) (w : ℤ → ℂ) :
    (∑ s ∈ S, w s * comb a b q s) = (∑ s ∈ S, w s) * center a (q/2) := by
  rw [sum_mul]
  exact sum_congr rfl fun s hs => by rw [coherent hq hc (hS s hs)]
end Centers
#print axioms Centers.sum_crossings
