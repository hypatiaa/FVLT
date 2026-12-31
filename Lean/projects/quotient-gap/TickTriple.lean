import OrbitSign
open Finset
namespace TickTriple

theorem phase (x y z t w : ℂ) (h : 1+w+w^2=0) :
    (x-t)+w*(y-t)+w^2*(z-t) = x+w*y+w^2*z := by
  linear_combination -t * h

theorem centered (x y z t : ℝ) :
    2*(x-t)-(y-t)-(z-t) = 2*x-y-z := by ring

theorem median (a b c t : ℝ) (h : a ≤ b) (k : b ≤ c) :
    |a-b| + |b-b| + |c-b| = c-a ∧ c-a ≤ |a-t| + |b-t| + |c-t| := by
  constructor
  · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr k)]
    simp only [sub_self, abs_zero]
    ring
  · linarith [neg_le_abs (a-t), abs_nonneg (b-t), le_abs_self (c-t)]

variable {ι : Type} (S : Finset ι) (a b c t : ι → ℝ)

def bill (S : Finset ι) (a b c t : ι → ℝ) : ℝ :=
  ∑ i ∈ S, (|a i-t i|+|b i-t i|+|c i-t i|)

theorem lower (ht : ∑ i ∈ S, t i = 0) :
    |∑ i ∈ S, a i| + |∑ i ∈ S, b i| + |∑ i ∈ S, c i| ≤ bill S a b c t := by
  have one (f : ι → ℝ) : |∑ i ∈ S, f i| ≤ ∑ i ∈ S, |f i-t i| := by
    simpa only [sum_sub_distrib,ht,sub_zero] using
      (Finset.abs_sum_le_sum_abs (fun i => f i-t i) S)
  unfold bill
  simp only [sum_add_distrib]
  exact add_le_add (add_le_add (one a) (one b)) (one c)

theorem fit (h : ∀ i ∈ S, a i ≤ b i) (ha : ∑ i ∈ S, a i ≤ 0)
    (hb : 0 ≤ ∑ i ∈ S, b i) :
    ∃ u : ι → ℝ, (∑ i ∈ S, u i) = 0 ∧ ∀ i ∈ S, a i ≤ u i ∧ u i ≤ b i := by
  by_cases hz : ∑ i ∈ S, a i = 0
  · exact ⟨a,hz,fun i hi => ⟨le_rfl,h i hi⟩⟩
  let A := ∑ i ∈ S, a i
  let B := ∑ i ∈ S, b i
  have hd : 0 < B-A := sub_pos.mpr (lt_of_lt_of_le (lt_of_le_of_ne ha hz) hb)
  let r := -A/(B-A)
  have hr : 0 ≤ r := div_nonneg (neg_nonneg.mpr ha) hd.le
  have hu : r ≤ 1 := (div_le_one hd).mpr (by dsimp [A,B]; linarith)
  refine ⟨fun i => a i + r*(b i-a i), ?_, ?_⟩
  · rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
    change A + (-A/(B-A))*(B-A) = 0
    rw [div_mul_cancel₀ _ hd.ne', add_neg_cancel]
  · intro i hi
    constructor <;> nlinarith [h i hi]

theorem aligned (ht : ∑ i ∈ S, t i = 0)
    (h : (∀ i ∈ S, a i ≤ t i) ∨ (∀ i ∈ S, t i ≤ a i)) :
    (∑ i ∈ S, |a i-t i|) = |∑ i ∈ S, a i| := by
  rcases h with l | r
  · rw [abs_of_nonpos ((sum_le_sum l).trans ht.le)]
    calc
      _ = ∑ i ∈ S, -(a i-t i) := sum_congr rfl fun i hi => abs_of_nonpos (sub_nonpos.mpr (l i hi))
      _ = _ := by rw [sum_neg_distrib,sum_sub_distrib,ht,sub_zero]
  · rw [abs_of_nonneg (ht.ge.trans (sum_le_sum r))]
    calc
      _ = ∑ i ∈ S, (a i-t i) := sum_congr rfl fun i hi => abs_of_nonneg (sub_nonneg.mpr (r i hi))
      _ = _ := by rw [sum_sub_distrib,ht,sub_zero]

theorem sharp (h : ∀ i ∈ S, a i ≤ b i) (k : ∀ i ∈ S, b i ≤ c i)
    (hc : 0 ≤ ∑ i ∈ S, c i) :
    ∃ u : ι → ℝ, (∑ i ∈ S, u i) = 0 ∧
      bill S a b c u = |∑ i ∈ S, a i| + |∑ i ∈ S, b i| + |∑ i ∈ S, c i| := by
  have H (f g : ι → ℝ) (fg : ∀ i ∈ S, f i ≤ g i) (hf : 0 ≤ ∑ i ∈ S, g i)
      (hn : ∑ i ∈ S, f i ≤ 0) := fit S f g fg hn hf
  rcases le_total (∑ i ∈ S, b i) 0 with hb|hb
  · obtain ⟨u,hu,hs⟩ := H b c k hc hb
    refine ⟨u,hu,?_⟩
    unfold bill
    rw [sum_add_distrib,sum_add_distrib,aligned S a u hu (.inl fun i hi => (h i hi).trans (hs i hi).1),
        aligned S b u hu (.inl fun i hi => (hs i hi).1),aligned S c u hu (.inr fun i hi => (hs i hi).2)]
  · rcases le_total (∑ i ∈ S, a i) 0 with ha|ha
    · obtain ⟨v,hv,hv'⟩ := H a b h hb ha
      refine ⟨v,hv,?_⟩
      unfold bill
      rw [sum_add_distrib,sum_add_distrib,aligned S a v hv (.inl fun i hi => (hv' i hi).1),
          aligned S b v hv (.inr fun i hi => (hv' i hi).2),
          aligned S c v hv (.inr fun i hi => (hv' i hi).2.trans (k i hi))]
    · obtain ⟨v,hv,hv'⟩ := H (fun i => min (a i) 0) a
        (fun _ _ => min_le_left _ _) ha (sum_nonpos fun _ _ => min_le_right _ _)
      refine ⟨v,hv,?_⟩
      unfold bill
      rw [sum_add_distrib,sum_add_distrib,aligned S a v hv (.inr fun i hi => (hv' i hi).2),
          aligned S b v hv (.inr fun i hi => (hv' i hi).2.trans (h i hi)),
          aligned S c v hv (.inr fun i hi => (hv' i hi).2.trans ((h i hi).trans (k i hi)))]

theorem third (a b c t : ℝ) (ht : t^2 = 3) :
    4*((((a-(b+c)/2 : ℝ) : ℂ) + (((c-b)*t/2 : ℝ) : ℂ)*Complex.I)^2).re =
    (2*a-b-c)^2 - 3*(b-c)^2 := by
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  linear_combination -((b-c)^2) * ht

theorem obstruction (z : ℂ) :
    (2*(-2:ℝ)-(-8)-(-1))^2 - 3*((-8:ℝ)-(-1))^2 ≠ 4 * Complex.normSq z := by
  have h := Complex.normSq_nonneg z
  norm_num
  linarith

end TickTriple
#print axioms TickTriple.phase
#print axioms TickTriple.centered
#print axioms TickTriple.median
#print axioms TickTriple.lower
#print axioms TickTriple.fit
#print axioms TickTriple.aligned
#print axioms TickTriple.sharp
#print axioms TickTriple.third
#print axioms TickTriple.obstruction
