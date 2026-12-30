import FoldLedger

namespace MatchingArc

theorem mix (a b m : ℝ) (h : a < b) :
    a + ((m-a)/(b-a))*(b-a) = m := by
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')]
  ring

theorem hit (u v t : ℤ) (hu : u < t) (hv : t ≤ v) (hs : v-u ≤ 4) :
    0 ≤ v-t ∧ v-t ≤ 3 := by omega

theorem arc (u v t l : ℤ) (a : 0 ≤ u-t ∧ u-t ≤ 3)
    (b : 0 ≤ v-(t+l) ∧ v-(t+l) ≤ 3) : |(v-u)-l| ≤ 3 := by
  rw [abs_le]
  omega

theorem count (m l : ℤ) :
    (Finset.Ioc (m-l) m).card = l.toNat := by
  rw [Int.card_Ioc]
  congr 1
  omega

theorem drift (A X Y L m : ℝ) (h : |X-L| ≤ 3)
    (r : |L-(m-A)| ≤ 1) (e : |Y| ≤ 8) :
    |A+X+Y-m| ≤ 12 := by
  rw [abs_le] at *
  constructor <;> linarith

theorem pairEdit (a b : ℝ) (ha : |a| ≤ 2) (hb : |b| ≤ 2) :
    |a-b| ≤ 4 := by
  exact (abs_sub a b).trans (by linarith)

theorem edits (a b : ℝ) (ha : |a| ≤ 4) (hb : |b| ≤ 4) :
    |a+b| ≤ 8 := by
  exact (abs_add_le _ _).trans (by linarith)

theorem average {α : Type} (I : Finset α) (p e : α → ℝ) (B : ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (h : ∑ i ∈ I, p i = 1)
    (he : ∀ i ∈ I, |e i| ≤ B) : |∑ i ∈ I, p i*e i| ≤ B := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ I, p i*B := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (hp i hi)]
      exact mul_le_mul_of_nonneg_left (he i hi) (hp i hi)
    _ = B := by rw [← Finset.sum_mul, h, one_mul]

theorem recover (W D q m s C : ℝ) (hD : 1 ≤ D) (h : W = q+2*(D-1)*m)
    (hq : |q| ≤ 2*D) (hs : |s| ≤ C) (he : |s-m| ≤ 12) :
    |W| ≤ (2*C+26)*D := by
  have hm : |m| ≤ C+12 := by
    rw [abs_le] at *
    constructor <;> linarith
  have hp : 0 ≤ 2*(D-1) := by linarith
  rw [h]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg hp]
  nlinarith [mul_le_mul_of_nonneg_left hm hp, abs_nonneg s]

theorem repaired (a b c d : ℝ) (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    (hc : |c| ≤ 2) (hd : |d| ≤ 2) : |(a-b)+(c-d)| ≤ 8 := by
  exact edits _ _ (pairEdit a b ha hb) (pairEdit c d hc hd)

theorem oneRound (W D q m A X Y L C : ℝ) (hD : 1 ≤ D) (h : W = q+2*(D-1)*m)
    (hq : |q| ≤ 2*D) (hs : |A+X+Y| ≤ C) (hx : |X-L| ≤ 3)
    (hl : |L-(m-A)| ≤ 1) (hy : |Y| ≤ 8) : |W| ≤ (2*C+26)*D := by
  exact recover W D q m (A+X+Y) C hD h hq hs (drift A X Y L m hx hl hy)

end MatchingArc
#print axioms MatchingArc.repaired
#print axioms MatchingArc.oneRound
#print axioms MatchingArc.mix
#print axioms MatchingArc.hit
#print axioms MatchingArc.arc
#print axioms MatchingArc.count
#print axioms MatchingArc.drift
#print axioms MatchingArc.pairEdit
#print axioms MatchingArc.edits
#print axioms MatchingArc.average
#print axioms MatchingArc.recover
