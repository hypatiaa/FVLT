import Cross
open Finset
namespace WindCap
noncomputable section
set_option maxHeartbeats 1600000
def guaranteed (h : ℕ) (l u : ℕ → ℝ) :=
  (Icc 1 h).filter fun n => 16 < l n ∧ u n ≤ 32
def possible (h : ℕ) (l u : ℕ → ℝ) :=
  (Icc 1 h).filter fun n => 32 < u n ∧ l n ≤ 64

theorem packetBounds (x d h : ℕ) (hh : ht x = h) (l u : ℕ → ℝ)
    (bounds : ∀ n ∈ Icc 1 h, l n ≤ ‖packet x d n‖ ∧ ‖packet x d n‖ ≤ u n) :
    guaranteed h l u ⊆ layer x d 4 ∧ layer x d 5 ⊆ possible h l u := by
  constructor
  · intro n hn
    obtain ⟨i,a,b⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := bounds n i
    have pos := a.trans_le lo
    have t : n ∈ ticks x d := by
      by_contra neg
      have em : (S x d).filter (fun e => clock x d e = n) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        exact neg (mem_image.mpr (mem_filter.mp he |> fun z => ⟨e,z.1,z.2⟩))
      norm_num [packet,em] at pos
    exact (layers x d n 4).mpr ⟨t,le_rfl,by norm_num; exact pos,by norm_num; exact hi.trans b⟩
  · intro n hn
    obtain ⟨t,_,a,b⟩ := (layers x d n 5).mp hn
    have i : n ∈ Icc 1 h := by
      obtain ⟨e,he,eq⟩ := mem_image.mp t
      obtain ⟨hs,lt⟩ := mem_filter.mp he
      have ub := (mem_Icc.mp (mem_filter.mp hs).1).2
      exact mem_Icc.mpr ⟨(dual x d n t).1,by omega⟩
    obtain ⟨lo,hi⟩ := bounds n i
    norm_num at a b
    exact mem_filter.mpr ⟨i,a.trans_le hi,lo.trans b⟩

def bank (f : ℕ → Finset ℕ) (r t : ℕ) :=
  ∑ d ∈ Icc 1 t, if d%6 = r then (f d).card^2 else 0

theorem bankMono (f g : ℕ → Finset ℕ) (r t : ℕ)
    (sub : ∀ d ∈ Icc 1 t, f d ⊆ g d) : bank f r t ≤ bank g r t := by
  apply sum_le_sum
  intro d hd
  split
  · exact Nat.pow_le_pow_left (card_le_card (sub d hd)) _
  · exact le_rfl

theorem wholeBand (h X Y : ℕ) (l u : ℕ → ℕ → ℝ)
    (height : ∀ x ∈ Icc X Y, ht x = h)
    (bounds : ∀ x ∈ Icc X Y, ∀ d ∈ Icc 1 h, ∀ n ∈ Icc 1 h,
      l d n ≤ ‖packet x d n‖ ∧ ‖packet x d n‖ ≤ u d n)
    (cash : ∀ r < 6, ∀ t ≤ h,
      4 * bank (fun d => possible h (l d) (u d)) r t ≤
        bank (fun d => guaranteed h (l d) (u d)) r t) :
    ∀ x ∈ Icc X Y, funded x 5 6 ∧ BaseCharge x 5 := by
  intro x hx
  suffices q : funded x 5 6 from ⟨q,residuePay x 5 6 (by decide) q⟩
  intro r hr t ht'
  rw [height x hx] at ht'
  have b (d) (hd : d ∈ Icc 1 t) := packetBounds x d h (height x hx) (l d) (u d)
    (bounds x hx d (Icc_subset_Icc (le_refl 1) ht' hd))
  exact (Nat.mul_le_mul_left 4 (bankMono (fun d => layer x d 5)
    (fun d => possible h (l d) (u d)) r t (fun d hd => (b d hd).2))).trans
    ((cash r hr t ht').trans (bankMono _ (fun d => layer x d 4) r t (fun d hd => (b d hd).1)))
#print axioms packetBounds
#print axioms wholeBand

-- If a packet is a difference of two prefix sums, bound its magnitude
-- by allowing the two endpoints to move independently.
theorem intervalDiff (a b c d v w : ℝ)
    (hv : a ≤ v ∧ v ≤ b) (hw : c ≤ w ∧ w ≤ d) :
    max 0 (max (a-d) (c-b)) ≤ |v-w| ∧ |v-w| ≤ max (b-c) (d-a) := by
  constructor
  · exact max_le (abs_nonneg _) (max_le
      ((sub_le_sub hv.1 hw.2).trans (le_abs_self _))
      ((sub_le_sub hw.1 hv.2).trans (by rw [abs_sub_comm];exact le_abs_self _)))
  · rw [abs_le]
    exact ⟨by linarith [le_max_right (b-c) (d-a)], (sub_le_sub hv.2 hw.1).trans (le_max_left _ _)⟩

theorem clockBand (x d e n : ℕ) (hd : 0 < d) (he : 0 < e) (hn : 0 < n) :
    clock x d e = n ↔ 6*x/(d*(n+1)) < e ∧ e ≤ 6*x/(d*n) := by
  unfold clock
  rw [ show (6*x/(d*e) = n) ↔ n ≤ 6*x/(d*e) ∧ 6*x/(d*e) < n+1 by omega, Nat.le_div_iff_mul_le (by positivity : 0 < d*e),
    Nat.div_lt_iff_lt_mul (by positivity : 0 < d*e),
    Nat.div_lt_iff_lt_mul (by positivity : 0 < d*(n+1)),
    Nat.le_div_iff_mul_le (by positivity : 0 < d*n)]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> nlinarith only [a,b]
#print axioms intervalDiff
#print axioms clockBand
end
end WindCap

namespace WindCap
open Finset
theorem advanceRanks (x j m r q : ℕ)
    (h : ∀ t ≤ ht x, 4^(j-4)*classStock x j m r t ≤
       classStock x 4 m r (t-t/q)) :
    ∃ f : Fin (classStock x j m r (ht x)) × Fin (4^(j-4)) →
          Fin (classStock x 4 m r (ht x)),
      Function.Injective f ∧ ∀ t ≤ ht x, ∀ p, p.1.val < classStock x j m r t →
        (f p).val < classStock x 4 m r (t-t/q) := by
  let w := 4^(j-4)
  have bound (a b n : ℕ) (ha : a < classStock x j m r n) (hb : b < w)
      (hn : n ≤ ht x) : w*a+b < classStock x 4 m r (n-n/q) := by
    calc
      _ < w*(a+1) := by rw [mul_add,mul_one];omega
      _ ≤ _ := (Nat.mul_le_mul_left w ha).trans (h n hn)
  have mono : classStock x 4 m r (ht x-ht x/q) ≤ classStock x 4 m r (ht x) := by
    unfold classStock
    exact sum_le_sum_of_subset (Icc_subset_Icc (le_refl 1) (Nat.sub_le _ _))
  refine ⟨fun p => ⟨w*p.1.val+p.2.val,(bound _ _ _ p.1.isLt p.2.isLt le_rfl).trans_le mono⟩,?_,?_⟩
  · intro p q e
    have z : w*p.1.val+p.2.val = w*q.1.val+q.2.val := congrArg Fin.val e
    have lt (a b c : ℕ) (hab : a < b) (hc : c < w) : w*a+c < w*b := by
      have t := Nat.mul_le_mul_left w hab
      rw [Nat.succ_eq_add_one,mul_add,mul_one] at t
      omega
    have t : p.1.val = q.1.val := by
      rcases lt_trichotomy p.1.val q.1.val with l|l|l
      · have v := lt _ _ _ l p.2.isLt
        omega
      · exact l
      · have v := lt _ _ _ l q.2.isLt
        omega
    rw [t] at z
    exact Prod.ext (Fin.ext t) (Fin.ext (Nat.add_left_cancel z))
  · intro t ht' p hp
    exact bound _ _ _ hp p.2.isLt ht'
#print axioms advanceRanks
end WindCap
