import Band
open Finset
namespace WindCap
noncomputable section

def deadline (d q : ℕ) := d - d/q
def minQ (d s : ℕ) := d/(d-s+1)+1

theorem sharpDelay (d s q : ℕ) (hs : s ≤ d) (hq : 0 < q) :
    s ≤ deadline d q ↔ minQ d s ≤ q := by
  unfold minQ deadline
  have l : d/q ≤ d := Nat.div_le_self _ _
  have a : d/(d-s+1) < q ↔ d < q*(d-s+1) := Nat.div_lt_iff_lt_mul (by omega)
  have b : d/q < d-s+1 ↔ d < (d-s+1)*q := Nat.div_lt_iff_lt_mul hq
  rw [Nat.mul_comm q] at a
  omega

theorem earliest (F : ℕ → ℕ) (mono : Monotone F) (d cost q : ℕ) (hq : 0 < q)
    (h : ∃ s, cost ≤ F s) :
    cost ≤ F (deadline d q) ↔ Nat.find h ≤ d ∧ minQ d (Nat.find h) ≤ q := by
  constructor
  · intro z
    have t := Nat.find_min' h z
    have b : Nat.find h ≤ d := t.trans (Nat.sub_le _ _)
    exact ⟨b,(sharpDelay _ _ _ b hq).mp t⟩
  · rintro ⟨b,v⟩
    exact (Nat.find_spec h).trans (mono ((sharpDelay _ _ _ b hq).mpr v))

theorem deadlineMono (q : ℕ) (hq : 0 < q) : Monotone (fun d => deadline d q) := by
  apply monotone_nat_of_le_succ
  intro d
  have cap : (d+1)/q < d/q+2 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    have t := Nat.mod_add_div d q
    have b := Nat.mod_lt d hq
    nlinarith
  simp only [deadline]
  omega

theorem jumpTest (F G : ℕ → ℕ) (mono : Monotone F) (base : G 0 = 0)
    (q H : ℕ) (hq : 0 < q)
    (pay : ∀ d, d+1 ≤ H → G d < G (d+1) → G (d+1) ≤ F (deadline (d+1) q)) :
    ∀ d ≤ H, G d ≤ F (deadline d q) := by
  intro d
  induction d with
  | zero => simp [base]
  | succ d ih =>
    intro hd
    rcases lt_or_ge (G d) (G (d+1)) with jump | rest
    · exact pay d hd jump
    · exact rest.trans ((ih (by omega)).trans (mono (deadlineMono q hq (Nat.le_succ d))))

theorem jumpLayer (x j q : ℕ) (hq : 0 < q)
    (pay : ∀ r < 6, ∀ d, d+1 ≤ ht x →
      classStock x j 6 r d < classStock x j 6 r (d+1) →
      4^(j-4) * classStock x j 6 r (d+1) ≤
        classStock x 4 6 r (deadline (d+1) q)) :
    funded x j 6 ∧ BaseCharge x j := by
  suffices h : funded x j 6 from ⟨h,residuePay x j 6 (by decide) h⟩
  intro r hr t ht'
  have mono : Monotone (classStock x 4 6 r) := by
    intro a b ab
    unfold classStock
    exact sum_le_sum_of_subset (Icc_subset_Icc (le_refl 1) ab)
  refine le_trans (jumpTest _ (fun d => 4^(j-4)*classStock x j 6 r d)
    mono (by simp [classStock]) q (ht x) hq ?_ t ht') (mono (Nat.sub_le t _))
  intro d hd up
  exact pay r hr d hd (Nat.lt_of_mul_lt_mul_left up)
#print axioms sharpDelay
#print axioms earliest
#print axioms deadlineMono
#print axioms jumpTest
#print axioms jumpLayer
end
end WindCap
