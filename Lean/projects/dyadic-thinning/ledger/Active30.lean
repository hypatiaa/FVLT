import Budget30
open Finset Disp23
namespace Sign30
def events (X b d : ℕ) (P : ℕ → Prop) [DecidablePred P] :=
  ∑ i ∈ Ico (X/d) (X/b), if P (i+1) then 1 else (0:ℕ)
theorem charge (X b d : ℕ) (hb : 0 < b) (hd : b ≤ d)
    (P : ℕ → Prop) [DecidablePred P] (h : ∀ g, P g → g.Coprime 6) :
    events X b d P ≤ slots X b d := by
  have l : X/d ≤ X/b := Nat.div_le_div_left hd hb
  unfold slots stock events
  rw [← sum_range_add_sum_Ico (fun i => if (i+1).Coprime 6 then 1 else (0:ℕ)) l,
    Nat.add_sub_cancel_left]
  apply sum_le_sum
  intro i _
  by_cases hi : P (i+1)
  · rw [ite_eq_left hi, ite_eq_left (h _ hi)]
  · rw [ite_eq_right hi]; exact Nat.zero_le _
def pay (X b d : ℕ) := events X b d (fun g => c (g*b) ≠ 0)
theorem payCap (X b d : ℕ) (hb : 0 < b) (hd : b ≤ d) :
    pay X b d ≤ slots X b d := by
  apply charge X b d hb hd
  intro g hg
  by_contra hc
  apply hg
  rw [product]
  have he : c g = 0 := by simp [c,hc]
  rw [he]
  split <;> simp
def activeBill (X : ℕ) := 3*pay X 1 2 +
    6*(pay X 11 14 + pay X 23 26 + pay X 19 34 + pay X 31 35)
theorem activeCap (X : ℕ) : 100*activeBill X ≤ 61*X+4500 := by
  have a := billCap X
  have b := payCap X 1 2 (by decide) (by decide)
  have c1 := payCap X 11 14 (by decide) (by decide)
  have d := payCap X 23 26 (by decide) (by decide)
  have e := payCap X 19 34 (by decide) (by decide)
  have f := payCap X 31 35 (by decide) (by decide)
  unfold bill at a
  unfold activeBill
  omega
#print axioms charge
#print axioms payCap
#print axioms activeCap
end Sign30
