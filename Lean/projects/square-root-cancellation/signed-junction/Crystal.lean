import Mathlib.NumberTheory.ArithmeticFunction.Moebius
open Finset
namespace Crystal2587
abbrev mu := ArithmeticFunction.moebius
def band (X : ℕ) : Finset ℕ := (Ioc (X / 2) X).filter fun q => q.Coprime 6 ∧ mu q ≠ 0
def row (q : ℕ) := q.gcd 5005
def step (d e : ℕ) : Prop := e = 5*d ∨ e = 7*d ∨ e = 11*d ∨ e = 13*d
def legal (q r : ℕ) : Prop := mu q + mu r = 0 ∧ q / row q ≠ r / row r ∧
  (row q = row r ∨ step (row q) (row r) ∨ step (row r) (row q))
def valid (X : ℕ) (f : ℕ → ℕ) : Prop := ∀ q ∈ band X,
  f q ∈ band X ∧ f (f q) = q ∧ (f q = q ∨ legal q (f q))
def leftOver (X : ℕ) (f : ℕ → ℕ) := (band X).filter fun q => f q = q
def V (X : ℕ) : ℤ := ∑ q ∈ band X, mu q

theorem conserve {X : ℕ} {f : ℕ → ℕ} (h : valid X f) : V X = ∑ q ∈ leftOver X f, mu q := by
  unfold V leftOver
  rw [← sum_filter_add_sum_filter_not (band X) (fun q => f q = q) (fun q => mu q)]
  suffices (∑ q ∈ band X with ¬ f q = q, mu q) = 0 by rw [this,add_zero]
  apply sum_involution (fun q _ => f q)
  · intro q hq
    obtain ⟨hq, hn⟩ := mem_filter.mp hq
    exact ((h q hq).2.2.resolve_left hn).1
  · intro q hq _
    exact (mem_filter.mp hq).2
  · intro q hq
    obtain ⟨hq, hn⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(h q hq).1, by rw [(h q hq).2.1]; exact Ne.symm hn⟩
  · intro q hq
    exact (h q (mem_filter.mp hq).1).2.1

theorem lower {X : ℕ} {f : ℕ → ℕ} (h : valid X f) : (V X).natAbs ≤ (leftOver X f).card := by
  rw [conserve h]
  have aux (s : Finset ℕ) : (∑ q ∈ s, mu q).natAbs ≤ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [sum_insert ha,card_insert_of_notMem ha]
      have hm : |mu a| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
      have hm' := abs_le.mp hm
      have ht := Int.natAbs_add_le (mu a) (∑ q ∈ s, mu q)
      omega
  exact aux _

def flipOn (s : Finset ℕ) (f g : ℕ → ℕ) (q : ℕ) := if q ∈ s then g q else f q

theorem flip_valid {X : ℕ} {s : Finset ℕ} {f g : ℕ → ℕ}
    (h : valid X f) (sub : s ⊆ band X) (closed : ∀ q ∈ s, f q ∈ s)
    (newPairs : ∀ q ∈ s, g q ∈ s ∧ g (g q) = q ∧ g q ≠ q ∧ legal q (g q)) :
    valid X (flipOn s f g) := by
  intro q hq
  by_cases hqs : q ∈ s
  · obtain ⟨hm,hi,_,hl⟩ := newPairs q hqs
    simp only [flipOn,ite_eq_left hqs,ite_eq_left hm]
    exact ⟨sub hm,hi,Or.inr hl⟩
  · obtain ⟨hm,hi,hl⟩ := h q hq
    have hn : f q ∉ s := fun hf => hqs (hi ▸ closed (f q) hf)
    simp only [flipOn,ite_eq_right hqs,ite_eq_right hn]
    exact ⟨hm,hi,hl⟩

theorem no_reuse {X : ℕ} {f : ℕ → ℕ} (h : valid X f) {q r : ℕ}
    (hq : q ∈ band X) (hr : r ∈ band X) (e : f q = f r) : q = r := by
  exact (h q hq).2.1.symm.trans ((congrArg f e).trans (h r hr).2.1)

theorem exact_gain {X k : ℕ} {s : Finset ℕ} {f g : ℕ → ℕ}
    (newPairs : ∀ q ∈ s, g q ≠ q) (ends : ((leftOver X f) ∩ s).card = 2*k) :
    (leftOver X (flipOn s f g)).card + 2*k = (leftOver X f).card := by
  have e : leftOver X (flipOn s f g) = leftOver X f \ s := by
    ext q
    unfold leftOver
    rw [mem_sdiff, mem_filter, mem_filter]
    by_cases hq : q ∈ s
    · simp [flipOn,hq,newPairs q hq]
    · simp [flipOn,hq]
  rw [e,← ends]
  exact card_sdiff_add_card_inter _ _
#print axioms conserve
#print axioms lower
#print axioms flip_valid
#print axioms no_reuse
#print axioms exact_gain
end Crystal2587
