import Mathlib

namespace ExceptionalPentad
open ArithmeticFunction Nat

-- Consecutive vertices of either outer five-cycle.
theorem recover (a b c d e : ℤ) :
    (a+b)-(b+c)+(c+d)-(d+e)+(e+a) = 2*a := by
  ring

theorem resolved (a b c d e : ℤ) (h₁ : a+b = 0) (h₂ : b+c = 0)
    (h₃ : c+d = 0) (h₄ : d+e = 0) (h₅ : e+a = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have h := recover a b c d e
  omega

-- Each coordinate occurs once in this sum. No reuse of the five-cycle probes.
theorem matching (a b c d e f g h i j : ℤ) :
    (a+b)+(c+d)+(e+f)+(g+h)+(i+j) = a+b+c+d+e+f+g+h+i+j := by
  ring

theorem coherent (t : ℤ) :
    (t+t)+(t+t)+(t+t)+(t+t)+(t+t) = 10*t := by
  rw [matching]
  ring

theorem sameParity {d e : ℕ} (hd : Squarefree d) (he : Squarefree e)
    (h : cardFactors d = cardFactors e) : moebius d * moebius e = 1 := by
  have eq : moebius d = moebius e := by
    rw [moebius_apply_of_squarefree hd, moebius_apply_of_squarefree he, h]
  rw [eq, ← sq, moebius_sq_eq_one_of_squarefree he]

def imag (j : ℕ) : ℤ :=
  if j % 6 = 1 ∨ j % 6 = 2 then 1 else if j % 6 = 4 ∨ j % 6 = 5 then -1 else 0

def hidden (d e : ℕ) (b : ℤ) : ℤ :=
  moebius d * moebius e * (1+b) * imag ((e-d)/2)

theorem aligned {d e : ℕ} (hd : Squarefree d) (he : Squarefree e)
    (h : cardFactors d = cardFactors e) (lt : d < e)
    (r : d % 12 = 11) (s : e % 12 = 1) (b : ℤ) :
    hidden d e b = 1+b := by
  have j : (e-d)/2 % 6 = 1 := by omega
  simp [hidden, sameParity hd he h, imag, j]

theorem positiveBand {d e : ℕ} (hd : Squarefree d) (he : Squarefree e)
    (h : cardFactors d = cardFactors e) (lt : d < e)
    (r : d % 12 = 11) (s : e % 12 = 1) (b : ℤ) (hb : 0 ≤ b) :
    1 ≤ hidden d e b := by
  rw [aligned hd he h lt r s]
  omega

-- A fixed supply of disjoint edges has a linear absolute budget.
theorem sparse (S : Finset ℕ) (w : ℕ → ℤ) (h : ∀ i ∈ S, |w i| ≤ 2) :
    |∑ i ∈ S, w i| ≤ 2 * (S.card : ℤ) := by
  calc
    _ ≤ ∑ i ∈ S, |w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, (2 : ℤ) := Finset.sum_le_sum h
    _ = _ := by simp [mul_comm]

def cycle (w : ℕ → ℤ) (a b c d e : ℕ) : Prop :=
  w a + w b = 0 ∧ w b + w c = 0 ∧ w c + w d = 0 ∧ w d + w e = 0 ∧ w e + w a = 0

theorem outerKernel (w : ℕ → ℤ)
    (h : cycle w 30 78 273 455 70) (k : cycle w 154 231 165 715 286) :
    (w 30 = 0 ∧ w 78 = 0 ∧ w 273 = 0 ∧ w 455 = 0 ∧ w 70 = 0) ∧
    (w 154 = 0 ∧ w 231 = 0 ∧ w 165 = 0 ∧ w 715 = 0 ∧ w 286 = 0) := by
  obtain ⟨a,b,c,d,e⟩ := h
  obtain ⟨f,g,i,j,l⟩ := k
  exact ⟨resolved _ _ _ _ _ a b c d e, resolved _ _ _ _ _ f g i j l⟩

theorem disjointBudget {m n : ℕ} (endpoint : Fin m × Bool → Fin n)
    (unique : Function.Injective endpoint) (w : ℕ → ℤ)
    (hw : ∀ i ∈ Finset.range m, |w i| ≤ 2) :
    |∑ i ∈ Finset.range m, w i| ≤ (n : ℤ) := by
  have h := Fintype.card_le_of_injective endpoint unique
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  have s := sparse (Finset.range m) w hw
  rw [Finset.card_range] at s
  omega

end ExceptionalPentad

#print axioms ExceptionalPentad.recover
#print axioms ExceptionalPentad.resolved
#print axioms ExceptionalPentad.matching
#print axioms ExceptionalPentad.coherent
#print axioms ExceptionalPentad.sameParity
#print axioms ExceptionalPentad.aligned
#print axioms ExceptionalPentad.positiveBand
#print axioms ExceptionalPentad.sparse
#print axioms ExceptionalPentad.outerKernel
#print axioms ExceptionalPentad.disjointBudget
