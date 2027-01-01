import Mathlib

namespace FVLT.Poles

-- L is the pullback of the principal subgroup to the three marked places.
abbrev Trip := ℤ × ℤ × ℤ
def moveA : Trip := (-2,1,1)
def moveB : Trip := (1,-2,1)

def Supported (L : AddSubgroup Trip) (n : ℕ) : Prop :=
  ∃ b c : ℤ, 0 ≤ b ∧ 0 ≤ c ∧ (-(n : ℤ),b,c) ∈ L

theorem orderThree (L : AddSubgroup Trip) (h : moveA ∈ L) (k : moveB ∈ L) :
    ((-3,3,0) : Trip) ∈ L := by
  have e : ((-3,3,0) : Trip) = moveA - moveB := by decide
  rw [e]
  exact L.sub_mem h k

theorem allOrders (L : AddSubgroup Trip) (h : moveA ∈ L) (k : moveB ∈ L)
    (n : ℕ) (hn : 2 ≤ n) : Supported L n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : n = 2
    · subst n
      exact ⟨1,1,by decide,by decide, h⟩
    by_cases h3 : n = 3
    · subst n
      exact ⟨3,0,by decide,by decide, orderThree L h k⟩
    obtain ⟨b,c,hb,hc,hm⟩ := ih (n-2) (by omega) (by omega)
    refine ⟨b+1,c+1,by omega,by omega,?_⟩
    have eq : (-(n : ℤ),b+1,c+1) =
        ((-((n-2 : ℕ) : ℤ),b,c) : Trip) + moveA := by
      change (-(n : ℤ),b+1,c+1) = (-((n-2 : ℕ) : ℤ) + (-2),b+1,c+1)
      congr 1
      omega
    rw [eq]
    exact L.add_mem hm h

-- S may also contain pole orders witnessed by functions with zeros off the marks.
theorem gaps (L : AddSubgroup Trip) (h : moveA ∈ L) (k : moveB ∈ L)
    (S : Set ℕ) (inc : ∀ n, Supported L n → n ∈ S) :
    {n : ℕ | 0 < n ∧ n ∉ S} ⊆ ({1} : Set ℕ) := by
  intro n hn
  change 0 < n ∧ n ∉ S at hn
  change n = 1
  by_contra ne
  exact hn.2 (inc n (allOrders L h k n (by omega)))

theorem gapGenus (L : AddSubgroup Trip) (h : moveA ∈ L) (k : moveB ∈ L)
    (S : Set ℕ) (inc : ∀ n, Supported L n → n ∈ S) :
    {n : ℕ | 0 < n ∧ n ∉ S}.ncard ≤ 1 := by
  have ub := Set.ncard_le_ncard (gaps L h k S inc) (Set.finite_singleton 1)
  simpa using ub

-- A moveB interface avoids assuming the gap theorem. Only one large
-- Riemann-Roch evaluation and strict growth at supported orders are used.
theorem genusBound (L : AddSubgroup Trip) (h : moveA ∈ L) (k : moveB ∈ L)
    (ell : ℕ → ℕ) (base : 1 ≤ ell 1)
    (jump : ∀ n, Supported L (n+1) → ell n < ell (n+1))
    (g N : ℕ) (pos : 1 ≤ N) (rr : ell N + g = N + 1) : g ≤ 1 := by
  have lower : ∀ n : ℕ, n+1 ≤ ell (n+1) := by
    intro n
    induction n with
    | zero => exact base
    | succ n ih =>
      have step := jump (n+1) (allOrders L h k _ (by omega))
      omega
  have bound := lower (N-1)
  rw [Nat.sub_add_cancel pos] at bound
  omega

end FVLT.Poles
