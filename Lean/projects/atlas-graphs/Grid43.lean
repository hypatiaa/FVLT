import Mathlib
namespace Grid43
variable {I : Type} [DecidableEq I]
def inc (x : I → ℕ) (i : I) : I → ℕ := fun k => x k + if k = i then 1 else 0
def Step (x y : I → ℕ) : Prop := ∃ i, y = inc x i

theorem square (x : I → ℕ) (i j : I) : inc (inc x i) j = inc (inc x j) i := by
  funext k
  simp only [inc]
  omega

theorem choices {x y z : I → ℕ} {i j : I} (h : y = inc (inc x i) j)
    (a : Step x z) (b : Step z y) : z = inc x i ∨ z = inc x j := by
  obtain ⟨k,rfl⟩ := a
  obtain ⟨l,hl⟩ := b
  by_cases hi : k = i
  · exact Or.inl (by rw [hi])
  by_cases hj : k = j
  · exact Or.inr (by rw [hj])
  have bad := congrFun (h.symm.trans hl) k
  simp [inc, hi, hj] at bad
  split at bad <;> omega

theorem noThree {x y a b c : I → ℕ}
    (ha : Step x a) (ha' : Step a y) (hb : Step x b) (hb' : Step b y)
    (hc : Step x c) (hc' : Step c y) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : False := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,h⟩ := ha'
  have eqb := (choices h hb hb').resolve_left (Ne.symm ab)
  have eqc := (choices h hc hc').resolve_left (Ne.symm ac)
  exact bc (eqb.trans eqc.symm)

-- The row-major snapshot is checked against compiled declarations separately.
abbrev Site := Fin 2 × Fin 4
def code (u : Site) : ℕ := 4*u.1.val + u.2.val
def refs : List (ℕ × ℕ) :=
  [(0,1),(1,2),(2,3),(4,5),(5,6),(6,7),(0,4),(1,5),(2,6),(3,7),(0,5),(2,7)]
def reduced (u v : Site) : Bool :=
  refs.contains (code u,code v) &&
  !(List.range 8).any (fun k => refs.contains (code u,k) && refs.contains (k,code v))
def cover (u v : Site) : Bool :=
  (u.1 == v.1 && u.2.val + 1 == v.2.val) || (u.2 == v.2 && u.1.val + 1 == v.1.val)
theorem exactGrid : ∀ u v : Site, reduced u v = cover u v := by decide +kernel
theorem shortcut_paths : ∀ e ∈ refs, e = (0,5) ∨ e = (2,7) →
    ∃ k ∈ List.range 8, (e.1,k) ∈ refs ∧ (k,e.2) ∈ refs := by decide +kernel
#print axioms square
#print axioms noThree
#print axioms exactGrid
#print axioms shortcut_paths
end Grid43
