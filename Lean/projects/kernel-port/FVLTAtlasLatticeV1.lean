import FVLTAtomLatticeV1

/-! Kernel I.2/I.5/I.6: the positive atlas's own index lattice and factorial
lenses. This atlas lattice is distinct from an individual finite atom. -/
namespace FVLT.AtlasLatticeV1

structure Index where
  val : ℕ
  positive : 0 < val
  deriving DecidableEq

@[ext] theorem Index.ext {a b : Index} (h : a.val = b.val) : a=b := by
  cases a
  cases b
  cases h
  rfl

instance : PartialOrder Index where
  le a b := a.val ∣ b.val
  le_refl _ := dvd_rfl
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ h1 h2 := Index.ext (Nat.dvd_antisymm h1 h2)

def divisorSet (a : Index) : Set ℕ := {d | d ∣ a.val}

theorem inclusion_iff (a b : Index) : divisorSet a ⊆ divisorSet b ↔ a ≤ b := by
  constructor
  · intro h
    exact h dvd_rfl
  · intro h d hd
    exact dvd_trans hd h

def meet (a b : Index) : Index :=
  ⟨Nat.gcd a.val b.val,Nat.gcd_pos_of_pos_left b.val a.positive⟩

def join (a b : Index) : Index := ⟨Nat.lcm a.val b.val,Nat.lcm_pos a.positive b.positive⟩

instance : Lattice Index where
  sup := join
  le_sup_left a b := Nat.dvd_lcm_left a.val b.val
  le_sup_right a b := Nat.dvd_lcm_right a.val b.val
  sup_le _ _ _ ha hb := Nat.lcm_dvd ha hb
  inf := meet
  inf_le_left a b := Nat.gcd_dvd_left a.val b.val
  inf_le_right a b := Nat.gcd_dvd_right a.val b.val
  le_inf _ _ _ ha hb := Nat.dvd_gcd ha hb

instance : OrderBot Index where
  bot := ⟨1,by decide⟩
  bot_le a := Nat.one_dvd a.val

theorem meet_is_intersection (a b : Index) :
    divisorSet (a ⊓ b) = divisorSet a ∩ divisorSet b := by
  ext d
  exact Nat.dvd_gcd_iff

theorem join_is_smallest_atom (a b c : Index) :
    divisorSet (a ⊔ b) ⊆ divisorSet c ↔
      divisorSet a ⊆ divisorSet c ∧ divisorSet b ⊆ divisorSet c := by
  simp only [inclusion_iff, sup_le_iff]

theorem no_top : ¬ ∃ t : Index, ∀ a : Index, a ≤ t := by
  rintro ⟨t,ht⟩
  let a : Index := ⟨t.val+1,by omega⟩
  have hdiv : a.val ∣ t.val := ht a
  have hle := Nat.le_of_dvd t.positive hdiv
  dsimp [a] at hle
  omega

def factorialLens (k : ℕ) : Index := ⟨Nat.factorial k,Nat.factorial_pos k⟩

theorem factorial_lenses_nested {k l : ℕ} (h : k ≤ l) :
    factorialLens k ≤ factorialLens l := Nat.factorial_dvd_factorial h

theorem every_atom_has_factorial_lens (a : Index) : a ≤ factorialLens a.val :=
  Nat.dvd_factorial a.positive le_rfl

theorem shellExists (a : Index) : ∃ k : ℕ, 0<k ∧ a.val ∣ Nat.factorial k :=
  ⟨a.val,a.positive,every_atom_has_factorial_lens a⟩

/-- First positive factorial rung containing the index (Kempner reading). -/
noncomputable def shell (a : Index) : ℕ := Nat.find (shellExists a)

theorem shell_positive (a : Index) : 0 < shell a := (Nat.find_spec (shellExists a)).1

theorem shell_contains (a : Index) : a ≤ factorialLens (shell a) :=
  (Nat.find_spec (shellExists a)).2

theorem shell_minimal (a : Index) (k : ℕ) (hk : 0<k) (h : a ≤ factorialLens k) :
    shell a ≤ k := Nat.find_min' (shellExists a) ⟨hk,h⟩

theorem shell_at_most_index (a : Index) : shell a ≤ a.val :=
  shell_minimal a a.val a.positive (every_atom_has_factorial_lens a)

theorem shell_one : shell (⊥ : Index) = 1 := by
  have hp := shell_positive (⊥ : Index)
  have hb := shell_at_most_index (⊥ : Index)
  change shell (⊥ : Index) ≤ 1 at hb
  omega

end FVLT.AtlasLatticeV1
