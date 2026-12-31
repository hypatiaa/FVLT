import CutTwin
open Finset CutTwin
namespace CutCore

def C (n a b : ℕ) : ℤ := 2*K n a b - 3
def D (n : ℕ) (V : Finset ℕ) (a : ℕ) := ∑ b ∈ V, C n a b
def Twin (n : ℕ) (V : Finset ℕ) (x y : ℕ) :=
  ∀ b ∈ V, K n x b + K n y b = 3

variable {n x y a l u : ℕ} {V U : Finset ℕ}

theorem opposite (ht : Twin n V x y) : D n V x + D n V y = 0 := by
  unfold D
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro b hb
  unfold C
  have := ht b hb
  omega

theorem keep (ht : Twin n V x y) (hx : x ∈ V) (hy : y ∈ V)
    (hne : x ≠ y) (ha : a ∈ V) :
    D n ((V.erase x).erase y) a = D n V a := by
  have e := ht a ha
  rw [symmetry n x a, symmetry n y a] at e
  have p := sum_erase_add _ (C n a) hx
  have q := sum_erase_add _ (C n a) (mem_erase.mpr ⟨Ne.symm hne,hy⟩)
  unfold D
  unfold C at *
  omega

inductive Reach (n : ℕ) (V : Finset ℕ) : Finset ℕ → Prop
  | start : Reach n V V
  | drop {T : Finset ℕ} {i j : ℕ} (prev : Reach n V T) (hi : i ∈ T) (hj : j ∈ T)
      (ne : i ≠ j) (ht : Twin n T i j) : Reach n V ((T.erase i).erase j)

theorem smaller (r : Reach n V U) : U ⊆ V := by
  induction r with
  | start => exact Subset.rfl
  | drop _ _ _ _ _ ih => exact (erase_subset _ _).trans ((erase_subset _ _).trans ih)

theorem degree (r : Reach n V U) (ha : a ∈ U) : D n U a = D n V a := by
  induction r with
  | start => rfl
  | drop _ hi hj ne ht ih =>
    have t := mem_of_mem_erase (mem_of_mem_erase ha)
    exact (keep ht hi hj ne t).trans (ih t)

def Anchor (n : ℕ) (V : Finset ℕ) (b : ℕ) :=
  b ∈ V ∧ ∀ z ∈ V, D n V b + D n V z < 0

theorem fixed (r : Reach n V U) (h : Anchor n V a) : a ∈ U := by
  induction r with
  | start => exact h.1
  | @drop T i j p hi hj ne ht ih =>
    have e := opposite ht
    rw [degree p hi, degree p hj] at e
    have f := h.2 i (smaller p hi)
    have g := h.2 j (smaller p hj)
    simp only [mem_erase]
    refine ⟨?_,?_,ih⟩ <;> intro eq <;> subst a <;> omega

def Rim (n l u a : ℕ) := K n a l + K n a u = 3
structure Shape (n : ℕ) (V : Finset ℕ) (l u : ℕ) : Prop where
  cap : ∀ b ∈ V, K n b l + K n b u ≤ 3
  pattern : ∀ b ∈ V, Rim n l u b → ∀ z ∈ V, Rim n l u z →
      K n z b = if K n b l = 2 then K n z u else K n z l

theorem rims (s : Shape n V l u) (hl : Anchor n V l) (hu : Anchor n V u)
    (r : Reach n V U) (hx : x ∈ U) (hy : y ∈ U) (ht : Twin n U x y) :
    Rim n l u x ∧ Rim n l u y := by
  have := ht l (fixed r hl)
  have e := ht u (fixed r hu)
  have f := s.cap x (smaller r hx)
  have g := s.cap y (smaller r hy)
  unfold Rim
  omega

theorem removed (s : Shape n V l u) (hl : Anchor n V l) (hu : Anchor n V u)
    (r : Reach n V U) (ha : a ∈ V) (hn : a ∉ U) : Rim n l u a := by
  induction r with
  | start => contradiction
  | @drop T i j p hi hj _ ht ih =>
    have h := rims s hl hu p hi hj ht
    simp only [mem_erase] at hn
    by_cases e : a ∈ T
    · by_cases f : a = i
      · exact f.symm ▸ h.1
      · have g : a = j := by by_contra k; exact hn ⟨k,f,e⟩
        exact g.symm ▸ h.2
    · exact ih e

theorem noUnlock (s : Shape n V l u) (hl : Anchor n V l) (hu : Anchor n V u)
    (r : Reach n V U) (hx : x ∈ U) (hy : y ∈ U) (ht : Twin n U x y) :
    Twin n V x y := by
  obtain ⟨rx,ry⟩ := rims s hl hu r hx hy ht
  intro b hb
  by_cases h : b ∈ U
  · exact ht b h
  have f := s.pattern b hb (removed s hl hu r hb h)
  rw [f x (smaller r hx) rx, f y (smaller r hy) ry]
  split
  · exact ht u (fixed r hu)
  · exact ht l (fixed r hl)

open Classical in
noncomputable def candidates (n : ℕ) (V : Finset ℕ) (u : ℕ) :=
  V.filter fun a => K n a u = 2 ∧ ∃ b ∈ V, ∀ c ∈ V, K n a c + K n b c = 3

theorem two (n a b : ℕ) : K n a b = 1 ∨ K n a b = 2 := by
  unfold K
  split <;> simp

theorem oneLow (s : Shape n V l u) (hl : Anchor n V l) (hu : Anchor n V u)
    (r : Reach n V U) (hx : x ∈ U) (hy : y ∈ U) (ht : Twin n U x y) :
    (x ∈ candidates n V u ∧ y ∉ candidates n V u) ∨
    (y ∈ candidates n V u ∧ x ∉ candidates n V u) := by
  have f := noUnlock s hl hu r hx hy ht
  have e := f u hu.1
  have a := smaller r hx
  have b := smaller r hy
  rcases two n x u with h|h
  · right
    refine ⟨mem_filter.mpr ⟨b,by omega,x,a,?_⟩,?_⟩
    · intro c hc
      rw [add_comm]
      exact f c hc
    · intro t
      have := (mem_filter.mp t).2.1
      omega
  · left
    refine ⟨mem_filter.mpr ⟨a,h,y,b,f⟩,?_⟩
    intro t
    have := (mem_filter.mp t).2.1
    omega

theorem accounting (T A : Finset ℕ) (hx : x ∈ T) (hy : y ∈ T) (ne : x ≠ y)
    (h : x ∈ A ∧ y ∉ A ∨ y ∈ A ∧ x ∉ A) :
    T.card + 2*(((T.erase x).erase y) ∩ A).card =
      ((T.erase x).erase y).card + 2*(T ∩ A).card := by
  have e := card_erase_add_one hx
  have f := card_erase_add_one (mem_erase.mpr ⟨Ne.symm ne,hy⟩)
  rcases h with h|h
  · have g : ((T.erase x).erase y) ∩ A = (T ∩ A).erase x := by
      ext z
      simp only [mem_inter,mem_erase]
      grind
    rw [g]
    have := card_erase_add_one (mem_inter.mpr ⟨hx,h.1⟩)
    omega
  · have g : ((T.erase x).erase y) ∩ A = (T ∩ A).erase y := by
      ext z
      simp only [mem_inter,mem_erase]
      grind
    rw [g]
    have := card_erase_add_one (mem_inter.mpr ⟨hy,h.1⟩)
    omega

theorem floorBound (s : Shape n V l u) (hl : Anchor n V l) (hu : Anchor n V u)
    (r : Reach n V U) :
    V.card + 2*(U ∩ candidates n V u).card =
      U.card + 2*(candidates n V u).card := by
  induction r with
  | start =>
    rw [inter_eq_right.mpr (show candidates n V u ⊆ V from filter_subset _ _)]
  | @drop T i j p hi hj ne ht ih =>
    have := accounting T _ hi hj ne (oneLow s hl hu p hi hj ht)
    omega

end CutCore
#print axioms CutCore.opposite
#print axioms CutCore.keep
#print axioms CutCore.smaller
#print axioms CutCore.degree
#print axioms CutCore.fixed
#print axioms CutCore.rims
#print axioms CutCore.removed
#print axioms CutCore.noUnlock
#print axioms CutCore.two
#print axioms CutCore.oneLow
#print axioms CutCore.accounting
#print axioms CutCore.floorBound
