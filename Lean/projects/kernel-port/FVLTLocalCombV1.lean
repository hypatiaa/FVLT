import FVLTCoordinateEquivalenceV1

/-! Local comb = anchor plus one-coordinate changes, counted without overlap. -/
namespace FVLT.LocalCombV1
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] (cap : I → ℕ)
abbrev Grid := (i : I) → Fin (cap i+1)

def InComb (x y : Grid cap) : Prop :=
  y=x ∨ ∃ i, y i ≠ x i ∧ ∀ j, j≠i → y j=x j

abbrev Comb (x : Grid cap) := {y : Grid cap // InComb cap x y}
abbrev Address (x : Grid cap) := Unit ⊕ ((i : I) × {k : Fin (cap i+1) // k≠x i})

def render (x : Grid cap) : Address cap x → Comb cap x
  | .inl _ => ⟨x,Or.inl rfl⟩
  | .inr ⟨i,k⟩ => ⟨Function.update x i k.val,Or.inr ⟨i,by simpa using k.property,by
      intro j hj
      exact Function.update_of_ne hj _ _⟩⟩

omit [Fintype I] in
theorem render_injective (x : Grid cap) : Function.Injective (render cap x) := by
  intro a b h
  have hv := congrArg Subtype.val h
  cases a with
  | inl u =>
    cases b with
    | inl v => congr
    | inr v =>
      obtain ⟨i,k⟩ := v
      have hi := congrFun hv i
      simp only [render,Function.update_self] at hi
      exact False.elim (k.property hi.symm)
  | inr u =>
    obtain ⟨i,k⟩ := u
    cases b with
    | inl v =>
      have hi := congrFun hv i
      simp only [render,Function.update_self] at hi
      exact False.elim (k.property hi)
    | inr v =>
      obtain ⟨j,l⟩ := v
      have hij : i=j := by
        by_contra hn
        have hi := congrFun hv i
        simp only [render,Function.update_self,Function.update_of_ne hn] at hi
        exact k.property hi
      subst j
      have hk := congrFun hv i
      simp only [render,Function.update_self] at hk
      have hkl : k=l := Subtype.ext hk
      cases hkl
      rfl

omit [Fintype I] in
theorem render_surjective (x : Grid cap) : Function.Surjective (render cap x) := by
  rintro ⟨y,hy⟩
  rcases hy with he | ⟨i,hi,hr⟩
  · subst y
    exact ⟨.inl (),rfl⟩
  · refine ⟨.inr ⟨i,⟨y i,hi⟩⟩,?_⟩
    apply Subtype.ext
    funext j
    change Function.update x i (y i) j = y j
    by_cases hj : j=i
    · subst j
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hj]
      exact (hr j hj).symm

def combEquiv (x : Grid cap) : Address cap x ≃ Comb cap x :=
  Equiv.ofBijective (render cap x) ⟨render_injective cap x,render_surjective cap x⟩

instance (x : Grid cap) : Fintype (Comb cap x) := Fintype.ofEquiv (Address cap x) (combEquiv cap x)

theorem card_comb (x : Grid cap) : Fintype.card (Comb cap x) = 1 + ∑ i, cap i := by
  rw [← Fintype.card_congr (combEquiv cap x)]
  simp [Address]

theorem card_independent (x y : Grid cap) :
    Fintype.card (Comb cap x) = Fintype.card (Comb cap y) := by rw [card_comb,card_comb]

omit [Fintype I] in
theorem inComb_iff_strands (x y : Grid cap) :
    InComb cap x y ↔ y=x ∨ ∃ i, ∀ j, j≠i → y j=x j := by
  constructor
  · rintro (h | ⟨i,_,hr⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,hr⟩
  · rintro (h | ⟨i,hr⟩)
    · exact Or.inl h
    · by_cases hi : y i=x i
      · left
        funext j
        by_cases hj : j=i
        · subst j
          exact hi
        · exact hr j hj
      · exact Or.inr ⟨i,hi,hr⟩

end
end FVLT.LocalCombV1
