import ContinuousOrbitSection

/-! Local sections of the orbit map glue across the finitely many semilocal factors. -/

open Set Topology

namespace LiuOrbitalSection

variable {ι : Type*} {X Y : ι → Type*} [Finite ι]
  [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]

theorem finite_product_local_sections (q : ∀ i, X i → Y i)
    (hlocal : ∀ i (y : Y i), ∃ U : Set (Y i), IsOpen U ∧ y ∈ U ∧
      ∃ s : U → X i, Continuous s ∧ ∀ u : U, q i (s u) = u)
    (y : ∀ i, Y i) :
    ∃ U : Set (∀ i, Y i), IsOpen U ∧ y ∈ U ∧
      ∃ s : U → (∀ i, X i), Continuous s ∧ ∀ u : U, (fun i => q i (s u i)) = (u : ∀ i, Y i) := by
  choose Ui ho hy si hsc hr using fun i => hlocal i (y i)
  let U : Set (∀ i, Y i) := Set.pi univ Ui
  have hU : IsOpen U := isOpen_set_pi Set.finite_univ fun i _ => ho i
  have hyU : y ∈ U := fun i _ => hy i
  let access (i : ι) (u : U) : Ui i := ⟨u.val i, u.property i (mem_univ i)⟩
  have haccess (i : ι) : Continuous (access i) :=
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  exact ⟨U, hU, hyU, fun u i => si i (access i u),
    continuous_pi (fun i => (hsc i).comp (haccess i)), fun u => funext fun i => hr i (access i u)⟩

/-- The componentwise finite orbit map is a quotient whenever every component has its local
continuous section. This applies to a mix of split and nonsplit factors. -/
theorem finite_product_quotient_of_local_sections (q : ∀ i, X i → Y i)
    (hq : ∀ i, Continuous (q i))
    (hlocal : ∀ i (y : Y i), ∃ U : Set (Y i), IsOpen U ∧ y ∈ U ∧
      ∃ s : U → X i, Continuous s ∧ ∀ u : U, q i (s u) = u) :
    IsQuotientMap (fun x : ∀ i, X i => fun i => q i (x i)) :=
  LiuOrbitalStep.quotientMap_of_local_sections _ (continuous_pi fun i => (hq i).comp (continuous_apply i))
    (finite_product_local_sections q hlocal)

#print axioms finite_product_quotient_of_local_sections

end LiuOrbitalSection
