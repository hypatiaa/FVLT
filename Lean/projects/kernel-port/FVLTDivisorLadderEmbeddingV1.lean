import FVLTDivisorLadderAddressV1

/-! Actual highest-ladder synthesis, coordinate readback and lowering intertwiner. -/
namespace FVLT.DivisorLadderEmbeddingV1
open DivisorAtlasV1 FiniteMatrixAdjointV1 HasseOperatorAlgebraV1
open DivisorSpinNormalizationV1 DivisorHighestLadderV1 DivisorLadderAddressV1
noncomputable section
variable {N : ℕ} [NeZero N]

abbrev CoeffState (a : ℕ) := Fin (a+1) → ℂ

theorem linear_eq_on_basis {D T : Type*} [Fintype D] [DecidableEq D]
    (L M : State D →ₗ[ℂ] State T) (h : ∀ d, L (basis d)=M (basis d)) : L=M := by
  apply LinearMap.ext
  intro x
  rw [state_expansion x,map_sum,map_sum]
  simp only [map_smul]
  apply Finset.sum_congr rfl
  intro d _
  rw [h]

def synthesize {p : ℕ} (_hp : p.Prime) : CoeffState (N.factorization p) →ₗ[ℂ] State (Divisor N) where
  toFun x := ∑ n, x n • descend p n.val
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by
    change (∑ n, (c*x n) • descend p n.val)=c • ∑ n, x n • descend p n.val
    simp [Finset.smul_sum,smul_smul]

theorem synthesis_basis {p : ℕ} (hp : p.Prime) (n : Fin (N.factorization p+1)) :
    synthesize (N:=N) hp (basis n)=descend p n.val := by
  simp [synthesize,basis,Pi.single_apply]

theorem synthesis_at_address {p : ℕ} (hp : p.Prime) (x : CoeffState (N.factorization p))
    (n : Fin (N.factorization p+1)) :
    synthesize hp x (address hp n.val (Nat.le_of_lt_succ n.isLt))=
      x n*(SpinSqrtNormalizationV1.entry (N.factorization p) n.val:ℂ) := by
  have ht (i : Fin (N.factorization p+1)) :
      descend p i.val (address (N:=N) hp n.val (Nat.le_of_lt_succ n.isLt))=
        if i=n then (SpinSqrtNormalizationV1.entry (N.factorization p) i.val:ℂ) else 0 := by
    rw [descend_address hp i.val (Nat.le_of_lt_succ i.isLt)]
    by_cases hi : i=n
    · subst i; simp [basis]
    · have ha : address (N:=N) hp n.val (Nat.le_of_lt_succ n.isLt)≠
          address hp i.val (Nat.le_of_lt_succ i.isLt) := by
        intro he
        apply hi
        apply Fin.ext
        exact (address_injective hp _ _ he).symm
      simp [basis,ha,hi]
  simp only [synthesize,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [ht]
  simp [mul_ite]

def readback {p : ℕ} (hp : p.Prime) : State (Divisor N) →ₗ[ℂ] CoeffState (N.factorization p) where
  toFun y n := y (address hp n.val (Nat.le_of_lt_succ n.isLt))/
    (SpinSqrtNormalizationV1.entry (N.factorization p) n.val:ℂ)
  map_add' x y := by
    funext n
    let d : Divisor N := address hp n.val (Nat.le_of_lt_succ n.isLt)
    let c : ℂ := SpinSqrtNormalizationV1.entry (N.factorization p) n.val
    change (x d+y d)/c=x d/c+y d/c
    exact add_div _ _ _
  map_smul' c x := by
    funext n
    change (c*x _)/_=c*(x _/_)
    simp only [div_eq_mul_inv]
    ring

theorem readback_synthesis {p : ℕ} (hp : p.Prime) (x : CoeffState (N.factorization p)) :
    readback hp (synthesize (N:=N) hp x)=x := by
  funext n
  change synthesize hp x (address hp n.val (Nat.le_of_lt_succ n.isLt))/_=x n
  rw [synthesis_at_address]
  have hn : (SpinSqrtNormalizationV1.entry (N.factorization p) n.val:ℂ)≠0 := by
    exact_mod_cast SpinSqrtNormalizationV1.entry_ne_zero (Nat.le_of_lt_succ n.isLt)
  exact mul_div_cancel_right₀ _ hn

theorem synthesis_injective {p : ℕ} (hp : p.Prime) : Function.Injective (synthesize (N:=N) hp) :=
  Function.LeftInverse.injective (readback_synthesis hp)

def stringEquiv {p : ℕ} (hp : p.Prime) :
    CoeffState (N.factorization p) ≃ₗ[ℂ] LinearMap.range (synthesize (N:=N) hp) :=
  LinearEquiv.ofInjective _ (synthesis_injective hp)

theorem string_dimension {p : ℕ} (hp : p.Prime) :
    Module.finrank ℂ (LinearMap.range (synthesize (N:=N) hp))=N.factorization p+1 := by
  rw [← (stringEquiv hp).finrank_eq]
  simp [CoeffState]

theorem ladder_independent {p : ℕ} (hp : p.Prime) :
    LinearIndependent ℂ (fun n : Fin (N.factorization p+1) => descend (N:=N) p n.val) := by
  have h := (Pi.basisFun ℂ (Fin (N.factorization p+1))).linearIndependent.map'
    (synthesize (N:=N) hp) (LinearMap.ker_eq_bot.mpr (synthesis_injective hp))
  convert h using 1
  funext n
  change descend p n.val=synthesize hp ((Pi.basisFun ℂ (Fin (N.factorization p+1))) n)
  rw [Pi.basisFun_apply]
  exact (synthesis_basis hp n).symm

def depthLowerMatrix (a : ℕ) : Matrix (Fin (a+1)) (Fin (a+1)) ℂ :=
  fun i j => if i.val=j.val+1 then 1 else 0
def depthLower (a : ℕ) := action (depthLowerMatrix a)

theorem depth_lower_basis (a : ℕ) (n : Fin (a+1)) (h : n.val<a) :
    depthLower a (basis n)=basis (⟨n.val+1,by omega⟩ : Fin (a+1)) := by
  funext i
  rw [depthLower,action_basis]
  have he : i.val=n.val+1 ↔ i=(⟨n.val+1,by omega⟩ : Fin (a+1)) :=
    ⟨fun he => Fin.ext he,fun he => congrArg Fin.val he⟩
  simp [depthLowerMatrix,he,basis,Pi.single_apply]

theorem depth_lower_blocked (a : ℕ) (n : Fin (a+1)) (h : ¬n.val<a) :
    depthLower a (basis n)=0 := by
  funext i
  rw [depthLower,action_basis]
  have he : i.val≠n.val+1 := by omega
  simp [depthLowerMatrix,he]

theorem lower_intertwines {p : ℕ} (hp : p.Prime) (hdiv : p ∣ N) :
    synthesize (N:=N) hp ∘ₗ depthLower (N.factorization p)=lowering p ∘ₗ synthesize hp := by
  apply linear_eq_on_basis
  intro n
  change synthesize hp (depthLower (N.factorization p) (basis n))=lowering p (synthesize hp (basis n))
  rw [synthesis_basis]
  by_cases h : n.val<N.factorization p
  · rw [depth_lower_basis _ _ h,synthesis_basis,descend_succ]
  · rw [depth_lower_blocked _ _ h,map_zero,← descend_succ]
    have he : n.val=N.factorization p := by omega
    rw [he,descend_cap_succ_zero hp hdiv]

end
end FVLT.DivisorLadderEmbeddingV1
