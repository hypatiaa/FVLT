import FVLTDivisorLadderEmbeddingV1

/-! Remaining string operator intertwiners and full weighted Hermitian identity. -/
namespace FVLT.DivisorStringIntertwinersV1
open DivisorAtlasV1 FiniteMatrixAdjointV1 HasseWeightOperatorV1
open DivisorSpinNormalizationV1 DivisorSl2TripleV1 DivisorHighestLadderV1
open DivisorLadderAddressV1 DivisorLadderEmbeddingV1 SpinProductWeightsV1
noncomputable section

def depthRaiseMatrix (a : ℕ) : Matrix (Fin (a+1)) (Fin (a+1)) ℂ :=
  fun i j => if j.val=i.val+1 then (j.val:ℂ)*((a:ℂ)-j.val+1) else 0
def depthRaise (a : ℕ) := action (depthRaiseMatrix a)
def depthWeight (a : ℕ) := diagonal (fun n : Fin (a+1) => (a:ℂ)-2*(n.val:ℂ))

theorem depth_raise_basis (a : ℕ) (n : Fin (a+1)) (h : 0<n.val) :
    depthRaise a (basis n)=((n.val:ℂ)*((a:ℂ)-n.val+1)) •
      basis (⟨n.val-1,by omega⟩ : Fin (a+1)) := by
  funext i
  rw [depthRaise,action_basis]
  have he : n.val=i.val+1 ↔ i=(⟨n.val-1,by omega⟩ : Fin (a+1)) := by
    constructor
    · intro he; apply Fin.ext; change i.val=n.val-1; omega
    · intro he; have hh := congrArg Fin.val he; dsimp at hh; omega
  simp [depthRaiseMatrix,he,basis,Pi.single_apply]

theorem depth_raise_blocked (a : ℕ) (n : Fin (a+1)) (h : n.val=0) :
    depthRaise a (basis n)=0 := by
  funext i
  rw [depthRaise,action_basis]
  have he : n.val≠i.val+1 := by omega
  simp [depthRaiseMatrix,he]

theorem depth_weight_basis (a : ℕ) (n : Fin (a+1)) :
    depthWeight a (basis n)=((a:ℂ)-2*(n.val:ℂ)) • basis n := diagonal_basis _ _

variable {N : ℕ} [NeZero N]

theorem raise_intertwines {p : ℕ} (hp : p.Prime) (hdiv : p ∣ N) :
    synthesize (N:=N) hp ∘ₗ depthRaise (N.factorization p)=raising p ∘ₗ synthesize hp := by
  apply linear_eq_on_basis
  intro n
  change synthesize hp (depthRaise (N.factorization p) (basis n))=raising p (synthesize hp (basis n))
  rw [synthesis_basis]
  by_cases hn : 0<n.val
  · rw [depth_raise_basis _ _ hn,map_smul,synthesis_basis]
    have hr := raise_descend_succ hp hdiv (n.val-1)
    have he : n.val-1+1=n.val := by omega
    rw [he] at hr
    rw [hr]
    have hc : ((n.val-1:ℕ):ℂ)=(n.val:ℂ)-1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hc]
    congr 1
    ring
  · have hz : n.val=0 := by omega
    rw [depth_raise_blocked _ _ hz,map_zero,hz,descend_zero,highest_raising_zero hp]

theorem weight_intertwines {p : ℕ} (hp : p.Prime) (hdiv : p ∣ N) :
    synthesize (N:=N) hp ∘ₗ depthWeight (N.factorization p)=weightOp p ∘ₗ synthesize hp := by
  apply linear_eq_on_basis
  intro n
  change synthesize hp (depthWeight (N.factorization p) (basis n))=weightOp p (synthesize hp (basis n))
  rw [depth_weight_basis,map_smul,synthesis_basis,weight_descend hp hdiv]

theorem ladder_gram {p : ℕ} (hp : p.Prime) (i j : Fin (N.factorization p+1)) :
    FiniteMatrixAdjointV1.inner (descend (N:=N) p i.val) (descend p j.val)=
      if i=j then (productWeight (N.factorization p) i.val:ℂ) else 0 := by
  by_cases hij : i=j
  · subst j
    simpa using descend_inner hp i.val (Nat.le_of_lt_succ i.isLt)
  · have ha : address (N:=N) hp i.val (Nat.le_of_lt_succ i.isLt)≠
        address hp j.val (Nat.le_of_lt_succ j.isLt) := by
      intro he
      exact hij (Fin.ext (address_injective hp _ _ he))
    rw [descend_address hp i.val (Nat.le_of_lt_succ i.isLt),
      descend_address hp j.val (Nat.le_of_lt_succ j.isLt)]
    simp [FiniteMatrixAdjointV1.inner,basis,Pi.single_apply,Ne.symm ha,hij]

theorem finite_inner_synthesis {I D : Type*} [Fintype I] [Fintype D]
    (x y : I → ℂ) (v : I → State D) :
    FiniteMatrixAdjointV1.inner (∑ i, x i • v i) (∑ j, y j • v j)=
      ∑ i, ∑ j, star (x i)*y j*FiniteMatrixAdjointV1.inner (v i) (v j) := by
  simp only [FiniteMatrixAdjointV1.inner,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro d _
  ring

def coefficientHermitian (a : ℕ) (x y : CoeffState a) : ℂ :=
  ∑ n, (productWeight a n.val:ℂ)*star (x n)*y n

theorem synthesis_form {p : ℕ} (hp : p.Prime) (x y : CoeffState (N.factorization p)) :
    FiniteMatrixAdjointV1.inner (synthesize (N:=N) hp x) (synthesize hp y)=
      coefficientHermitian (N.factorization p) x y := by
  change FiniteMatrixAdjointV1.inner (∑ n, x n • descend p n.val) (∑ n, y n • descend p n.val)=_
  rw [finite_inner_synthesis]
  simp_rw [ladder_gram hp]
  simp only [mul_ite,mul_zero]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  apply Finset.sum_congr rfl
  intro n _
  ring

end
end FVLT.DivisorStringIntertwinersV1
