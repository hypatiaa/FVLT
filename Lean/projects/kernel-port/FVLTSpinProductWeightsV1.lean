import FVLTIntegralSpinStringV1

/-! Positive cumulative weights and an integer bilinear adjoint identity for
the explicitly declared integral spin string. No square roots are used. -/
namespace FVLT.SpinProductWeightsV1
open IntegralSpinStringV1

def edge (a k : ℕ) : ℕ := (k+1)*(a-k)
def productWeight (a k : ℕ) : ℕ := ∏ j ∈ Finset.range k, edge a j

theorem edge_pos {a k : ℕ} (h : k<a) : 0<edge a k :=
  Nat.mul_pos (Nat.succ_pos k) (Nat.sub_pos_of_lt h)

theorem product_zero (a : ℕ) : productWeight a 0=1 := by simp [productWeight]

theorem product_succ (a k : ℕ) :
    productWeight a (k+1)=edge a k*productWeight a k := by
  simp [productWeight,Finset.prod_range_succ,Nat.mul_comm]

theorem product_pos {a k : ℕ} (h : k≤a) : 0<productWeight a k := by
  apply Finset.prod_pos
  intro j hj
  exact edge_pos (lt_of_lt_of_le (Finset.mem_range.mp hj) h)

theorem product_ne_zero {a k : ℕ} (h : k≤a) : productWeight a k≠0 :=
  Nat.ne_of_gt (product_pos h)

theorem product_succ_int {a k : ℕ} (h : k<a) :
    (productWeight a (k+1):ℤ)=((k:ℤ)+1)*((a:ℤ)-k)*(productWeight a k:ℤ) := by
  rw [product_succ]
  unfold edge
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (Nat.le_of_lt h)]

def weightedForm (a : ℕ) (x y : State a) : ℤ :=
  ∑ k : Fin (a+1), (productWeight a k.val:ℤ)*x k*y k

theorem form_symmetric (a : ℕ) (x y : State a) :
    weightedForm a x y=weightedForm a y x := by
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem weighted_adjoint (a : ℕ) (x y : State a) :
    weightedForm a (E a x) y=weightedForm a x (F a y) := by
  unfold weightedForm
  conv_lhs => rw [Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  have he : E a x (0 : Fin (a+1))=0 := by simp [E]
  have hf : F a y (Fin.last a)=0 := by simp [F]
  simp only [he,hf,mul_zero,zero_mul,zero_add,add_zero]
  apply Finset.sum_congr rfl
  intro k _
  have hk : k.val<a := k.isLt
  have hx : (⟨k.val+1-1,by omega⟩ : Fin (a+1))=k.castSucc := by
    apply Fin.ext
    change k.val+1-1=k.val
    omega
  have hy : (⟨k.val+1,by omega⟩ : Fin (a+1))=k.succ := rfl
  simp only [E,F,LinearMap.coe_mk,AddHom.coe_mk,Fin.val_succ,Fin.val_castSucc,
    Nat.zero_lt_succ,hk,↓reduceDIte]
  rw [hx,hy,product_succ_int hk]
  ring

end FVLT.SpinProductWeightsV1
