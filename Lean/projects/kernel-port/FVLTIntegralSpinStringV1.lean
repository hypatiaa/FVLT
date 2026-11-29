import Mathlib.Tactic

/-! Explicit integral weighted lift proposed by Opus. Not the coefficient-free
adjoint pair, and not yet transported to the divisor-state realization. -/
namespace FVLT.IntegralSpinStringV1

abbrev State (a : ℕ) := Fin (a+1) → ℤ

def E (a : ℕ) : State a →ₗ[ℤ] State a where
  toFun x k := if h : 0<k.val then x ⟨k.val-1,by omega⟩ else 0
  map_add' x y := by funext k; dsimp; split_ifs <;> rfl
  map_smul' c x := by funext k; dsimp; split_ifs <;> simp

def F (a : ℕ) : State a →ₗ[ℤ] State a where
  toFun x k := if h : k.val<a then
    ((k.val:ℤ)+1)*((a:ℤ)-k.val)*x ⟨k.val+1,by omega⟩ else 0
  map_add' x y := by funext k; dsimp; split_ifs <;> simp [mul_add]
  map_smul' c x := by
    funext k; dsimp; split_ifs
    · ring
    · simp

def H (a : ℕ) : State a →ₗ[ℤ] State a where
  toFun x k := (2*(k.val:ℤ)-(a:ℤ))*x k
  map_add' x y := by funext k; dsimp; ring
  map_smul' c x := by
    funext k
    change (2*(k.val:ℤ)-(a:ℤ))*(c*x k)=c*((2*(k.val:ℤ)-(a:ℤ))*x k)
    ring

theorem EF_apply (a : ℕ) (x : State a) (k : Fin (a+1)) :
    E a (F a x) k = (k.val:ℤ)*((a:ℤ)-k.val+1)*x k := by
  by_cases hk : 0<k.val
  · have ht : k.val-1<a := by omega
    have he : (⟨k.val-1+1,by omega⟩ : Fin (a+1))=k := by ext; simp [Nat.sub_add_cancel hk]
    simp only [E,F,LinearMap.coe_mk,AddHom.coe_mk,hk,ht,↓reduceDIte]
    rw [he]
    have hc : ((k.val-1:ℕ):ℤ)=(k.val:ℤ)-1 := by omega
    rw [hc]; ring
  · have hz : k.val=0 := by omega
    simp only [E,LinearMap.coe_mk,AddHom.coe_mk,hz,Nat.cast_zero,zero_mul,Nat.lt_irrefl,↓reduceDIte]

theorem FE_apply (a : ℕ) (x : State a) (k : Fin (a+1)) :
    F a (E a x) k = ((k.val:ℤ)+1)*((a:ℤ)-k.val)*x k := by
  by_cases hk : k.val<a
  · have he : (⟨k.val+1-1,by omega⟩ : Fin (a+1))=k := by apply Fin.ext; change k.val+1-1=k.val; omega
    simp only [F,E,LinearMap.coe_mk,AddHom.coe_mk,hk,↓reduceDIte]
    simp only [Nat.zero_lt_succ,↓reduceDIte]
    rw [he]
  · have hz : k.val=a := by omega
    simp only [F,LinearMap.coe_mk,AddHom.coe_mk,hz,sub_self,mul_zero,zero_mul,Nat.lt_irrefl,↓reduceDIte]

theorem EF_commutator (a : ℕ) : E a * F a - F a * E a = H a := by
  apply LinearMap.ext; intro x; funext k
  change E a (F a x) k-F a (E a x) k=(2*(k.val:ℤ)-(a:ℤ))*x k
  rw [EF_apply,FE_apply]
  ring

theorem HE_commutator (a : ℕ) : H a * E a - E a * H a = (2:ℤ) • E a := by
  apply LinearMap.ext; intro x; funext k
  change H a (E a x) k-E a (H a x) k=2*E a x k
  by_cases hk : 0<k.val
  · have hc : ((k.val-1:ℕ):ℤ)=(k.val:ℤ)-1 := by omega
    simp only [H,E,LinearMap.coe_mk,AddHom.coe_mk,hk,↓reduceDIte]
    rw [hc]; ring
  · simp only [H,E,LinearMap.coe_mk,AddHom.coe_mk,hk,↓reduceDIte,mul_zero,sub_self]

theorem HF_commutator (a : ℕ) : H a * F a - F a * H a = (-2:ℤ) • F a := by
  apply LinearMap.ext; intro x; funext k
  change H a (F a x) k-F a (H a x) k=(-2)*F a x k
  by_cases hk : k.val<a
  · simp only [H,F,LinearMap.coe_mk,AddHom.coe_mk,hk,↓reduceDIte]
    push_cast; ring
  · simp only [H,F,LinearMap.coe_mk,AddHom.coe_mk,hk,↓reduceDIte,mul_zero,sub_self]

end FVLT.IntegralSpinStringV1
