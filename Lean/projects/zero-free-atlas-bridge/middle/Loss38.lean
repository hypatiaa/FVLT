import Obstruction
open Finset ArithmeticFunction DirichletCharacter Ratioque.CrystalBridge
namespace PrimitiveAtlas
def mults (p k : ℕ) := (Icc 1 (12*k/p)).image (fun i => p*i)
def mates (a b k : ℕ) :=
  live (12*k) \ (Ioc (6*k) (6*k+k/5) ∪ mults a k ∪ mults b k)

lemma multBound {p : ℕ} (hp : 150 ≤ p) (k : ℕ) :
    25*(mults p k).card ≤ 2*k := by
  have h : (mults p k).card ≤ (Icc 1 (12*k/p)).card := card_image_le
  rw [Nat.card_Icc] at h
  have he := (Nat.mul_le_mul_right (12*k/p) hp).trans (Nat.mul_div_le (12*k) p)
  omega

theorem stock {a b : ℕ} (ha : 150 ≤ a) (hb : 150 ≤ b) (k : ℕ) :
    k ≤ 8*(mates a b k).card := by
  have h : k ≤ 2*(live (12*k)).card := by
    have e := density k
    have z : (k : ℝ) ≤ 2*(live (12*k)).card := by linarith
    exact_mod_cast z
  let t := Ioc (6*k) (6*k+k/5)
  have ht : t.card = k/5 := by simp [t]
  have e : (live (12*k)).card ≤ (mates a b k).card + ((t ∪ mults a k) ∪ mults b k).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro m hm
    simp only [mates,mem_union,mem_sdiff,t,hm]
    tauto
  have := card_union_le t (mults a k)
  have := card_union_le (t ∪ mults a k) (mults b k)
  have := multBound ha k
  have := multBound hb k
  omega

lemma avoid {p k m : ℕ} (hp : p.Prime) (hm : 0 < m) (hu : m ≤ 12*k)
    (he : m ∉ mults p k) : p.Coprime m := by
  apply hp.coprime_iff_not_dvd.mpr
  rintro ⟨i,rfl⟩
  refine he (mem_image.mpr ⟨i,mem_Icc.mpr ⟨?_,?_⟩,rfl⟩)
  · by_contra! h
    simp [show i=0 by omega] at hm
  · rw [Nat.le_div_iff_mul_le hp.pos,mul_comm]
    exact hu

lemma partner {a b k m p X : ℕ} (hp : p.Prime) (ha : 150 ≤ a)
    (hl : a ≤ p) (hu : p ≤ b) (hr : 100*b ≤ 102*a)
    (hk : 200 ≤ k) (hx : 12*k*b ≤ X) (hy : X < 12*(k+1)*b)
    (hm : m ∈ mates a b k) (he : m ∉ mults p k) :
    p.Coprime m ∧ p*m ∈ live X := by
  simp only [mates,live,band,mem_sdiff,mem_filter,mem_Ioc,mem_union] at hm
  obtain ⟨⟨⟨⟨l,u⟩,c⟩,s⟩,h⟩ := hm
  have cp := avoid hp (by omega : 0 < m) u he
  have hp6 := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ 6 from
    fun hd => by have := Nat.le_of_dvd (by decide : 0 < 6) hd;omega)
  refine ⟨cp,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,
    hp6.mul_left c⟩,(Nat.squarefree_mul cp).mpr ⟨hp.squarefree,s⟩⟩⟩
  · have hm' : 31*k < 5*m := by omega
    have z : 102*12*(k+1) < 200*m := by omega
    have v : X < 2*(p*m) := by
      nlinarith [Nat.mul_le_mul_left (12*(k+1)) hr, Nat.mul_lt_mul_of_pos_right z (by omega : 0 < a),Nat.mul_le_mul_right m hl]
    omega
  · rw [mul_comm]
    exact (Nat.mul_le_mul u hu).trans hx

lemma coeff {q p m : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime) (h : p.Coprime m) :
    twistedCoeff χ (p*m) = -χ p * twistedCoeff χ m := by
  simp only [twistedCoeff,Nat.cast_mul,map_mul,isMultiplicative_moebius.map_mul_of_coprime h,
    moebius_apply_prime hp,Int.cast_mul,Int.cast_neg,Int.cast_one]
  ring

theorem loss {q a b k X : ℕ} (χ : DirichletCharacter ℂ q)
    (pa : a.Prime) (pb : b.Prime) (ha : 150 ≤ a) (hab : a < b)
    (hr : 100*b ≤ 102*a) (opp : χ a = -χ b)
    (hk : 200 ≤ k) (hx : 12*k*b ≤ X) (hy : X < 12*(k+1)*b) :
    ‖twistedV χ (X : ℝ)‖ + (k : ℝ)/4 ≤ (live X).card := by
  let s := mates a b k
  let A := s.image (fun m => a*m)
  let B := s.image (fun m => b*m)
  have ca := fun m (h : m ∈ s) => partner pa ha le_rfl hab.le hr hk hx hy h
    (show m ∉ mults a k from fun e => (mem_sdiff.mp h).2 (mem_union_left _ (mem_union_right _ e)))
  have cb := fun m (h : m ∈ s) => partner pb ha hab.le le_rfl hr hk hx hy h
    (show m ∉ mults b k from fun e => (mem_sdiff.mp h).2 (mem_union_right _ e))
  have dis : Disjoint A B := by
    rw [disjoint_left]
    intro n hn hn'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    obtain ⟨j,hj,e⟩ := mem_image.mp hn'
    have d : a ∣ b*j := e.symm ▸ dvd_mul_right a i
    exact pa.coprime_iff_not_dvd.mp ((Nat.coprime_primes pa pb).mpr hab.ne |>.mul_right (ca j hj).1) d
  have sub : A ∪ B ⊆ live X := by
    apply union_subset
    · exact image_subset_iff.mpr fun m h => (ca m h).2
    · exact image_subset_iff.mpr fun m h => (cb m h).2
  have ia : Function.Injective (fun m => a*m) := fun _ _ h => Nat.eq_of_mul_eq_mul_left pa.pos h
  have ib : Function.Injective (fun m => b*m) := fun _ _ h => Nat.eq_of_mul_eq_mul_left pb.pos h
  have zero : ∑ n ∈ A ∪ B, twistedCoeff χ n = 0 := by
    rw [sum_union dis]
    unfold A B
    rw [sum_image ia.injOn,sum_image ib.injOn,← sum_add_distrib]
    apply sum_eq_zero
    intro m hm
    rw [coeff χ pa (ca m hm).1,coeff χ pb (cb m hm).1,opp]
    ring
  have eq : twistedV χ (X : ℝ) = ∑ n ∈ live X, twistedCoeff χ n := by
    unfold twistedV
    have hf := Nat.floor_div_natCast (a := (X : ℝ)) (n := 2)
    norm_num at hf
    rw [Nat.floor_natCast,hf]
    symm
    apply sum_subset (show live X ⊆ band X from filter_subset _ _)
    intro n hn he
    have ns : ¬ Squarefree n := fun h => he (mem_filter.mpr ⟨hn,h⟩)
    simp [twistedCoeff,moebius_eq_zero_of_not_squarefree ns]
  rw [eq,← sum_sdiff sub,zero,add_zero]
  have bound : ‖∑ n ∈ live X \ (A ∪ B), twistedCoeff χ n‖ ≤
      ((live X \ (A ∪ B)).card : ℝ) := by
    apply le_trans (norm_sum_le _ _)
    apply le_trans (b := ∑ _n ∈ live X \ (A ∪ B), (1 : ℝ))
    · apply sum_le_sum
      intro n hn
      have hs := (mem_filter.mp (mem_sdiff.mp hn).1).2
      simpa [twistedCoeff,moebius_apply_of_squarefree hs,norm_mul] using χ.norm_le_one n
    · simp
  rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),card_union_of_disjoint dis] at bound
  unfold A B at bound
  rw [card_image_of_injective _ ia,card_image_of_injective _ ib] at bound
  push_cast at bound
  have st : (k : ℝ) ≤ 8*(s.card : ℝ) := by exact_mod_cast stock ha (ha.trans hab.le) k
  linarith
#print axioms loss
end PrimitiveAtlas
