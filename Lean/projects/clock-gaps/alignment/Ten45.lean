import Gain45
open Finset Rect43 Gain45
open scoped Classical
namespace Ten45
theorem third_size (L g t : ℕ) (hg : 0 < g) :
    3*g*(band L g t).card ≤ L^4 + 6*g := by
  let k := L^4 / (3*g)
  have h : (band L g t).card ≤ (Icc k (k+k+1)).card := by
    apply card_le_card_of_injOn (fun u => u/3)
    · intro u hu
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
      have b := mem_Ico.mp (mem_filter.mp ha).1
      simp only [mem_coe,mem_Icc,Nat.div_div_eq_div_mul,mul_comm g 3]
      have h1 : k ≤ a / (3*g) := Nat.div_le_div_right b.1
      have h2 := Nat.mod_add_div (L^4) (3*g)
      have h3 := Nat.mod_lt (L^4) (show 0 < 3*g by omega)
      refine ⟨h1, Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)⟩
      unfold k
      rw [Nat.succ_eq_add_one, mul_comm (L^4 / (3*g) + _ + 1 + 1)]
      simp only [Nat.mul_add,Nat.mul_one]
      omega
    · have odd : ∀ u ∈ band L g t, ¬2 ∣ u := by
        intro u hu
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
        have c := (mem_filter.mp ha).2.2.2.2.2.2.1
        intro h
        have z := Nat.dvd_gcd h (show 2 ∣ 6*g from dvd_mul_of_dvd_left (by decide) _)
        rw [c] at z
        omega
      intro u hu v hv eq
      have := odd u hu
      have := odd v hv
      have := (Shift44.units hu).1
      have := (Shift44.units hv).1
      change u/3 = v/3 at eq
      omega
  rw [Nat.card_Icc, show k+k+1+1-k = k+2 by generalize k = z; omega] at h
  have h' : (band L g t).card ≤ k+2 := h
  apply (Nat.mul_le_mul_left (3*g) h').trans
  rw [Nat.mul_add,show 3*g*2 = 6*g by ring]
  exact Nat.add_le_add_right (Nat.mul_div_le _ _) _

theorem tripleCount (L g : ℕ) (hg : 0 < g) :
    6*g*((gaps L g).filter fun t => 3 ∣ t).card ≤ L := by
  have sub : ((gaps L g).filter fun t => 3 ∣ t) ⊆ (Icc 1 (L/(6*g))).image (fun k => 6*k) := by
    intro t ht
    obtain ⟨ht,h3⟩ := mem_filter.mp ht
    obtain ⟨_,hp,hh,he⟩ := mem_filter.mp ht
    refine mem_image.mpr ⟨t/6,mem_Icc.mpr ⟨by omega, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩, by omega⟩
    rw [show t/6*(6*g) = g*(6*(t/6)) by ring,show 6*(t/6)=t by omega]
    exact hh.le
  exact (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_image_le.trans (by simp)))).trans (Nat.mul_div_le _ _)

theorem ten (L g : ℕ) (hg : 0 < g) (hl : 210*g ≤ L^4) (h3 : ¬3 ∣ L)
    (same : ℕ → ℕ → ℕ → Prop) :
    (g:ℤ)^2 * (∑ t ∈ gaps L g, (((band L g t).card : ℤ) + 2 * forward L g t (Icc 1 10) (same t))) ≤ 2*(L:ℤ)^5 := by
  have h : ∀ t ∈ gaps L g, forward L g t (Icc 1 10) (same t) ≤ ((band L g t).card:ℤ)*(if 3 ∣ t then 10 else 3) := by
    intro t ht
    unfold forward
    refine (sum_le_card_nsmul _ _ (if 3 ∣ t then (10:ℤ) else 3) ?_).trans ?_
    · intro u hu
      let B := (Icc 1 10).filter fun d => u+d*L ∈ band L g t ∧ same t u (u+d*L)
      have hb : B.card ≤ if 3 ∣ t then 10 else 3 := by
        split_ifs with hdiv
        · exact (card_filter_le _ _).trans (by decide)
        · apply le_trans _ (show (Icc 1 10 |>.filter fun d : ℕ => 3 ∣ d).card ≤ 3 by decide)
          apply card_le_card
          intro d hd
          obtain ⟨hd',hv,_⟩ := mem_filter.mp hd
          exact mem_filter.mpr ⟨hd', (Shift44.support h3 hu hv).resolve_left hdiv⟩
      calc
        _ ≤ ∑ _d ∈ B, (1:ℤ) := by
          apply sum_le_sum
          intro d _
          nlinarith [MicaD45.pairWeight_sq_le_one t u, MicaD45.pairWeight_sq_le_one t (u+d*L),sq_nonneg (pairWeight t u - pairWeight t (u+d*L))]
        _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one]; split_ifs at * <;> exact_mod_cast hb
    · simp
  let T := gaps L g
  let U := T.filter fun t => 3 ∣ t
  let n := fun t => (band L g t).card
  have hc := easy L g (L/(2*g)) (by
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_lt L (show 0 < 2*g by omega)
    have := Nat.mod_add_div L (2*g)
    omega)
  have ht : 2*g*T.card ≤ L := (Nat.mul_le_mul_left _ hc).trans (Nat.mul_div_le _ _)
  have mass (V : Finset ℕ) : 3*g*(∑ t ∈ V, n t) ≤ V.card*(L^4+6*g) := by
    rw [mul_sum]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=V) (fun t _ => third_size L g t hg)
  have total : g^2*(7*(∑ t ∈ T, n t) + 14*(∑ t ∈ U, n t)) ≤ 2*L^5 := by
    have hu : 6*g*U.card ≤ L := tripleCount L g hg
    nlinarith only [Nat.mul_le_mul_left (2*g) (mass T),Nat.mul_le_mul_left (6*g) (mass U), Nat.mul_le_mul_right (L^4+6*g) ht,Nat.mul_le_mul_right (L^4+6*g) hu,Nat.mul_le_mul_left L hl]
  apply le_trans _ (show (g:ℤ)^2*(7*(∑ t ∈ T, (n t:ℤ)) + 14*(∑ t ∈ U, (n t:ℤ))) ≤ 2*(L:ℤ)^5 by exact_mod_cast total)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold U
  rw [sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro t ht'
  have hh := h t ht'
  unfold n
  split_ifs at * <;> linarith
end Ten45
