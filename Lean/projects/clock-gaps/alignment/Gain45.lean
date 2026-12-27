import D45.Core
open Rect43 Finset Shift44 ArithmeticFunction
open scoped Classical
namespace Gain45

theorem band_size (L g t : ℕ) (hg : 0 < g) :
    2*g*(band L g t).card ≤ L^4 + 4*g := by
  let k := L^4 / (2*g)
  have h : (band L g t).card ≤ (Icc k (k+k+1)).card := by
    apply card_le_card_of_injOn (fun u => u/2)
    · intro u hu
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
      have b := mem_Ico.mp (mem_filter.mp ha).1
      simp only [mem_coe,mem_Icc,Nat.div_div_eq_div_mul,mul_comm g 2]
      have h1 : k ≤ a / (2*g) := Nat.div_le_div_right b.1
      have h2 := Nat.mod_add_div (L^4) (2*g)
      have h3 := Nat.mod_lt (L^4) (show 0 < 2*g by omega)
      refine ⟨h1, Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)⟩
      unfold k
      rw [Nat.succ_eq_add_one, mul_comm (L^4 / (2*g) + _ + 1 + 1)]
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
      change u/2 = v/2 at eq
      omega
  rw [Nat.card_Icc, show k+k+1+1-k = k+2 by generalize k = z; omega] at h
  have h' : (band L g t).card ≤ k+2 := h
  apply (Nat.mul_le_mul_left (2*g) h').trans
  rw [Nat.mul_add,show 2*g*2 = 4*g by ring]
  exact Nat.add_le_add_right (Nat.mul_div_le _ _) _

theorem diagonal (L g : ℕ) (hg : 0 < g) :
    4*g^2*(∑ t ∈ gaps L g, (band L g t).card) ≤ L*(L^4+4*g) := by
  have h := easy L g (L/(2*g)) (by
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_lt L (show 0 < 2*g by omega)
    have := Nat.mod_add_div L (2*g)
    omega)
  have ht := (Nat.mul_le_mul_left (2*g) h).trans (Nat.mul_div_le _ _)
  rw [show 4*g^2 = 2*g*(2*g) by ring, mul_assoc, Finset.mul_sum]
  apply (Nat.mul_le_mul_left (2*g) (sum_le_sum (s := gaps L g) (fun t _ => band_size L g t hg))).trans
  rw [sum_const,smul_eq_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ ht

noncomputable def forward (L g t : ℕ) (S : Finset ℕ) (same : ℕ → ℕ → Prop) : ℤ :=
  ∑ u ∈ band L g t, ∑ d ∈ S with u+d*L ∈ band L g t ∧ same u (u+d*L),
    pairWeight t u * pairWeight t (u+d*L)

theorem near_budget (L g : ℕ) (hg : 0 < g) (hl : 28*g ≤ L^4) (h3 : ¬3 ∣ L)
    (S : ℕ → Finset ℕ) (same : ℕ → ℕ → ℕ → Prop)
    (hs : ∀ t ∈ gaps L g, ((S t).filter fun d => 3 ∣ t ∨ 3 ∣ d).card ≤ 3) :
    (g:ℤ)^2 * (∑ t ∈ gaps L g, (((band L g t).card : ℤ) + 2 * forward L g t (S t) (same t))) ≤ 2*(L:ℤ)^5 := by
  have h : ∀ t ∈ gaps L g, forward L g t (S t) (same t) ≤ ((band L g t).card:ℤ)*3 := by
    intro t ht
    unfold forward
    refine (sum_le_card_nsmul _ _ (3:ℤ) ?_).trans ?_
    · intro u hu
      let B := (S t).filter fun d => u+d*L ∈ band L g t ∧ same t u (u+d*L)
      have hb : B.card ≤ 3 := by
        apply le_trans _ (hs t ht)
        apply card_le_card
        intro d hd
        obtain ⟨hd',hv,_⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨hd', Shift44.support h3 hu hv⟩
      calc
        _ ≤ ∑ _d ∈ B, (1:ℤ) := by
          apply sum_le_sum
          intro d _
          nlinarith [MicaD45.pairWeight_sq_le_one t u, MicaD45.pairWeight_sq_le_one t (u+d*L),sq_nonneg (pairWeight t u - pairWeight t (u+d*L))]
        _ ≤ 3 := by simpa using (show (B.card:ℤ) ≤ 3 by exact_mod_cast hb)
    · simp
  have b : 7*g^2*(∑ t ∈ gaps L g, (band L g t).card) ≤ 2*L^5 := by
    nlinarith [Nat.mul_le_mul_left L hl, diagonal L g hg]
  apply le_trans _ (show (7:ℤ)*g^2*(∑ t ∈ gaps L g, ((band L g t).card:ℤ)) ≤ 2*(L:ℤ)^5 by exact_mod_cast b)
  rw [mul_comm 7, mul_assoc, Finset.mul_sum _ _ (7:ℤ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact sum_le_sum fun t ht => by linarith [h t ht]
end Gain45
