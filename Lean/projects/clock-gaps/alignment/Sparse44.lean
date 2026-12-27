import Square44
open Finset Rect43 ArithmeticFunction
open scoped Classical
namespace Shift44

def near (L u : ℕ) (S : Finset ℕ) :=
  (S.image fun d => u+d*L) ∪ (S.image fun d => u-d*L)

def edge (a : Finset ℕ) (L t : ℕ) (S : Finset ℕ) (u : ℕ) : ℤ :=
  ∑ v ∈ a.erase u with v ∈ near L u S, pairWeight t u * pairWeight t v

def short (s : Finset ℕ) (g L t : ℕ) (S : Finset ℕ) : ℤ :=
  ∑ r ∈ rows s g L, ∑ u ∈ fiber s g L r, edge (fiber s g L r) L t S u

theorem small (a : Finset ℕ) (L t : ℕ) (S : Finset ℕ) (u : ℕ) :
    edge a L t S u ≤ 2*(S.card:ℤ) := by
  have b : ∀ v, |pairWeight t v| ≤ 1 := by
    intro v
    rw [pairWeight, abs_mul]
    exact (mul_le_mul abs_moebius_le_one abs_moebius_le_one (abs_nonneg _) (by decide)).trans (by decide)
  have hc : ((a.erase u).filter fun v => v ∈ near L u S).card ≤ 2*S.card := by
    apply (card_le_card (show _ ⊆ near L u S from fun _ h => (mem_filter.mp h).2)).trans
    unfold near
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  unfold edge
  calc
    _ ≤ ∑ _v ∈ (a.erase u).filter (fun v => v ∈ near L u S), (1:ℤ) := by
      apply sum_le_sum
      intro v _
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact (mul_le_mul (b u) (b v) (abs_nonneg _) (by decide)).trans (by decide)
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast hc

theorem few (s : Finset ℕ) (g L t : ℕ) (S : Finset ℕ) :
    short s g L t S ≤ (s.card:ℤ)*(2*S.card) := by
  unfold short
  calc
    _ ≤ ∑ r ∈ rows s g L, ∑ _u ∈ fiber s g L r, 2*(S.card:ℤ) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => small _ _ _ _ _
    _ = _ := by rw [partition s g L (fun _ => 2*(S.card:ℤ)), sum_const,nsmul_eq_mul]

theorem sparse (g L H : ℕ) (hg : 0 < g) (S : ℕ → Finset ℕ)
    (hs : ∀ t ∈ gaps L g, (S t).card ≤ H) :
    (∑ t ∈ gaps L g, max (short (band L g t) g L t (S t)) 0) ≤ (H:ℤ)*L^5 := by
  have ht : (gaps L g).card ≤ L/2 := easy L g (L/2) (by
    have := Nat.mul_le_mul_right (L/2+1) (show 2 ≤ 2*g by omega)
    omega)
  calc
    _ ≤ ∑ _t ∈ gaps L g, (L:ℤ)^4 * (2*H) := by
      apply sum_le_sum
      intro t h
      apply max_le _ (by positivity)
      have hc : (band L g t).card ≤ L^4 := by
        apply card_image_le.trans
        unfold starts
        apply (card_filter_le _ _).trans
        rw [Nat.card_Ico]; omega
      apply (few _ _ _ _ _).trans
      have hb := hs t h
      have hc' : ((band L g t).card:ℤ) ≤ (L:ℤ)^4 := by exact_mod_cast hc
      gcongr
    _ = ((2:ℤ)*(gaps L g).card) * (H* (L:ℤ)^4) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ (L:ℤ) * (H*(L:ℤ)^4) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show 2*(gaps L g).card ≤ L by omega)
    _ = _ := by ring
#print axioms sparse
end Shift44
