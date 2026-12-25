import MobiusMode
open Finset ArithmeticFunction
namespace StopRule
def witness (a r : ℕ → ℕ) (b : ℕ) :=
  (a b, (r b).minFac, r b / (r b).minFac)
def candidate (l u : ℕ) (A : Finset ℕ) (z : ℕ × ℕ × ℕ) :=
  z.1 ∈ A ∧ 43 ≤ z.2.1 ∧ z.2.1.Prime ∧ z.2.1 ≤ z.2.2 ∧
  z.2.2.Coprime 6 ∧ l < z.1 * (z.2.1 * z.2.2) ∧ z.1 * (z.2.1 * z.2.2) ≤ u
theorem capacity (l u : ℕ) (A T : Finset ℕ) (a r : ℕ → ℕ)
    (pool : Finset (ℕ × ℕ × ℕ))
    (enumAll : ∀ z, candidate l u A z → z ∈ pool)
    (data : ∀ b ∈ T, a b ∈ A ∧ a b * r b = b ∧ l < b ∧ b ≤ u ∧
      1 < r b ∧ (r b).Coprime 6 ∧ 43 ≤ (r b).minFac) :
    (T.filter fun b => ¬ (r b).Prime).card ≤ pool.card := by
  have back (b : ℕ) (hb : b ∈ T) :
      (witness a r b).1 * ((witness a r b).2.1 * (witness a r b).2.2) = b := by
    simp only [witness, Nat.mul_div_cancel' (Nat.minFac_dvd _)]
    exact (data b hb).2.1
  apply card_le_card_of_injOn (witness a r)
  · intro b hb
    obtain ⟨ht,comp⟩ := mem_filter.mp hb
    obtain ⟨ha,_,hl,hu,hr,co,hp⟩ := data b ht
    have prime := Nat.minFac_prime (show r b ≠ 1 by omega)
    have small := Nat.minFac_sq_le_self (show 0 < r b by omega) comp
    apply enumAll
    unfold candidate
    rw [back b ht]
    exact ⟨ha,hp,prime,(Nat.le_div_iff_mul_le prime.pos).mpr (by simpa [sq,witness] using small),
      Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd (Nat.minFac_dvd _)) co,hl,hu⟩
  · intro b hb c hc eq
    exact (back b (mem_filter.mp hb).1).symm.trans
      ((congrArg (fun z : ℕ × ℕ × ℕ => z.1*(z.2.1*z.2.2)) eq).trans (back c (mem_filter.mp hc).1))
theorem tail (T : Finset ℕ) (r : ℕ → ℕ) (C : ℕ)
    (cover : (T.filter fun b => ¬ (r b).Prime).card ≤ C) :
    -(T.card:ℤ) ≤ ∑ b ∈ T, moebius (r b) ∧
    (∑ b ∈ T, moebius (r b)) ≤ -(T.card:ℤ) + 2*(min C T.card:ℕ) := by
  have h := sum_le_sum (s := T) (f := fun b => moebius (r b))
    (g := fun b => (-1:ℤ) + 2*(if ¬ (r b).Prime then 1 else 0)) (by
      intro b _
      have bd := abs_le.mp (abs_moebius_le_one (n := r b))
      by_cases p : (r b).Prime
      · simp [p, moebius_apply_prime p]
      · simp [p];omega)
  rw [sum_add_distrib, ← mul_sum, sum_boole] at h
  simp only [sum_const, nsmul_eq_mul, mul_neg, mul_one] at h
  have bd := Finset.abs_sum_le_sum_abs (fun b => moebius (r b)) T
  have e := bd.trans (sum_le_sum (g := fun _ => (1:ℤ)) (fun _ _ => abs_moebius_le_one))
  simp at e
  have := abs_le.mp e
  omega
#print axioms capacity
#print axioms tail
theorem stratified (s : ℤ) (P N : Finset ℕ) (r : ℕ → ℕ) (cp cn : ℕ)
    (hp : (P.filter fun b => ¬ (r b).Prime).card ≤ cp)
    (hn : (N.filter fun b => ¬ (r b).Prime).card ≤ cn) :
    let B := s - (P.card : ℤ) + N.card
    let M := s + (∑ b ∈ P, moebius (r b)) - (∑ b ∈ N, moebius (r b))
    B - 2*(min cn N.card:ℕ) ≤ M ∧ M ≤ B + 2*(min cp P.card:ℕ) := by
  have a := tail P r cp hp
  have b := tail N r cn hn
  dsimp;omega
theorem original (T : Finset ℕ) (C : ℕ) (s : ℤ)
    (h : (T.filter fun b => ¬ Nat.Prime b).card ≤ C) :
    let M := s + ∑ b ∈ T, moebius b
    s - (T.card:ℤ) ≤ M ∧ M ≤ s - T.card + 2*(min C T.card:ℕ) ∧
    (2*(C:ℤ) < T.card - s → M < 0) ∧ ((T.card:ℤ) < s → 0 < M) := by
  have a := tail T (fun b => b) C h
  dsimp;omega
theorem stripped (a r : ℕ) (h : a.Coprime r) :
    moebius (a*r) = moebius a * moebius r :=
  isMultiplicative_moebius.map_mul_of_coprime h
theorem repeated (b : ℕ) (h : ¬ Squarefree b) : moebius b = 0 :=
  moebius_eq_zero_of_not_squarefree h
theorem stop (l u v : ℤ) (range : l ≤ v ∧ v ≤ u) :
    (u < 0 → v < 0) ∧ (0 < l → 0 < v) := by omega
#print axioms stratified
#print axioms original
#print axioms stripped
#print axioms repeated
#print axioms stop
end StopRule
