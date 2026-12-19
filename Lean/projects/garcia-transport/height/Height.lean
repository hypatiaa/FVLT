import Latent
namespace AtlasPairs
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

/-- Two admissible residues modulo six. -/
theorem band_size (n : ℕ) : (denominatorBand n).card ≤ 2*(n/12+2) := by
  let f (q : ℕ) := (q/6,q%6)
  have h : (denominatorBand n).card ≤ ((Icc (n/12) (n/6)) ×ˢ ({1,5} : Finset ℕ)).card := by
    apply card_le_card_of_injOn f
    · intro q hq
      change q ∈ denominatorBand n at hq
      simp only [denominatorBand, mem_filter, mem_Icc] at hq
      have hh : Nat.Coprime 6 (q%6) := by
        unfold Nat.Coprime
        rw [Nat.gcd_comm, ← Nat.gcd_rec]
        exact hq.2.2.symm
      have r : ∀ t : Fin 6, Nat.Coprime 6 t.val → t.val = 1 ∨ t.val = 5 := by decide
      have hr : q%6 = 1 ∨ q%6 = 5 := r ⟨q%6,by omega⟩ hh
      simp only [f, SetLike.mem_coe, mem_product, mem_Icc, mem_insert, mem_singleton]
      exact ⟨⟨by omega,by omega⟩,hr⟩
    · intro a _ b _ e
      simp only [f,Prod.mk.injEq] at e
      omega
  rw [card_product, Nat.card_Icc,show ({1,5}:Finset ℕ).card = 2 by decide] at h
  omega

variable {N Y : ℕ}
/-- Every nonzero exception is either a free pair or an internal edge.
The endpoint fields certify that internal edges form a matching. -/
structure Exceptions (d : Ledger N Y) where
  free : Finset (ℕ × ℕ)
  inner : Finset (ℕ × ℕ)
  split : free ∪ inner ⊆ d.E
  dis : Disjoint free inner
  zero : ∀ z ∈ d.E \ (free ∪ inner), pairWeight z = 0
  plus : ∀ z ∈ free, pairWeight z = 2
  minus : ∀ z ∈ inner, pairWeight z = -2
  left : Set.InjOn (Prod.fst : ℕ × ℕ → ℕ) ↑inner
  right : Set.InjOn (Prod.snd : ℕ × ℕ → ℕ) ↑inner
  apart : Disjoint (inner.image Prod.fst) (inner.image Prod.snd)

variable {d : Ledger N Y} (e : Exceptions d)
theorem signed_exceptions :
    crossingNet d = -lowMass N Y + 2*(e.free.card:ℝ) - 2*(e.inner.card:ℝ) := by
  have z := sum_eq_zero e.zero
  have a : (∑ x ∈ e.free, pairWeight x) = ∑ _x ∈ e.free, (2:ℝ) := sum_congr rfl e.plus
  have b : (∑ x ∈ e.inner, pairWeight x) = ∑ _x ∈ e.inner, (-2:ℝ) := sum_congr rfl e.minus
  rw [hidden_balance, ← sum_sdiff e.split, z, sum_union e.dis, a,b,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  ring

theorem inner_cap : e.inner.card ≤ N/12+2 := by
  have h : e.inner.image Prod.fst ∪ e.inner.image Prod.snd ⊆ denominatorBand N := by
    intro q hq
    have endpoints (x : ℕ × ℕ) (hx : x ∈ e.inner) :
        x.1 ∈ denominatorBand N ∧ x.2 ∈ denominatorBand N := by
      have ht := d.exc (e.split (mem_union_right _ hx))
      rcases x with ⟨u,v⟩
      simp only [actualPairs,mem_filter,mem_product,mem_Icc,Nat.coprime_mul_iff_left] at ht
      simp only [denominatorBand,mem_filter,mem_Icc]
      exact ⟨⟨ht.1.1,ht.2.1,ht.2.2.2.1.1⟩,⟨ht.1.2,by omega,ht.2.2.2.1.2⟩⟩
    rcases mem_union.mp hq with h|h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (endpoints x hx).1
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (endpoints x hx).2
  have t := (card_le_card h).trans (band_size N)
  rw [card_union_of_disjoint e.apart, card_image_of_injOn e.left,
      card_image_of_injOn e.right] at t
  omega

include e in
theorem uniform_floor :
    -lowMass N Y - ((N:ℝ)/6 + 4) ≤ crossingNet d := by
  have h : 12 * e.inner.card ≤ N + 24 := by have := inner_cap e; omega
  have h' : 12 * (e.inner.card:ℝ) ≤ (N:ℝ) + 24 := by exact_mod_cast h
  rw [signed_exceptions e]
  linarith [Nat.cast_nonneg (α := ℝ) e.free.card]

include e in
theorem force_positive {err : ℝ}
    (he : |lowMass N Y - N * pairCoefficient Y| ≤ err)
    (hc : N * pairCoefficient Y + err + (N:ℝ)/6 + 4 < 0) :
    0 < crossingNet d := by
  linarith [uniform_floor e,(abs_le.mp he).2]

theorem no_free (small : ∀ z ∈ e.free, 2*Y*(z.2-z.1) ≤ N) : e.free = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨u,v⟩ hz
  exact (Nat.not_lt_of_ge (small (u,v) hz))
    (low_span (d.exc (e.split (mem_union_left _ hz))))

theorem one_sided (small : ∀ z ∈ e.free, 2*Y*(z.2-z.1) ≤ N) :
    crossingNet d ≤ -lowMass N Y := by
  rw [signed_exceptions e,no_free e small]
  simp

/-- A bound even when the unmatched population is spread out. -/
theorem free_budget (U : Finset ℕ) (hu : ∀ z ∈ e.free, z.1 ∈ U ∧ z.2 ∈ U) :
    crossingNet d + lowMass N Y ≤ (U.card : ℝ)^2 := by
  have hs : e.free ∪ e.free.image Prod.swap ⊆ U ×ˢ U := by
    intro z hz
    rw [mem_product]
    rcases mem_union.mp hz with h|h
    · exact hu z h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact ⟨(hu x hx).2,(hu x hx).1⟩
  have lt (z : ℕ × ℕ) (hz : z ∈ e.free) : z.1 < z.2 := by
    have h := d.exc (e.split (mem_union_left _ hz))
    exact (mem_filter.mp h).2.2.1
  have dis : Disjoint e.free (e.free.image Prod.swap) := by
    rw [disjoint_left]
    intro z hz h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (lt x hx).not_gt (lt x.swap hz)
  have h := card_le_card hs
  rw [card_union_of_disjoint dis, card_image_of_injective _ Prod.swap_injective, card_product] at h
  have hr : (e.free.card:ℝ) + e.free.card ≤ (U.card:ℝ) * U.card := by exact_mod_cast h
  rw [signed_exceptions e]
  nlinarith [Nat.cast_nonneg (α := ℝ) e.inner.card]

/-- Explicit fixed-height sufficient condition. It allows arbitrary free spread. -/
theorem negative_density_transfer {δ : ℝ} (_hδ : 0 < δ)
    (hc : pairCoefficient Y ≤ -(1/6:ℝ) - δ)
    (he : |lowMass N Y - N * pairCoefficient Y| + 4 < N * δ)
    (ex : Exceptions d) : 0 < crossingNet d := by
  apply force_positive ex le_rfl
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

theorem fixed_height_reversal {y : ℕ} (hc : pairCoefficient y < -(1/6:ℝ)) :
    ∃ T : ℝ, ∀ n : ℕ, T < n → 2*y ≤ n →
      ∀ l : Ledger n y, Exceptions l → 0 < crossingNet l := by
  obtain ⟨A,hA,h⟩ := height_error (show (0:ℝ)<1 by norm_num)
  let δ := -(1/6:ℝ) - pairCoefficient y
  let B := A * (y:ℝ)^(3/2+(1:ℝ))
  have hd : 0 < δ := by unfold δ; linarith
  refine ⟨max 1 (((B+4)/δ)^2),?_⟩
  intro n hn hy l ex
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hn
  apply negative_density_transfer hd (by unfold δ; linarith) _ ex
  have h3 : 1 < Real.sqrt n := by
    exact (Real.lt_sqrt (show (0:ℝ) ≤ 1 by norm_num)).mpr (by simpa using h1)
  have h4 : (B+4)/δ < Real.sqrt n :=
    (Real.lt_sqrt (show 0 ≤ (B+4)/δ by unfold B; positivity)).mpr h2
  have bound := mul_lt_mul_of_pos_left ((div_lt_iff₀ hd).mp h4)
    (show 0 < Real.sqrt n by positivity)
  rw [← mul_assoc, Real.mul_self_sqrt (by positivity)] at bound
  have err : |lowMass n y - n * pairCoefficient y| ≤ Real.sqrt n * B := by
    unfold lowMass B
    change |(∑ z ∈ actualPairs n y, 2*(μ z.1:ℝ)*(μ z.2:ℝ)) - _| ≤ _
    rw [actual_reindex, ← mul_assoc, mul_comm (Real.sqrt n) A]
    exact h n y (by exact_mod_cast hy)
  nlinarith

end
end AtlasPairs



