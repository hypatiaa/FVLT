import Mathlib

namespace Axis11

theorem packet_span (S : Finset ℕ) (k : ℕ) (hc : 2*k < S.card)
    (hs : ∀ i ∈ S, i % 6 = 1 ∨ i % 6 = 5) :
    ∃ a ∈ S, ∃ b ∈ S, a + 6*k ≤ b := by
  have h : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' h
  let b := S.max' h
  have ha : a ∈ S := S.min'_mem h
  have hb : b ∈ S := S.max'_mem h
  refine ⟨a, ha, b, hb, ?_⟩
  have inj : Set.InjOn (fun i : ℕ => i / 3) (S : Set ℕ) := by
    intro i hi j hj eq
    have u := hs i hi
    have v := hs j hj
    change i / 3 = j / 3 at eq
    omega
  have sub : S.image (fun i => i / 3) ⊆ Finset.Icc (a / 3) (b / 3) := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (S.min'_le i hi),
      Nat.div_le_div_right (S.le_max' i hi)⟩
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj, Nat.card_Icc] at bound
  have u := hs a ha
  have v := hs b hb
  omega

theorem width_cap (S : Finset ℕ) (k n d X : ℕ) (hn : 0 < n) (hc : 2*k < S.card)
    (hs : ∀ i ∈ S, i % 6 = 1 ∨ i % 6 = 5)
    (hclock : ∀ i ∈ S, n*d*i ≤ X ∧ X < (n+1)*d*i) :
    6*k*n*(n+1)*d < X := by
  obtain ⟨a, ha, b, hb, hab⟩ := packet_span S k hc hs
  have h₁ := Nat.mul_le_mul_left (n*d) hab
  have h₂ := Nat.mul_le_mul_left (n+1) (h₁.trans (hclock b hb).1)
  have h₃ := Nat.mul_le_mul_left n (Nat.succ_le_of_lt (hclock a ha).2)
  nlinarith only [h₂, h₃, hn]

theorem collision_bound (k n m d X : ℕ) (hlt : m < n)
    (haxis : min (m%72) (71-m%72) = min (n%72) (71-n%72))
    (hw : 6*k*n*(n+1)*d < X) :
    6*k*36*37*d < X := by
  have hn : 36 ≤ n := by
    by_contra! h
    rw [Nat.mod_eq_of_lt (show m < 72 by omega), Nat.mod_eq_of_lt (show n < 72 by omega)] at haxis
    omega
  exact lt_of_le_of_lt (by gcongr; omega) hw

theorem axis_injective (A : Finset ℕ) (k d X : ℕ) (hfar : X ≤ 6*k*36*37*d)
    (hw : ∀ n ∈ A, 6*k*n*(n+1)*d < X) :
    Set.InjOn (fun n : ℕ => min (n%72) (71-n%72)) (A : Set ℕ) := by
  intro m hm n hn eq
  rcases lt_trichotomy m n with h | h | h
  · exact False.elim ((not_lt_of_ge hfar) (collision_bound k n m d X h eq (hw n hn)))
  · exact h
  · exact False.elim ((not_lt_of_ge hfar) (collision_bound k m n d X h eq.symm (hw m hm)))

theorem row_envelope (A : Finset ℕ) (k d X : ℕ) (hp : ∀ n ∈ A, 0 < n)
    (hw : ∀ n ∈ A, 6*k*n*(n+1)*d < X) (hne : A.Nonempty) :
    6*k*A.card^2*d < X := by
  let n := A.max' hne
  have sub : A ⊆ Finset.Icc 1 n :=
    fun i hi => Finset.mem_Icc.mpr ⟨hp i hi, A.le_max' i hi⟩
  have hc := Finset.card_le_card sub
  rw [Nat.card_Icc] at hc
  have hn : A.card ≤ n := by omega
  apply lt_of_le_of_lt _ (hw n (A.max'_mem hne))
  rw [pow_two, ← mul_assoc]
  gcongr
  omega

end Axis11

#print axioms Axis11.axis_injective
#print axioms Axis11.row_envelope

#print axioms Axis11.packet_span
#print axioms Axis11.width_cap
#print axioms Axis11.collision_bound
