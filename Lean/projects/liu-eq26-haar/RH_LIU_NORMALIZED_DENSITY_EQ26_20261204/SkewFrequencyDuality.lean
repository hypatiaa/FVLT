import Mathlib

/-! Trace-one normalization of the finite norm-value character in Liu §13.3.
The character of the quadratic algebra is trivial on traces because the different generator
used for this character is skew. The proof below does not divide by two. -/

namespace Liu.NormalizedDensity

variable {E : Type*} [CommRing E] [StarRing E]

theorem trace_one_of_fixed_inverse (x v : E) (hv : star v = v) (hinv : (x + star x) * v = 1) :
    x * v + star (x * v) = 1 := by
  rw [star_mul, hv, mul_comm v (star x), ← add_mul, hinv]

theorem split_integral_trace_one {R : Type*} [CommRing R] :
    ∃ τ : R × R, τ + (τ.2, τ.1) = 1 :=
  ⟨(1,0), by ext <;> simp⟩

/-- The skew-frequency test on fixed traces reads exactly the original additive test.
The difference of the two arguments is itself a trace. -/
theorem skew_trace_phase (ψ : AddChar E ℂ) (hψ : ∀ a, ψ (a + star a) = 1)
    {τ b : E} (hτ : τ + star τ = 1) (hb : star b = -b) (a : E) :
    ψ (τ * b * (a + star a)) = ψ (b * a) := by
  have hτ' : star τ = 1 - τ := eq_sub_of_add_eq' hτ
  have hexp : τ * b * (a + star a) =
      b * a + (τ * b * star a + star (τ * b * star a)) := by
    rw [star_mul, star_mul, star_star, hb, hτ']
    ring
  rw [hexp, ψ.map_add_eq_mul, hψ, mul_one]

/-- A trace-one change of frequency identifies the two annihilators. The right-hand side
is the integral skew box. The input `hself` is ordinary self-duality of the quadratic integer
ring for its different-normalized character. No residue-characteristic restriction enters. -/
theorem skew_annihilator_eq_integral (O : Subring E) (ψ : AddChar E ℂ)
    (hψ : ∀ a, ψ (a + star a) = 1) (hstar : ∀ a ∈ O, star a ∈ O)
    {τ b : E} (hτ : τ + star τ = 1) (hτO : τ ∈ O) (hb : star b = -b)
    (hself : (∀ a ∈ O, ψ (b * a) = 1) ↔ b ∈ O) :
    (∀ c ∈ O, star c = c → ψ (τ * b * c) = 1) ↔ b ∈ O := by
  constructor
  · intro h
    apply hself.mp
    intro a ha
    rw [← skew_trace_phase ψ hψ hτ hb]
    apply h _ (O.add_mem ha (hstar a ha))
    rw [star_add, star_star, add_comm]
  · intro h c hc _
    simpa only [mul_left_comm, mul_assoc] using hself.mpr h (τ*c) (O.mul_mem hτO hc)

/-- The conductor of the standard integral Hermitian box is the coordinatewise conductor.
Testing one supported coordinate gives the reverse inclusion. -/
theorem standard_hermitian_annihilator {k : ℕ} (O : Subring E) (ψ : AddChar E ℂ)
    (hstar : ∀ a ∈ O, star a ∈ O)
    (hself : ∀ b : E, (∀ a ∈ O, ψ (b*a) = 1) ↔ b ∈ O) (w : Fin k → E) :
    (∀ x : Fin k → E, (∀ i, x i ∈ O) → ψ (∑ i, w i * star (x i)) = 1) ↔
      ∀ i, w i ∈ O := by
  classical
  constructor
  · intro h i
    apply (hself (w i)).mp
    intro a ha
    let x (j : Fin k) := if j = i then star a else 0
    have hx (j : Fin k) : x j ∈ O := by
      dsimp [x]
      split_ifs
      · exact hstar a ha
      · exact O.zero_mem
    have hone : (∑ j, w j * star (x j)) = w i * a := by
      rw [Finset.sum_eq_single i]
      · simp [x]
      · intro j _ hj; simp [x, hj]
      · simp
    exact hone ▸ h x hx
  · intro h x hx
    have hterm (i : Fin k) : ψ (w i * star (x i)) = 1 :=
      (hself (w i)).mpr (h i) _ (hstar _ (hx i))
    suffices hs : ∀ s : Finset (Fin k), ψ (∑ i ∈ s, w i * star (x i)) = 1 from hs _
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, ψ.map_add_eq_mul, hterm, ih, mul_one]

#print axioms trace_one_of_fixed_inverse
#print axioms split_integral_trace_one
#print axioms skew_trace_phase
#print axioms skew_annihilator_eq_integral
#print axioms standard_hermitian_annihilator

end Liu.NormalizedDensity
