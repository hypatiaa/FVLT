import FVLTDivisorHighestLadderV1

/-! Exact arithmetic addresses and amplitudes of the normalized highest ladder. -/
namespace FVLT.DivisorLadderAddressV1
open DivisorAtlasV1 FiniteMatrixAdjointV1 HassePrimeOperatorsV1 ArithmeticMovesV1
open DivisorSpinNormalizationV1 DivisorNormalizedAdjointV1 DivisorSl2TripleV1 DivisorHighestLadderV1
open SpinProductWeightsV1
noncomputable section
variable {N : ℕ} [NeZero N]

def address {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n≤N.factorization p) : Divisor N :=
  ⟨N/p^n,Nat.div_dvd_of_dvd ((hp.pow_dvd_iff_le_factorization (NeZero.ne N)).mpr hn)⟩

theorem address_exponent {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n≤N.factorization p) :
    (address (N:=N) hp n hn).val.factorization p=N.factorization p-n := by
  change (N/p^n).factorization p=_
  rw [Nat.factorization_div ((hp.pow_dvd_iff_le_factorization (NeZero.ne N)).mpr hn),
    Nat.factorization_pow,hp.factorization]
  simp

theorem address_zero {p : ℕ} (hp : p.Prime) : address (N:=N) hp 0 (Nat.zero_le _)=highest := by
  apply Divisor.ext
  simp [address,highest]

theorem address_divisible {p n : ℕ} (hp : p.Prime) (hn : n+1≤N.factorization p) :
    p ∣ (address (N:=N) hp n (by omega)).val := by
  apply (hp.dvd_iff_one_le_factorization (divisor_ne_zero (NeZero.ne N) _)).mpr
  rw [address_exponent]
  omega

theorem lower_address {p n : ℕ} (hp : p.Prime) (hn : n+1≤N.factorization p) :
    ArithmeticMovesV1.lower (address (N:=N) hp n (by omega)) (address_divisible hp hn)=address (N:=N) hp (n+1) hn := by
  apply Divisor.ext
  change (N/p^n)/p=N/p^(n+1)
  rw [Nat.div_div_eq_div_mul,pow_succ]

theorem address_edge {p n : ℕ} (hp : p.Prime) (hn : n+1≤N.factorization p) :
    edgeCoefficient p (address (N:=N) hp (n+1) hn)=Real.sqrt (edge (N.factorization p) n:ℝ) := by
  unfold edgeCoefficient
  rw [address_exponent]
  have h1 : N.factorization p-(n+1)+1=N.factorization p-n := by omega
  have h2 : N.factorization p-(N.factorization p-(n+1))=n+1 := by omega
  have he : edge (N.factorization p) (N.factorization p-(n+1))=edge (N.factorization p) n := by
    unfold edge
    rw [h1,h2]
    exact Nat.mul_comm _ _
  rw [he]

theorem descend_address {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n≤N.factorization p) :
    descend (N:=N) p n=(SpinSqrtNormalizationV1.entry (N.factorization p) n:ℂ) • basis (address (N:=N) hp n hn) := by
  induction n with
  | zero => rw [descend_zero,address_zero,SpinSqrtNormalizationV1.entry_zero]; simp
  | succ n ih =>
    have hn0 : n≤N.factorization p := by omega
    rw [descend_succ,ih hn0,map_smul,lowering_actual hp _ (address_divisible hp hn),
      lower_address (N:=N) hp hn,address_edge hp hn,smul_smul]
    have hc : (SpinSqrtNormalizationV1.entry (N.factorization p) n:ℂ)*
        (Real.sqrt (edge (N.factorization p) n:ℝ):ℂ)=
          (SpinSqrtNormalizationV1.entry (N.factorization p) (n+1):ℂ) := by
      rw [SpinSqrtNormalizationV1.entry_succ,Complex.ofReal_mul]
      ring
    rw [hc]

theorem address_injective {p m n : ℕ} (hp : p.Prime)
    (hm : m≤N.factorization p) (hn : n≤N.factorization p)
    (he : address (N:=N) hp m hm=address hp n hn) : m=n := by
  have h := congrArg (fun d : Divisor N => d.val.factorization p) he
  rw [address_exponent,address_exponent] at h
  omega

theorem descend_support {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n≤N.factorization p)
    (d : Divisor N) : descend (N:=N) p n d≠0 ↔ d=address hp n hn := by
  rw [descend_address hp n hn]
  have hc : (SpinSqrtNormalizationV1.entry (N.factorization p) n:ℂ)≠0 := by
    exact_mod_cast SpinSqrtNormalizationV1.entry_ne_zero hn
  by_cases hd : d=address (N:=N) hp n hn
  · subst d; simp [basis,hc]
  · simp [basis,hd]

theorem scaled_basis_inner (c : ℝ) (d : Divisor N) :
    FiniteMatrixAdjointV1.inner ((c:ℂ) • basis d) ((c:ℂ) • basis d)=(c^2:ℝ) := by
  simp [FiniteMatrixAdjointV1.inner,basis,Pi.single_apply,pow_two]

theorem descend_inner {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n≤N.factorization p) :
    FiniteMatrixAdjointV1.inner (descend (N:=N) p n) (descend p n)=(productWeight (N.factorization p) n:ℂ) := by
  rw [descend_address (N:=N) hp n hn,scaled_basis_inner]
  exact_mod_cast SpinSqrtNormalizationV1.entry_sq (N.factorization p) n

theorem descend_normSq {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n≤N.factorization p) :
    normSq (descend (N:=N) p n)=(productWeight (N.factorization p) n:ℝ) := by
  have h := descend_inner hp n hn
  rw [inner_self] at h
  exact_mod_cast h

theorem descend_binomial_normSq {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n≤N.factorization p) :
    normSq (descend (N:=N) p n)=((n.factorial^2*(N.factorization p).choose n:ℕ):ℝ) := by
  rw [descend_normSq hp n hn,SpinBinomialWeightsV1.product_binomial]

end
end FVLT.DivisorLadderAddressV1
