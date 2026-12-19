import ExplicitCutoff
import CutoffFactors

namespace AtlasPairs

theorem conservative149 {N : ℕ} {d : Ledger N 92149} (ex : Exceptions d)
    (hT : (Real.pi^2/6)*pairCoefficient 92149 ≤ checkpointUpper)
    (hN : 42090428328144044306794022056 ≤ N) : 0 < crossingNet d := by
  have hn : (42090428328144044306794022056:ℝ) ≤ N := by exact_mod_cast hN
  have hy : 2*(92149:ℝ) ≤ N := by linarith
  have bound := explicit_uniform_ratio (N:ℝ) 1024 92149 hy (by norm_num) cutoff_factor_cap
  have hs : Real.sqrt (92149:ℝ) ≤ 304 := by
    calc
      _ ≤ Real.sqrt ((304:ℝ)^2) := Real.sqrt_le_sqrt (by norm_num)
      _ = _ := by rw [Real.sqrt_sq_eq_abs]; norm_num
  have he : |lowMass N 92149-N*pairCoefficient 92149| ≤
      (1376909524992:ℝ)*Real.sqrt N := by
    rw [lowMass_eq_lowPairs]
    apply bound.trans
    calc
      _ ≤ (92149:ℝ)*(48*1024*Real.sqrt N*304) := by norm_num; gcongr
      _ = _ := by ring
  apply explicit_cutoff_transfer ex (K:=1376909524992) (D:=149)
    (by norm_num) (by norm_num) (checkpoint_margin149 cutoff_pi_square hT).le he
  norm_num; exact hN

theorem weighted149 {N : ℕ} {d : Ledger N 92149} (ex : Exceptions d)
    (hT : (Real.pi^2/6)*pairCoefficient 92149 ≤ checkpointUpper)
    (cert : weightedRows 92149 ≤ (54383466611638624:ℝ)/1000000000)
    {c K : ℝ} (hc : 0 ≤ c) (sieve : SixSieve c)
    (hk : 4*c*((54383466611638624:ℝ)/1000000000) ≤ K)
    (hy : 2*(92149:ℝ) ≤ N) (hcut : (149*K)^2+8*149 ≤ (N:ℝ)) :
    0 < crossingNet d := by
  have he : |lowMass N 92149-N*pairCoefficient 92149| ≤ K*Real.sqrt N := by
    rw [lowMass_eq_lowPairs]
    apply (weighted_ratio_budget (N:ℝ) c 92149 hy hc sieve).trans
    calc
      _ ≤ 4*c*Real.sqrt N*((54383466611638624:ℝ)/1000000000) :=
        mul_le_mul_of_nonneg_left cert (by positivity)
      _ = (4*c*((54383466611638624:ℝ)/1000000000))*Real.sqrt N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _)
  exact explicit_cutoff_transfer ex (K:=K) (D:=149)
    (le_trans (by positivity) hk) (by norm_num) (checkpoint_margin149 cutoff_pi_square hT).le he hcut

theorem published_weighted149 {N : ℕ} {d : Ledger N 92149} (ex : Exceptions d)
    (hT : (Real.pi^2/6)*pairCoefficient 92149 ≤ checkpointUpper)
    (cert : weightedRows 92149 ≤ (54383466611638624:ℝ)/1000000000)
    (hN : 151282532913931943104396 ≤ N) : 0 < crossingNet d := by
  have hn : (151282532913931943104396:ℝ) ≤ N := by exact_mod_cast hN
  exact weighted149 ex hT cert (K:=2610406398) (by norm_num) published_six_sieve
    (by norm_num) (by linarith) (by norm_num; exact hN)

theorem stronger_weighted149 {N : ℕ} {d : Ledger N 92149} (ex : Exceptions d)
    (hT : (Real.pi^2/6)*pairCoefficient 92149 ≤ checkpointUpper)
    (cert : weightedRows 92149 ≤ (54383466611638624:ℝ)/1000000000)
    (sieve : SixSieve (1/3))
    (hN : 116730350007234208913 ≤ N) : 0 < crossingNet d := by
  have hn : (116730350007234208913:ℝ) ≤ N := by exact_mod_cast hN
  exact weighted149 ex hT cert (K:=72511289) (by norm_num) sieve
    (by norm_num) (by linarith) (by norm_num; exact hN)

end AtlasPairs
