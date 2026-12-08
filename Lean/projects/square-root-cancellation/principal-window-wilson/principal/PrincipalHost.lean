import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.EveryCharacterOfLiteratureOfVWin
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.VwinOfRow
import Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalCentralUnits.RecTExists
import Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.IntegralStructures.RowSrc

/-!
The modulus-one specialization of Alpöge's published tied-window argument.
The window is built for `PChar.one`. The analytic step applies to its cyclic
level, and the final application uses membership of `PChar.one` in that level.
-/

set_option synthInstance.maxHeartbeats 200000

namespace FVLT.AutomorphicTransfer

open Formalism.BasicNotions Formalism.MainNotions Formalism.HC
  GlobalTheory.EX GlobalTheory.Fc UpperTheory.Top UpperTheory.LiteratureTheorems

/-- Extract the principal cyclic window from the host supplied by the connected-family theorem. -/
theorem principal_window_of_topG {la : ℝ} (hla : 1 < la) (hG : TopG)
    (hS : HostExW la (GChi PChar.one).req) :
    ChebyshevInequalityAtWindowScale (Fam := FamP) (fun Fm => Fm.toFamCore)
      (fun Fm => ChainTied Fm) la (Level.cyc PChar.one) := by
  obtain ⟨eD, eL, ε₁, h₁, h₂⟩ := hG la (GChi PChar.one) hla hS
    (hypV_of_cls PChar.one la)
  refine ⟨eD, eL, ε₁, h₁, fun eps heps hlt => ?_⟩
  obtain ⟨Fm, hCls, hTied⟩ := h₂ eps heps hlt
  exact ⟨Fm, eFamC_of_cls PChar.one la Fm hCls, hCls.1, hTied⟩

/-- The principal-character instance of the automorphic window construction. -/
theorem principal_window_of_green (hG : GlobalTheory.GLq.Green)
    (hV : VWinAt PChar.one 401)
    (h : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm)
      DefiniteSideCondition)) :
    ChebyshevInequalityAtWindowScale (Fam := FamP) (fun Fm => Fm.toFamCore)
      (fun Fm => ChainTied Fm) (3 / 2) (Level.cyc PChar.one) :=
  h.elim fun hyps => principal_window_of_topG (la := 3 / 2) (by norm_num)
    (GlobalTheory.Fc.forall_goal_of_shape_of_hyps _ _ _ _
      (UpperTheory.Top.shape_closed_link_n_of_green hG) trivial trivial hyps)
    (supplyChi PChar.one hV)

/-- Supply the principal window using the published literature and local matching. -/
theorem principal_window_of_literature (O : OpenLiteratureStatements)
    (hV : VWinAt PChar.one 401) :
    ChebyshevInequalityAtWindowScale (Fam := FamP) (fun Fm => Fm.toFamCore)
      (fun Fm => ChainTied Fm) (3 / 2) (Level.cyc PChar.one) := by
  let P := published_results_eigen O
  let F := published_results_first O
  have hMatch := theta_integrals_agree_and_local_matching_of_literature O
  have hL := local_langlands_gl_recT_exists_of_literature O
  have hX := SelfIntersectionVolumeEstimates.topCovolSlim2_use_alt_alt
    (resolution_char_zero_of_literature O)
    (principalisation_char_zero_of_literature O)
    (poincare_lelong_inv_of_literature O)
    PositivityTheory.Pf1.HilbertSamuelMoriwaki.hsUse_outright
    PositivityTheory.Pf1.HilbertSamuelMoriwaki.moriwakiBig_outright
    (fargues_exact_of_literature O) (zarhin_statement O)
    (nef_rr_of_literature O) (siegel_toroidal_integral_of_literature O)
    (toroidal_for_fan_ks_of_literature O) (semi_abelian_lie_seminegative_of_literature O)
    (point_separation_pair_of_literature O) (ar_degree_of_literature O)
    (published_results_arithmetic O) (grothendieck_deformation_of_literature O)
  exact principal_window_of_green (GlobalTheory.GreenBridge.green_of_regular P.greenRegularCharacters) hV
    (UpperTheory.Lit.nonempty_hyps_definite_side_of_closed_bound P F hMatch.1 hMatch.2 hX hL
      fun cDep => UpperTheory.N.boundAtTwoThree_linked_of_recT P.nLink
        (GlobalTheory.Mem.Top.Bl.parametersOfDependence hL cDep))

theorem principal_window :
    ChebyshevInequalityAtWindowScale (Fam := FamP) (fun Fm => Fm.toFamCore)
      (fun Fm => ChainTied Fm) (3 / 2) (Level.cyc PChar.one) := by
  have hRow := UpperTheory.Gal.Int.galoisLocalGlobalStrong_recParameter
  exact principal_window_of_literature ⟨hRow, UpperTheory.Zero.LLC.recTExists, hRow⟩
    (UpperTheory.One.vwin_of_row hRow PChar.one)

/-- Apply the analytic window theorem only to the principal cyclic level. -/
theorem principal_zero_free : PChar.one.ZeroFreeAbove (1 / 2) := by
  have hLevel : (Level.cyc PChar.one).ZeroFreeLevel :=
    level_of_tiedWin (UpperTheory.Comparison₂.level_gm_le_on_family_scales (Level.cyc PChar.one))
      (UpperTheory.Comparison₂.formB (Level.cyc PChar.one) (3 / 2) (by norm_num))
      principal_window
  exact hLevel PChar.one (Level.mem_cyc PChar.one)

theorem principal_lfunction_ne_zero (s : ℂ) (hs : 1 / 2 < s.re) :
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s ≠ 0 :=
  principal_zero_free s hs

/-- Nonvanishing of mathlib's totalized zeta function on the right half-plane. -/
theorem zeta_ne_zero (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
  simpa only [DirichletCharacter.LFunction_modOne_eq] using principal_lfunction_ne_zero s hs

end FVLT.AutomorphicTransfer
