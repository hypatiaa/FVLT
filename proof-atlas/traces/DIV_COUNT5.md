# Alpöge’s DIV and Count5

Source review, 2026-11-28. Static source read of `leanprover-community/riemann-hypothesis`, original commit `40e56bab026552e089d7afcfeff08d2defb9c005`. The companion SlopeIneq/HHBound report was available and was read before this trace. The declarations and line references below were checked against the pinned source. This audit ran no Lean build or kernel replay.

**The local divisibility witness is a column period in the coefficient number field.** At each finite place the proof needs a zero alternative or a lower bound on its additive valuation. **The negative `log T` term has a different source.** Each word has one prime level \(T_u\) and one terminal functional in the chain of maps. The terminal height contributes \(-\sum_{t\in TT}a_t\log T_u\) once. The \(m\) lift steps enter through a separate sum of step heights. Count5 shows how large this one \(T_u\) must be in terms of all \(m\) lift weights. [Period bound][period] · [terminal and step heights][inputs] · [prime window][window] · [Count5][count].

## The finite-place integer and ideal

Fix a word \(u\), a finite place \(w\), \(\phi\in L.\mathrm{NuLat}(u)\), and a row vector \(F\) in the \(\widetilde M\) lattice at \(\mu(w)\) and its \(V_0\) subspace. The concrete clause `LocalQuadraticParts.adm2` supplies \(y\in K=D.\mathrm{what₂.LL}\) whose distinguished complex embedding is `perCol u (muAt w) (jN u φ) F`. Either \(y=0\) or
\[
 \operatorname{ord}_{w}(y)\ \ge\
 n_{u,w}=\left\lfloor\mathrm{ur}\bigl(D,w,\mathrm{sg}(u,w)\bigr)\right\rfloor,\qquad
 \mathrm{sg}(u,w)=\sum_{j=1}^{m}(\mathrm{gainD}_{j,w}+F_{j,w}-E_{u,j,w}).
\]
Here \(F_{j,w}\) denotes the scalar field `L.F j w`, distinct from the row vector. In the local ring this is membership in \(\mathfrak p_w^{\,n_{u,w}}\mathcal O_{K,w}\), with negative integer exponents interpreted as fractional ideals. Positive exponents impose divisibility, and negative exponents bound a denominator. The source does not assert that \(T_u^{a_t}\) divides a single rational integer. [Valuation and rounding][period] · [gain and support definitions][sg] · [integer exponent used by the bridge][sgrec].

There is also a literal natural-number divisibility statement in the path estimate. A common nonzero denominator bound \(D_0\) is divisible by each stabilizer order \(\gamma_{\pi,j}\) and \(\gamma_{\pi,P}\), with \(\gamma_{\pi,j_1}=1\). The expansion uses their inverses. Given integral row and column coefficients, the expansion identity, and entry estimates with exponents \(s_j\), the ultrametric inequality bounds the valuation by at least the requested \(s_{g,w}\) whenever \(s_{g,w}\le e_w\sum_j(s_j-v_\ell(D_0))\). These are hypotheses of the entry lemma. Its proof splits off the zero value, bounds the path sum in \(\mathbb C_\ell\), and transports the bound through the chosen embedding. [Expansion and stabilizers][stab] · [inverse denominator and path estimates][inv] · [valuation proof][jet].

## How the local bound and terminal height reach DIV

1. `val2AllAtRF` transports the period inequality along the tied column coordinates, using the cut condition and source lattice inclusion. `DivisionPackageFace.wordFacts` inserts that result into `linkDIV_L2R_face`. The proof of `divClausesR_of` glues the local inequalities on a shifted lattice to give the integral map into the common dual row lattice. Its next clause bounds the Archimedean height of the map. Its third clause uses the base slope bound, the level passage estimate, and `RecNums.divIneq`. These clauses require different inputs. [Valuation transport][transport] · [per-word assembly][word] · [coordinate theorem][face] · [three proof branches][clauses].
2. Write \(\mathrm{hu}=h_A+\sum_j(h_B(j)-h_X(j))\). The chain estimate separately bounds the norm of the terminal map `ch.PtL` by the terminal height and the step operators by their respective heights. The input `HtNums.t1` bounds the terminal height by \(-\sum_\tau n_\tau\log T_u+\sum_\tau(2\log c_\tau+\log\xi_\tau)+\mathrm{ev}\). On a top place \(n_\tau=\lambda_{1,\tau}-D_{0,\tau}\) and \(\lambda_{1,\tau}=a_\tau-(N-k)/2\). The proof bounds the defects on and off the top set, sums over places, and leaves \(-\sum_{t\in TT}a_t\log T_u\). This counting of terminal maps explains the coefficient. The local valuation budget above genuinely **does** sum over the \(m\) lifts. [Terminal map and step norms][chain] · [terminal hypotheses][hyp] · [per-place proof][step] · [resulting height and right-hand side][inputs].
3. `DivisionPackageFace.ofOpen` sets the numeric level to `((D.mem u).A.T)`, identifies the height and the finite-place correction, and supplies the comparison of the numeric right-hand side with `L.MAIN`. `linkDIVt_of_rowsF` chooses a common threshold and inserts the per-word inequalities, frame bound, and complementary estimates into `LinkDIV_at`. The seventh conjunct is exactly the upper bound on \(\mu_{CC}+h_u-\mathrm{Fo}\). `Mod.data_DIV` translates it into `Data.DIV`, and `linkCore` increases the common constant to be nonnegative. [Record construction][mk] · [right-hand-side transport][rhs] · [family assembly][family] · [actual conjunct][link] · [model conversion][div] · [linkCore][use].

## How Count5 obtains a large level

For each word, \(T_u\) is the natural prime `(D.mem u).A.T`. Its size is specified by
\[
 T_u^*=X_u\Gamma_u^{-2/(fk)},\qquad
 T_u^*\le T_u\le (1+1/(fk))T_u^* .
\]
The window is part of the concrete `D7` record at this stage. The record also relates \(T_u\) to a norm \(\pi\bar\pi=T_u\) with a specified congruence on \(\pi-1\). Existence of such a prime for every word is a separate construction from deriving the bounds for an already selected family. [Record window and congruence][window] · [rewriting the size ratio][size].

`count_at_of` uses the torus-pair bound to obtain the lower and upper estimates on \(\log T_u\). The lower estimate starts with the \(m\)-term average of \(\log(w_{j,\rho}v/\pi)\), adds \(m\log(g_0g_1)\), and subtracts a scale error plus \(2\log\Gamma_u/(fk)\). Using \(\log\Gamma_u/(fk)\le1\) and \(1\le L\le L_a\), the proof absorbs the last penalty into \((\max(C,0)+2)(L_a+m^2L_a/k)\). The upper bound is \(C'mL\). For variation across two words, the common \(\Gamma\) cancels, the two log windows are each of width at most one, and the Vandermonde estimate bounds the difference of \(\log X\) by \(C\log k\). The three conclusions have distinct uses downstream. [Torus and Vandermonde statements][torus] · [lower estimate][clow] · [upper estimate and variation][cvar].

`countF_fam` supplies the geometric data and the gamma bound to `countF_of`, given the family’s part-five theorem. `linkGLOBAL7_pk` obtains this theorem from the standard-lattice family result applied to its admissibility and volume inputs. There are proof bodies below that interface. `part_five_lower_at_scale` assumes the mass ratio and volume identities, the two-sided degree bound, section B, and the scale and row conditions. It derives the lower bound for \(\log X_u\) using dimension and weight estimates. The upper proof includes a factorial-product comparison, and the variation proof sums differences of logs of separated Vandermonde factors. `Mod.data_Count5` finally reindexes the actual lifts and embeddings as `Fin m` and `Fin f`. [Family count and thresholds][countfamily] · [direct call][countcall] · [family application][pack] · [explicit part-five assembly][explicit] · [lower proof][lower] · [upper proof][upper] · [variation proof][variation] · [model conversion][modelcount].

## The join with the companion read

`s_lower5` uses the **first** Count5 inequality, multiplied by \(A=\sum_t a_t\ge0\). After writing the DIV term as \(-A\log T_u\), it combines the lower quotient-slope inequality with the lower bound on \(\mu_M\) and the upper bound on \(E_e\). The \(\mathrm{Fo}\) terms cancel. The proof then averages over words with positive source-rank weights \(d(u)\), obtaining
\[
 \mathrm{Ga}+\mu_{CC}-K_{5}-\operatorname{wmean}_{d}(\mathrm{Lo5})\le s.
\]
`Ga_bound5` combines this with the companion’s upper bound on \(s-\mu_{CC}\) and uses `HHBound` to control the frame errors. The index \(j\) for \(m\) lifts, the word \(u\), and the top-place index \(t\) play three different roles. [Lower slope][slow] · [upper/lower join][join] · [pointwise excess bound][each].

**Transfer obligation.** For the proposed arithmetic instrument, a corresponding bound would require a common integral target, compatible word-dependent maps, control of their terminal heights, and a lower count for those same words’ levels in terms of the full lift family. The concrete cancellation above also needs the compatible quotient slopes and defects. The \(m\) window near \(\sqrt x\) is a further input to the final scale. This read supplies no such transfer theorem.

**Verification boundary.** The report follows the indicated proof bodies through the real row-package constructor, local path lemma, conditional terminal estimate, and explicit family count. Construction of every row package, each local expansion and terminal estimate for every theta-lift datum, the prime supply, and the complete literature-to-main dependency closure were outside this read. In particular `BridgeRowsF` explicitly requires the eventual package and `adm2`, and `HtNums.t1` is an input where the terminal estimate was read. Their role here establishes neither an unresolved gap in the archive nor a kernel certification. The companion’s link to the shared interface is best read at the pinned original’s `GlobalTheoremInputs.lean` lines 77–92. [Bridge assumptions][bridge] · [terminal input][hyp] · [pinned interface][link].

[period]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/Divisibility/LocalQuadraticParts.lean#L206-L221
[inputs]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LocalToGlobal/Divisibility/Inputs.lean#L188-L203
[window]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LocalRingCardinality/RhoDetPrimeEqMuTildeMulChiPow.lean#L142-L158
[count]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SizeWindowBrackets/QuotientSlopeBoundsWith.lean#L27-L32
[sg]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LocalRingCardinality/DataParams%E2%82%82.lean#L201-L234
[sgrec]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L386-L388
[stab]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LocalToGlobal/Divisibility/JetBounds/IsExpansion.lean#L161-L173
[inv]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LocalToGlobal/Divisibility/JetBounds/JetBoundsProofs/NormInvNatCastLeOfDvd.lean#L38-L89
[jet]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LocalToGlobal/Divisibility/JetBounds/JetBoundsProofs/ValuationOfEntryBounds.lean#L13-L31
[transport]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LocalToGlobal/GroupLattices/ServJointF.lean#L84-L102
[word]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L633-L641
[face]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LocalToGlobal/Divisibility/LinkDIVL2R3Col.lean#L19-L24
[clauses]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LocalToGlobal/Divisibility/ConstantGeTwentyEight.lean#L184-L247
[chain]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LocalToGlobal/Divisibility/ConstantGeTwentyEight.lean#L123-L155
[hyp]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LocalToGlobal/Divisibility/Inputs.lean#L284-L306
[step]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/BranchSandwichDivisors/BranchIsometryProofs/StepDiii.lean#L45-L92
[mk]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LocalToGlobal/Divisibility/RecBridgeMkF.lean#L28-L65
[rhs]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L261-L280
[family]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L656-L695
[link]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GlobalTheoremInputs.lean#L77-L95
[div]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L580-L591
[use]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GlobalSchurBounds/LossesSmallShares.lean#L169-L195
[size]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L55-L89
[torus]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GlobalSchurBounds/StandardLattice.lean#L524-L547
[clow]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L84-L124
[cvar]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L125-L142
[countfamily]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L144-L163
[pack]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GlobalSchurBounds/LossesSmallShares.lean#L468-L511
[explicit]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveExplicitHolds.lean#L9-L29
[lower]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LogWeightMinusLogBBound.lean#L180-L360
[upper]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LogFactorialProductDifference.lean#L62-L151
[variation]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LogVandermondeVariationGeneric.lean#L64-L154
[modelcount]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L641-L662
[slow]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean#L50-L66
[join]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean#L113-L160
[each]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean#L175-L197
[bridge]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L643-L655
[countcall]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1152-L1155
