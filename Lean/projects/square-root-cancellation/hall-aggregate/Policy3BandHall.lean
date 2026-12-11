import CrystalBridge
import EndpointSurplusBound
import OverlappingHallCuts

/-! Hall cut bounds for the actual coprime-six Möbius shell graph. -/

namespace FVLT.Policy3BandHall

open Finset Filter Asymptotics
open scoped Topology
open Ratioque.CrystalBridge

local notation "μ" => ArithmeticFunction.moebius

def activeBand (X : ℕ) : Finset ℕ :=
  (Ioc (X / 2) X).filter (fun q => q.Coprime 6 ∧ μ q ≠ 0)

def prefixOffset (X : ℕ) : ℕ :=
  ((Icc 1 (X / 2)).filter (fun q => q.Coprime 6 ∧ μ q ≠ 0)).card % 2

def band (X : ℕ) : List ℕ := (activeBand X).sort (· ≤ ·)

def pairs : List ℕ → List (ℕ × ℕ)
  | q :: r :: rest => (q, r) :: pairs rest
  | _ => []

def remainder : List ℕ → List ℕ
  | _ :: _ :: rest => remainder rest
  | rest => rest

def signedSum (qs : List ℕ) : ℤ := (qs.map μ).sum

def ofSign (qs : List ℕ) (sign : ℤ) : List (ℕ × ℕ) :=
  (pairs qs).filter fun p => decide (μ p.1 = sign ∧ μ p.2 = sign)

def positives (X : ℕ) := ofSign ((band X).drop (prefixOffset X)) 1
def negatives (X : ℕ) := ofSign ((band X).drop (prefixOffset X)) (-1)

def boundary (X : ℕ) : ℤ :=
  signedSum ((band X).take (prefixOffset X)) +
    signedSum (remainder ((band X).drop (prefixOffset X)))

private theorem sum_eq_shell_counts (qs : List ℕ)
    (h : ∀ q ∈ qs, μ q = 1 ∨ μ q = -1) :
    signedSum qs = 2 * (((ofSign qs 1).length : ℤ) - (ofSign qs (-1)).length) +
      signedSum (remainder qs) := by
  match qs with
  | [] => rfl
  | q :: [] => simp [signedSum, ofSign, pairs, remainder]
  | q :: r :: rest =>
    have hrest := sum_eq_shell_counts rest (fun n hn => h n (by simp [hn]))
    rcases h q (by simp) with hq | hq <;> rcases h r (by simp) with hr | hr <;>
      simp [signedSum, ofSign, pairs, remainder, hq, hr] at hrest ⊢ <;> omega

private theorem abs_signedSum_le_length (qs : List ℕ)
    (h : ∀ q ∈ qs, μ q = 1 ∨ μ q = -1) : |signedSum qs| ≤ qs.length := by
  induction qs with
  | nil => simp [signedSum]
  | cons q qs ih =>
    have hq : |μ q| = 1 := by rcases h q (by simp) with hh | hh <;> simp [hh]
    have hqs := ih (fun n hn => h n (by simp [hn]))
    have htri := abs_add_le (μ q) (signedSum qs)
    simp only [signedSum, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at *
    omega

private theorem remainder_length (qs : List ℕ) : (remainder qs).length ≤ 1 := by
  match qs with
  | [] => decide
  | _ :: [] => simp [remainder]
  | _ :: _ :: rest => exact remainder_length rest

private theorem mem_of_mem_remainder {q : ℕ} (qs : List ℕ) :
    q ∈ remainder qs → q ∈ qs := by
  match qs with
  | [] => simp [remainder]
  | _ :: [] => exact id
  | _ :: _ :: rest => intro h; simp [mem_of_mem_remainder rest h]

private theorem band_sign (X q : ℕ) (hq : q ∈ band X) : μ q = 1 ∨ μ q = -1 := by
  apply ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
  exact (mem_filter.mp ((mem_sort _).mp hq)).2.2

theorem boundary_abs_le_two (X : ℕ) : |boundary X| ≤ 2 := by
  have ho : prefixOffset X ≤ 1 := by unfold prefixOffset; omega
  have htake := abs_signedSum_le_length ((band X).take (prefixOffset X))
    (fun q hq => band_sign X q (List.mem_of_mem_take hq))
  have hrem := abs_signedSum_le_length (remainder ((band X).drop (prefixOffset X)))
    (fun q hq => band_sign X q (List.mem_of_mem_drop (mem_of_mem_remainder _ hq)))
  have hlen := remainder_length ((band X).drop (prefixOffset X))
  have htakeLen : ((band X).take (prefixOffset X)).length ≤ 1 := by
    simp only [List.length_take]; exact (Nat.min_le_left _ _).trans ho
  unfold boundary
  have habs := abs_add_le (signedSum ((band X).take (prefixOffset X)))
    (signedSum (remainder ((band X).drop (prefixOffset X))))
  omega

theorem bandSum_eq_signed_shells (X : ℕ) : EndpointSurplusBound.bandSum X =
    2 * (((positives X).length : ℤ) - (negatives X).length) + boundary X := by
  have hsum : EndpointSurplusBound.bandSum X = signedSum (band X) := by
    have hl (s : Finset ℕ) : signedSum (s.sort (· ≤ ·)) = ∑ q ∈ s, μ q := by
      change (Multiset.map μ (↑(s.sort (· ≤ ·)) : Multiset ℕ)).sum = _
      change (Multiset.map μ (↑(s.sort (· ≤ ·)) : Multiset ℕ)).sum = (s.val.map μ).sum
      simp
    rw [band, hl, activeBand, sum_filter]
    apply sum_congr rfl
    intro q _
    by_cases hc : q.Coprime 6 <;> by_cases hm : μ q = 0 <;>
      simp [EndpointSurplusBound.bandTerm, hc, hm]
  have hsplit : signedSum (band X) =
      signedSum ((band X).take (prefixOffset X)) + signedSum ((band X).drop (prefixOffset X)) := by
    conv_lhs => rw [← List.take_append_drop (prefixOffset X) (band X)]
    simp [signedSum]
  rw [hsum, hsplit, sum_eq_shell_counts _ (fun q hq => band_sign X q (List.mem_of_mem_drop hq))]
  unfold positives negatives boundary
  omega

def rank (p : ℕ × ℕ) : ℕ := p.1.primeFactorsList.length + p.2.primeFactorsList.length -
  2 * (p.1.gcd p.2).primeFactorsList.length

def near (X a b : ℕ) : Prop :=
  let num := X * 1151 ^ 2
  let den := 1000000
  (((max a b - min a b) * den - num) ^ 2) ≤ 4 * min a b * den * num

def policy3 (X : ℕ) (p n : ℕ × ℕ) : Prop :=
  let i := rank p
  let j := rank n
  (i = j ∨ (i = 4 ∧ (j = 2 ∨ j = 6)) ∨
    (i = 8 ∧ (j = 6 ∨ j = 10)) ∨ (i = 10 ∧ j = 8)) ∧ near X (p.1 * p.2) (n.1 * n.2)

noncomputable def positiveNeighbors (X : ℕ) (p : Fin (positives X).length) :
    Finset (Fin (negatives X).length) := by
  classical exact univ.filter (fun n => policy3 X ((positives X).get p) ((negatives X).get n))

noncomputable def negativeNeighbors (X : ℕ) (n : Fin (negatives X).length) :
    Finset (Fin (positives X).length) := by
  classical exact univ.filter (fun p => policy3 X ((positives X).get p) ((negatives X).get n))

theorem mem_negativeNeighbors_iff {X : ℕ}
    {p : Fin (positives X).length} {n : Fin (negatives X).length} :
    p ∈ negativeNeighbors X n ↔ n ∈ positiveNeighbors X p := by
  simp [negativeNeighbors, positiveNeighbors]

/-- The same overlap accounting applies to either orientation of the band graph. -/
theorem aggregate_cut_eq {ι δ α : Type*} [DecidableEq δ] [DecidableEq α]
    (J : Finset ι) (A : ι → Finset δ) (outside : Finset δ)
    (neighbor : δ → Finset α)
    (hA : (J : Set ι).PairwiseDisjoint A) (hO : Disjoint outside (J.biUnion A)) :
    ((outside ∪ J.biUnion A).card : ℤ) -
        (((outside ∪ J.biUnion A).biUnion neighbor).card : ℤ) =
      outside.card - ((outside.biUnion neighbor \ J.biUnion
        (fun i => (A i).biUnion neighbor)).card : ℤ) +
      ((∑ i ∈ J, ((A i).card : ℤ)) -
        ((J.biUnion fun i => (A i).biUnion neighbor).card : ℤ)) := by
  rw [OverlappingHallCuts.graphCutDeficit_eq J A outside neighbor hA hO,
    OverlappingHallCuts.cutDeficit_eq_exclusive_outside]

def HallCap (X k : ℕ) : Prop :=
  (∀ Q : Finset (Fin (positives X).length), Q.card ≤ (Q.biUnion (positiveNeighbors X)).card + k) ∧
  (∀ Q : Finset (Fin (negatives X).length), Q.card ≤ (Q.biUnion (negativeNeighbors X)).card + k)

theorem assignments_of_cap {X k : ℕ} (h : HallCap X k) :
    (∃ f : Fin (positives X).length → Fin (negatives X).length ⊕ Fin k,
      Function.Injective f ∧ ∀ p, f p ∈ (positiveNeighbors X p).disjSum (univ : Finset (Fin k))) ∧
    (∃ f : Fin (negatives X).length → Fin (positives X).length ⊕ Fin k,
      Function.Injective f ∧ ∀ n, f n ∈ (negativeNeighbors X n).disjSum (univ : Finset (Fin k))) :=
  ⟨(OverlappingHallCuts.all_cut_caps_iff_assignment _ _).mp h.1,
    (OverlappingHallCuts.all_cut_caps_iff_assignment _ _).mp h.2⟩

theorem abs_bandSum_le_of_cap {X k : ℕ} (h : HallCap X k) :
    |EndpointSurplusBound.bandSum X| ≤ 2 * (k : ℤ) + 2 := by
  have hp := (h.1 univ).trans (Nat.add_le_add_right (card_le_univ _) k)
  have hn := (h.2 univ).trans (Nat.add_le_add_right (card_le_univ _) k)
  simp only [card_univ, Fintype.card_fin] at hp hn
  rw [bandSum_eq_signed_shells, abs_le]
  have hb := abs_le.mp (boundary_abs_le_two X)
  omega

/-- Only this quantitative Hall estimate remains to be supplied. -/
def UniformHallCap : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
    ∃ k : ℕ, HallCap X k ∧ (k : ℝ) ≤ C * (X : ℝ) ^ ((1 / 2 : ℝ) + ε)

theorem bandCancellation_of_uniformHallCap (h : UniformHallCap) :
    EndpointSurplusBound.BandCancellation := by
  intro ε hε
  obtain ⟨C, hC, hX⟩ := h ε hε
  refine ⟨2 * C + 2, by positivity, fun X hx => ?_⟩
  obtain ⟨k, hk, hkp⟩ := hX X hx
  have hr : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hone : (1 : ℝ) ≤ (X : ℝ) ^ ((1 / 2 : ℝ) + ε) :=
    Real.one_le_rpow hr (by positivity)
  have hband : |(EndpointSurplusBound.bandSum X : ℝ)| ≤ 2 * (k : ℝ) + 2 := by
    exact_mod_cast abs_bandSum_le_of_cap hk
  calc
    _ ≤ 2 * (k : ℝ) + 2 := hband
    _ ≤ (2 * C + 2) * (X : ℝ) ^ ((1 / 2 : ℝ) + ε) := by linarith

theorem V_eq_realBandSum (x : ℝ) : V x = (EndpointSurplusBound.realBandSum x : ℂ) := by
  have hchr (m : ZMod 1) : (1 : DirichletCharacter ℂ 1) m = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton m)
  unfold V twistedV twistedCoeff EndpointSurplusBound.realBandSum
  push_cast
  simp [hchr, sum_filter, EndpointSurplusBound.bandTerm]

theorem vCancellation_of_uniformHallCap (h : UniformHallCap) : VCancellation := by
  intro ε hε
  obtain ⟨C, _, hC⟩ := (EndpointSurplusBound.realBandCancellation_iff_bandCancellation.mpr
    (bandCancellation_of_uniformHallCap h)) ε hε
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  change ‖V x‖ ≤ C * ‖x ^ ((1 / 2 : ℝ) + ε)‖
  rw [V_eq_realBandSum]
  simpa [Complex.norm_intCast, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    using hC x hx

theorem riemannHypothesis_of_uniformHallCap (h : UniformHallCap) : RiemannHypothesis :=
  riemannHypothesis_of_V_cancellation (vCancellation_of_uniformHallCap h)

#print axioms boundary_abs_le_two
#print axioms bandSum_eq_signed_shells
#print axioms mem_negativeNeighbors_iff
#print axioms aggregate_cut_eq
#print axioms assignments_of_cap
#print axioms abs_bandSum_le_of_cap
#print axioms bandCancellation_of_uniformHallCap
#print axioms vCancellation_of_uniformHallCap
#print axioms riemannHypothesis_of_uniformHallCap

end FVLT.Policy3BandHall
