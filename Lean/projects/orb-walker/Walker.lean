import FockCheck
import VernierPhoton

namespace Serena.Walker
open FVLT.FockCheck FVLT.VernierPhoton MvPolynomial
noncomputable section

/-- Sites are genuine positive divisors. The two internal modes retain full bin labels. -/
abbrev Site := {d : Fin 10801 // d.val ∣ 10800}
abbrev Label := Site × Fin 720720
abbrev State := Poly Label
def lo (d : Site) : Label := (d, 1)
def hi (d : Site) : Label := (d, 82081)

theorem distinct_modes (d : Site) : lo d ≠ hi d := by
  intro h
  exact (by decide : (1 : Fin 720720) ≠ 82081) (congrArg Prod.snd h)

theorem joint_labels :
    82081 % 720 = 1 ∧ 82081 % 1001 = 1000 ∧
    Nat.Coprime 82081 720720 ∧ 82081 ≠ 720720 - 1 := by decide

def emit (d : Site) (a b : ℂ) (f : State) : State :=
  C a * create (lo d) f + C b * create (hi d) f

def atSite (d : Site) (a b : ℂ) : State := emit d a b 1

theorem read_mode (d : Site) (a b : ℂ) (i : Label) :
    annihilate i (atSite d a b) =
      (if i = lo d then C a else 0) + (if i = hi d then C b else 0) := by
  classical
  simp [atSite, emit, create, annihilate, pderiv_X, Pi.single_apply, eq_comm]

theorem read_lo (d : Site) (a b : ℂ) :
    annihilate (lo d) (atSite d a b) = C a := by
  simp [read_mode, distinct_modes]

theorem read_hi (d : Site) (a b : ℂ) :
    annihilate (hi d) (atSite d a b) = C b := by
  simp [read_mode, (distinct_modes d).symm]

theorem particle_count (d : Site) (a b : ℂ) :
    ∑ i : Label, number i (atSite d a b) = atSite d a b := by
  classical
  simp [number, create, mul_add, Finset.sum_add_distrib,
    mul_ite, atSite, emit, annihilate, pderiv_X, Pi.single_apply, mul_comm]

/-- A prime cover in either direction. -/
def Edge (d e : Site) (p : ℕ) : Prop :=
  Nat.Prime p ∧ (e.val.val = d.val.val * p ∨ d.val.val = e.val.val * p)

def hop {d e : Site} {p : ℕ} (_h : Edge d e p) (z : ℂ) (f : State) : State :=
  create (lo e) (annihilate (lo d) f) + C z * create (hi e) (annihilate (hi d) f)

theorem move {d e : Site} {p : ℕ} (h : Edge d e p) (a b z : ℂ) :
    hop h z (atSite d a b) = atSite e a (z * b) := by
  unfold hop
  rw [read_lo, read_hi]
  simp [atSite, emit, create]
  ring

def light (d : Site) (q k : ℕ) (s : ℝ) : State :=
  atSite d ((vernierKet 0 q k 0).vec 0) ((vernierKet 0 q k 0).vec 0 * beat q k s)

def phase (d : Site) (f : State) : ℂ :=
  (annihilate (hi d) f).constantCoeff / (annihilate (lo d) f).constantCoeff

theorem light_phase (d : Site) (q k : ℕ) (s : ℝ) :
    phase d (light d q k s) = relativePhase (vernierKet 0 q k s) := by
  simp [phase, light, read_hi, read_lo, relativePhase_vernierKet,
    vernierKet_amplitude_ne_zero]

theorem light_ne_zero (d : Site) (q k : ℕ) (s : ℝ) : light d q k s ≠ 0 := by
  intro h
  have h' := congrArg (fun f : State => (annihilate (lo d) f).constantCoeff) h
  simp [light, read_lo, show annihilate (lo d) (0 : State) = 0 by simp [annihilate],
    vernierKet_amplitude_ne_zero] at h'

theorem tick {d e : Site} {p : ℕ} (h : Edge d e p) (q k : ℕ) (s t : ℝ) :
    hop h (beat q k t) (light d q k s) = light e q k (s+t) := by
  have add : beat q k (s+t) = beat q k s * beat q k t := by
    unfold beat
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold light
  rw [move, add, mul_comm (beat q k t), mul_assoc]

theorem tick_count {d e : Site} {p : ℕ} (h : Edge d e p) (q k : ℕ) (s t : ℝ) :
    let f := hop h (beat q k t) (light d q k s)
    f ≠ 0 ∧ (∑ i : Label, number i f) = f := by
  dsimp only
  rw [tick]
  exact ⟨light_ne_zero e q k (s+t), particle_count e _ _⟩

theorem other_site_empty (d e : Site) (hne : e ≠ d) (q k : ℕ) (s : ℝ)
    (j : Fin 720720) : annihilate (e,j) (light d q k s) = 0 := by
  simp [light, read_mode, lo, hi, hne]

theorem normalized (d : Site) (q k : ℕ) (s : ℝ) :
    let f := light d q k s
    ‖(annihilate (lo d) f).constantCoeff‖ ^ 2 +
    ‖(annihilate (hi d) f).constantCoeff‖ ^ 2 = 1 := by
  have h := (vernierKet 0 q k 0).normalized'
  rw [Fin.sum_univ_two] at h
  have he : (vernierKet 0 q k 0).vec 1 = (vernierKet 0 q k 0).vec 0 := by
    have r := relativePhase_vernierKet 0 q k 0
    simp [relativePhase, beat] at r
    exact (div_eq_one_iff_eq (vernierKet_amplitude_ne_zero 0 0 q k 0)).mp r
  rw [he] at h
  have hb : ‖beat q k s‖ = 1 := by
    unfold beat
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  simpa [light, read_lo, read_hi, norm_mul, hb] using h

def a0 : Site := ⟨120, by decide⟩
def a2 : Site := ⟨240, by decide⟩
def a3 : Site := ⟨360, by decide⟩
def a6 : Site := ⟨720, by decide⟩
theorem h02 : Edge a0 a2 2 := by unfold Edge; decide
theorem h26 : Edge a2 a6 3 := by unfold Edge; decide
theorem h03 : Edge a0 a3 3 := by unfold Edge; decide
theorem h36 : Edge a3 a6 2 := by unfold Edge; decide

theorem square (q k : ℕ) (s : ℝ) :
    hop h26 (beat q k 1) (hop h02 (beat q k 1) (light a0 q k s)) =
    hop h36 (beat q k 1) (hop h03 (beat q k 1) (light a0 q k s)) := by
  simp only [tick]

theorem return_test (d : Site) (k n : ℕ) :
    phase d (light d 35 k n) = 1 ↔ 35 ∣ n*k := by
  rw [light_phase, relativePhase_vernierKet, beat_nat_eq_one_iff (by decide : 0 < 35)]

theorem tick_seven (d : Site) :
    phase d (light d 35 1 7) ≠ 1 ∧ phase d (light d 35 5 7) = 1 := by
  have a := return_test d 1 7
  have b := return_test d 5 7
  norm_num at a b
  exact ⟨a,b⟩

#print axioms joint_labels
#print axioms tick_seven
#print axioms particle_count
#print axioms light_ne_zero
#print axioms light_phase
#print axioms move
#print axioms tick
#print axioms tick_count
#print axioms normalized
#print axioms other_site_empty
#print axioms square
#print axioms return_test
end
end Serena.Walker
