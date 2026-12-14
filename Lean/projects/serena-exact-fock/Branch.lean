import Walker

namespace Serena.Walker
open FVLT.VernierPhoton

def scan (d t : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let a := scan d t n
    if a = 0 ∧ 2 ≤ n+1 ∧ d*(n+1) ∣ t then n+1 else a

theorem scan_spec (d t n : ℕ) :
    let p := scan d t n
    (p = 0 ∨ (2 ≤ p ∧ d*p ∣ t ∧ p ≤ n)) ∧
    ∀ r : ℕ, 2 ≤ r → d*r ∣ t → r ≤ n → p ≠ 0 ∧ p ≤ r := by
  induction n with
  | zero => exact ⟨Or.inl rfl, fun r hr _ h =>
      False.elim ((by decide : ¬ (2 : ℕ) ≤ 0) (Nat.le_trans hr h))⟩
  | succ n ih =>
    dsimp only at ih ⊢
    rw [scan]
    split
    · rename_i h
      refine ⟨Or.inr ⟨h.2.1,h.2.2,le_rfl⟩, ?_⟩
      intro r hr hd hle
      exact ⟨Nat.succ_ne_zero _, Nat.lt_of_not_ge (fun he => (ih.2 r hr hd he).1 h.1)⟩
    · rename_i h
      refine ⟨ih.1.imp_right (fun u => ⟨u.1,u.2.1,Nat.le_succ_of_le u.2.2⟩), ?_⟩
      intro r hr hd hle
      cases Nat.decLe r n with
      | isTrue he => exact ih.2 r hr hd he
      | isFalse he =>
        have eq : r = n+1 := Nat.le_antisymm hle (Nat.lt_of_not_ge he)
        subst r
        have hn : scan d t n ≠ 0 := fun z => h ⟨z,hr,hd⟩
        exact ⟨hn, Nat.le_succ_of_le (ih.1.resolve_left hn).2.2⟩

def firstPrime (d t : ℕ) : ℕ := scan d t (t/d)

theorem legal_least {d t : ℕ} (hd : 0 < d) (hlt : d < t) (hdv : d ∣ t) :
    let p := firstPrime d t
    p.Prime ∧ d < d*p ∧ d*p ∣ t ∧ ∀ r : ℕ, r.Prime → d*r ∣ t → p ≤ r := by
  let p := firstPrime d t
  have spec := scan_spec d t (t/d)
  have ht : 0 < t := Nat.lt_trans hd hlt
  have hq : 2 ≤ t/d := by
    have h := Nat.mul_div_cancel' hdv
    exact Nat.lt_of_not_ge (fun hs => Nat.not_le_of_gt hlt
      (Nat.le_trans (Nat.le_of_eq h.symm)
        (Nat.le_trans (Nat.mul_le_mul_left d hs) (Nat.le_of_eq (Nat.mul_one d)))))
  have nz : p ≠ 0 := (spec.2 (t/d) hq (dvd_of_eq (Nat.mul_div_cancel' hdv)) le_rfl).1
  obtain ⟨hp,hdiv,_⟩ := spec.1.resolve_left nz
  have least : ∀ r : ℕ, 2 ≤ r → d*r ∣ t → p ≤ r := by
    intro r hr hv
    exact (spec.2 r hr hv ((Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact Nat.le_of_dvd ht hv))).2
  refine ⟨?_, by simpa using Nat.mul_lt_mul_of_pos_left (show 1 < p from hp) hd,
    hdiv, fun r hr => least r hr.two_le⟩
  rw [Nat.prime_def_lt]
  refine ⟨hp, ?_⟩
  intro r hr hv
  have pos := Nat.pos_of_dvd_of_pos hv (show 0 < p from lt_of_lt_of_le (by decide : 0 < 2) hp)
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun h =>
    Nat.not_le_of_gt hr (least r h (dvd_trans (Nat.mul_dvd_mul_left d hv) hdiv)))) pos

theorem policy_square :
    firstPrime 120 720 = 2 ∧ firstPrime 240 720 = 3 ∧ firstPrime 720 720 = 0 := by decide

/-- Once at the target the walker stays there. Fuel gives a finite recursion. -/
def route (t d : ℕ) : ℕ → ℕ
  | 0 => d
  | n+1 => if d = t then d else route t (d * firstPrime d t) n

theorem reaches (t fuel d : ℕ) (hd : 0 < d) (hv : d ∣ t)
    (ht : 0 < t) (bound : t ≤ d + fuel) : route t d fuel = t := by
  induction fuel generalizing d with
  | zero => exact Nat.le_antisymm (Nat.le_of_dvd ht hv) bound
  | succ n ih =>
    rw [route]
    split
    · assumption
    · rename_i h
      have lt := Nat.lt_of_le_of_ne (Nat.le_of_dvd ht hv) h
      have step := legal_least hd lt hv
      exact ih _ (Nat.lt_trans hd step.2.1) step.2.2.1
        (Nat.le_trans bound (by
          rw [Nat.add_succ, ← Nat.succ_add]
          exact Nat.add_le_add_right step.2.1 n))

/-- The clock is supplied separately from the decision about which edge to take. -/
noncomputable def arrive (clock : Site → ℝ) (q k : ℕ) (s : ℝ) (viaTwo : Bool) : State :=
  if viaTwo then
    hop h26 (beat q k (clock a2)) (hop h02 (beat q k (clock a0)) (light a0 q k s))
  else
    hop h36 (beat q k (clock a3)) (hop h03 (beat q k (clock a0)) (light a0 q k s))

theorem no_endpoint_decoder (q k : ℕ) (s : ℝ) :
    ¬ ∃ decode : State → Bool, ∀ b, decode (arrive (fun _ => 1) q k s b) = b := by
  rintro ⟨decode,h⟩
  have eq : arrive (fun _ => 1) q k s true = arrive (fun _ => 1) q k s false :=
    square q k s
  have z := congrArg decode eq
  rw [h,h] at z
  contradiction

theorem one_bit_suffices (q k : ℕ) (s : ℝ) :
    Function.Injective (fun b : Bool => (arrive (fun _ => 1) q k s b, b)) := by
  intro a b h
  exact congrArg Prod.snd h

/-- Experimental alternative. Spend d ticks at the departing divisor d. -/
def dwell (d : Site) : ℝ := d.val.val

theorem elapsed (q k : ℕ) (s : ℝ) (b : Bool) :
    arrive dwell q k s b = light a6 q k (s + if b then 360 else 480) := by
  have h0 : dwell a0 = 120 := by norm_num [dwell, a0]
  have h2 : dwell a2 = 240 := by norm_num [dwell, a2]
  have h3 : dwell a3 = 360 := by norm_num [dwell, a3]
  cases b <;> simp only [arrive, Bool.false_eq_true, ite_false, ite_true, tick, h0, h2, h3,
    add_assoc] <;> norm_num

theorem phase_collision {q : ℕ} (hq : 0 < q) (k : ℕ) (s : ℝ) :
    phase a6 (arrive dwell q k s false) = phase a6 (arrive dwell q k s true) ↔
    q ∣ 120 * k := by
  rw [elapsed, elapsed, light_phase, light_phase]
  have h := relativePhase_shift_iff 0 (s+360) hq k 120
  norm_num at h ⊢
  rwa [show s + 480 = s + 360 + 120 by ring]

theorem tooth_test (s : ℝ) :
    phase a6 (arrive dwell 35 1 s false) ≠ phase a6 (arrive dwell 35 1 s true) ∧
    phase a6 (arrive dwell 35 7 s false) = phase a6 (arrive dwell 35 7 s true) := by
  exact ⟨fun h => (by decide : ¬ 35 ∣ 120 * 1)
    ((phase_collision (by decide : 0 < 35) 1 s).mp h),
    (phase_collision (by decide : 0 < 35) 7 s).mpr (by decide)⟩

#print axioms scan_spec
#print axioms firstPrime
#print axioms legal_least
#print axioms policy_square
#print axioms reaches
#print axioms no_endpoint_decoder
#print axioms one_bit_suffices
#print axioms elapsed
#print axioms phase_collision
#print axioms tooth_test
end Serena.Walker
