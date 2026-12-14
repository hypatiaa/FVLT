import Mathlib.Data.Nat.Prime.Basic
namespace Serena.Arithmetic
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

#print axioms scan
#print axioms scan_spec
#print axioms firstPrime
#print axioms legal_least
#print axioms route
#print axioms policy_square
#print axioms reaches
end Serena.Arithmetic
