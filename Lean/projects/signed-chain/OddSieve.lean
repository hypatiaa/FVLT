import PrimeDilation
noncomputable section
namespace SignedCut.Scales.Sieve
open RHConnections.ArithmeticFourierInversion RHConnections.ArithmeticFourierShortBlocks
open SignedCut.Scales.Dilation

def mass (s : Finset ℕ) := ∑ n ∈ s, coeff 1 n
def miss (p : ℕ) (s : Finset ℕ) := s.filter fun n => ¬ p ∣ n
def down (p : ℕ) (s : Finset ℕ) := (s.filter fun n => p ∣ n).image (· / p)

theorem split_prime {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    mass s = mass (miss p s) + (mass (down p s) / p - mass (miss p (down p s))) := by
  have e : mass (s.filter fun n => p ∣ n) = ∑ m ∈ down p s, coeff 1 (p*m) := by
    unfold mass down
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun i hi => by rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2]
    · intro a ha b hb eq
      change a / p = b / p at eq
      exact (Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2).symm.trans
        ((congrArg (p * ·) eq).trans (Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2))
  have parts (t : Finset ℕ) :
      mass (t.filter fun n => p ∣ n) + mass (miss p t) = mass t :=
    Finset.sum_filter_add_sum_filter_not t (fun n => p ∣ n) _
  simp_rw [factor hp] at e
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.mul_sum] at e
  change _ = mass _ - c p * mass _ at e
  rw [c] at e
  rw [div_eq_mul_inv]
  linarith [parts s,parts (down p s)]

def rest (ps : List ℕ) : Finset ℕ → Finset ℕ :=
  List.rec (motive := fun _ => Finset ℕ → Finset ℕ) id
    (fun p _ f s => f (miss p s)) ps

def lower (ps : List ℕ) : Finset ℕ → ℝ :=
  List.rec (motive := fun _ => Finset ℕ → ℝ) (fun _ => 0)
    (fun p _ f s => mass (down p s) / p - mass (miss p (down p s)) + f (miss p s)) ps

theorem decomposition (ps : List ℕ) (h : ∀ p ∈ ps, Nat.Prime p) (s : Finset ℕ) :
    mass s = lower ps s + mass (rest ps s) := by
  induction ps generalizing s with
  | nil => simp [lower, rest]
  | cons p ps ih =>
    rw [split_prime (h p (by simp)) s, ih (fun q hq => h q (by simp [hq])) (miss p s)]
    simp only [lower,rest]
    ring

theorem survives (ps : List ℕ) (s : Finset ℕ) (n : ℕ) :
    n ∈ rest ps s ↔ n ∈ s ∧ ∀ p ∈ ps, ¬p ∣ n := by
  induction ps generalizing s with
  | nil => simp [rest]
  | cons p ps ih =>
    change n ∈ rest ps (miss p s) ↔ _
    rw [ih]
    simp [miss,and_assoc]

theorem prime_rest (ps : List ℕ) (s : Finset ℕ) (X : ℕ)
    (range' : ∀ n ∈ s, 1 < n ∧ n ≤ X)
    (cover : ∀ p : ℕ, p.Prime → p^2 ≤ X → p ∈ ps)
    (n : ℕ) (hn : n ∈ rest ps s) : n.Prime := by
  obtain ⟨mem,avoid⟩ := (survives ps s n).mp hn
  obtain ⟨lt,le⟩ := range' n mem
  by_contra bad
  exact avoid n.minFac (cover _ (Nat.minFac_prime (by omega))
    ((Nat.minFac_sq_le_self (by omega) bad).trans le)) (Nat.minFac_dvd n)

def oddSet (x h : ℕ) := miss 2 (Finset.Ioc x (x+h))
theorem odd_eq (x h : ℕ) :
    inc (S 1) x h - inc (E 2) x h = mass (oddSet x h) := by
  unfold inc S E mass oddSet miss
  rw [← Finset.sum_Ioc_consecutive (f := fun n => (g 1 * muR) n) (Nat.zero_le x) (Nat.le_add_right x h),
      ← Finset.sum_Ioc_consecutive (f := fun n => if 2 ∣ n then coeff 1 n else 0)
        (Nat.zero_le x) (Nat.le_add_right x h)]
  rw [add_sub_cancel_left,add_sub_cancel_left,← Finset.sum_filter]
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm (G := ℝ)]; exact (Finset.sum_filter_add_sum_filter_not (Finset.Ioc x (x+h)) (fun n => 2 ∣ n) (fun n => coeff 1 n)).symm)
end SignedCut.Scales.Sieve
