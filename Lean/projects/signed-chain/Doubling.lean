import AtlasDirection
noncomputable section
namespace SignedCut.Scales.Sieve.Gram.Doubling
open SignedCut.Scales.Dilation

def fit (k : ℕ → ℝ) (a b c : ℝ) (i : ℕ) : ℝ :=
  (a + b*i)*k i + c*2^i

def loss (n : ℕ) (f u : ℕ → ℝ) := energy n (remVec f u)

def Best (n : ℕ) (f k u : ℕ → ℝ) :=
  (∃ a b c, u = fit k a b c) ∧
  ∀ a b c, loss n f u ≤ loss n f (fit k a b c)

theorem loss_nn (n : ℕ) (f u : ℕ → ℝ) : 0 ≤ loss n f u := by
  unfold loss energy dot
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem prefix_step (n : ℕ) (f k u v : ℕ → ℝ)
    (hu : Best n f k u) (hv : Best (n+1) f k v) :
    loss n f u + (f n-v n)^2 ≤ loss (n+1) f v := by
  obtain ⟨a,b,c,rfl⟩ := hv.1
  have h := hu.2 a b c
  unfold loss energy dot remVec at *
  rw [Finset.sum_range_succ, sq]
  exact add_le_add h le_rfl

theorem monotone_loss (f k : ℕ → ℝ) (u : ℕ → ℕ → ℝ)
    (hu : ∀ n, Best n f k (u n)) : Monotone (fun n => loss n f (u n)) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans
    (prefix_step n f k _ _ (hu n) (hu (n+1)))

theorem product_floor (f g k : ℕ → ℝ) (u v : ℕ → ℕ → ℝ)
    (hu : ∀ n, Best n f k (u n)) (hv : ∀ n, Best n g k (v n))
    {m n : ℕ} (hm : m ≤ n) :
    loss m f (u m) * loss m g (v m) ≤ loss n f (u n) * loss n g (v n) :=
  mul_le_mul (monotone_loss f k u hu hm) (monotone_loss g k v hv hm)
    (loss_nn _ _ _) (loss_nn _ _ _)

def margin (n : ℕ) (a p q : ℕ → ℝ) := energy n a / 8 - dot n p q

theorem persistent (a m : ℕ → ℝ) (p q : ℕ → ℕ → ℝ) (start : ℕ)
    (orthA : ∀ n ≥ start, dot n (remVec a (p n)) (q n) = 0)
    (orthM : ∀ n ≥ start, dot n (p n) (remVec m (q n)) = 0)
    (sign : ∀ n ≥ start, 0 ≤ margin n a (p n) (q n))
    (init : loss start a (p start)*loss start m (q start) ≤ (margin start a (p start) (q start))^2)
    (step : ∀ n ≥ start,
      loss (n+1) a (p (n+1))*loss (n+1) m (q (n+1)) - loss n a (p n)*loss n m (q n) ≤
        (margin (n+1) a (p (n+1)) (q (n+1)))^2 - (margin n a (p n) (q n))^2) :
    ∀ n ≥ start, dot n a m ≤ energy n a / 8 := by
  intro n hn
  apply test_budget n a m (p n) (q n) _ (orthA n hn) (orthM n hn)
    (sub_nonneg.mp (sign n hn))
  change loss n a (p n)*loss n m (q n) ≤ (margin n a (p n) (q n))^2
  induction n, hn using Nat.le_induction with
  | base => exact init
  | succ n hn ih => linarith only [ih, step n hn]

def pulse : ℕ → ℝ
  | 0 => -2
  | 1 => 5
  | 2 => -4
  | 3 => 1
  | _ => 0

theorem pulse_dot (n : ℕ) (f : ℕ → ℝ) :
    dot (4+n) pulse f = -2*f 0 + 5*f 1 - 4*f 2 + f 3 := by
  induction n with
  | zero => norm_num [dot, Finset.sum_range_succ, pulse]; ring
  | succ n ih =>
    unfold dot at *
    rw [← Nat.add_assoc, Finset.sum_range_succ, ih]
    have h : pulse (4+n) = 0 := by rw [Nat.add_comm]; rfl
    simp [h]

theorem invisible (n : ℕ) (a b c : ℝ) :
    dot (4+n) pulse (fit (fun _ => 1) a b c) = 0 := by
  rw [pulse_dot]
  norm_num [fit]
  ring
theorem countermodel (n : ℕ) :
    let z := fun _ : ℕ => (0:ℝ)
    let k := fun _ : ℕ => (1:ℝ)
    let neg := fun i => -pulse i
    Best (4+n) pulse k z ∧ Best (4+n) neg k z ∧
    dot (4+n) pulse neg ≤ energy (4+n) pulse / 8 ∧
    (margin (4+n) pulse z z)^2 < loss (4+n) pulse z * loss (4+n) neg z := by
  intro z k neg
  have hz : z = fit k 0 0 0 := by funext i; simp [z,fit]
  have h (s a b c : ℝ) :
      loss (4+n) (fun i => s*pulse i) z ≤ loss (4+n) (fun i => s*pulse i) (fit k a b c) := by
    let u := fit k a b c
    have he : loss (4+n) (fun i => s*pulse i) u =
        loss (4+n) (fun i => s*pulse i) z - 2*s*dot (4+n) pulse u + loss (4+n) u z := by
      unfold loss energy remVec dot
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [z]
      ring
    have ho : dot (4+n) pulse u = 0 := invisible n a b c
    rw [ho,mul_zero,sub_zero] at he
    exact he.symm ▸ le_add_of_nonneg_right (loss_nn _ _ _)
  refine ⟨⟨⟨0,0,0,hz⟩,fun a b c => ?_⟩,⟨⟨0,0,0,hz⟩,fun a b c => ?_⟩,?_,?_⟩
  · simpa using h 1 a b c
  · simpa [neg] using h (-1) a b c
  · unfold energy
    rw [pulse_dot,pulse_dot]
    norm_num [neg,pulse]
  · have hp : loss (4+n) pulse z = 46 := by
      have he : remVec pulse z = pulse := by funext i; simp [remVec,z]
      rw [loss,he,energy]
      rw [pulse_dot]
      norm_num [pulse]
    have hm : loss (4+n) neg z = loss (4+n) pulse z := by
      simp [loss,energy,dot,remVec,z,neg]
    have hzero : dot (4+n) z z = 0 := by simp [dot,z]
    rw [hm,hp,margin,hzero,energy,pulse_dot]
    norm_num [pulse]
end SignedCut.Scales.Sieve.Gram.Doubling

