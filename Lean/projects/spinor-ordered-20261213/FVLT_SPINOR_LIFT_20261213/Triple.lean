import CofactorLift

/-! Transport across cofactor cells using a commuting prime step for each
active vertex. The target address can be a repeated prime square. -/
namespace FVLT.CofactorLift
open ClippedFaces720720 Windows Finset Matrix
local notation "μ" => ArithmeticFunction.moebius

def addFace (d u : Vertex) : Option Vertex :=
  if u.val &&& d.val = 0 then some (u + d) else none

def pull (f : Vertex → Option Vertex) : Mat Vertex :=
  Matrix.of fun i j => if f i = some j then 1 else 0

theorem pull_mul (f g : Vertex → Option Vertex) :
    pull f * pull g = pull (fun i => (f i).bind g) := by
  ext i j
  rw [Matrix.mul_apply]
  cases h : f i with
  | none => simp [pull,h]
  | some w =>
    rw [sum_eq_single w]
    · simp [pull,h]
    · intro k _ hk
      simp [pull,h, Ne.symm hk]
    · simp

theorem translate_comm (d : Vertex) (c : Color) :
    shift c * pull (addFace d) = pull (addFace d) * shift c := by
  have h : ∀ (v : Vertex) (a : Color) (u : Vertex),
      (crystalF a u).bind (addFace v) = (addFace v u).bind (crystalF a) := by decide +kernel
  change pull (crystalF c) * _ = _ * pull (crystalF c)
  rw [pull_mul, pull_mul]
  exact congrArg pull (funext (h d c))

theorem addFace_mul : ∀ d u v : Vertex, addFace d u = some v →
    divisor v = divisor u * divisor d := by decide +kernel

def carrier (X m : ℕ) : Mat Vertex :=
  ∑ d : Vertex, if active X m d then μ (divisor d) • pull (addFace d) else 0

theorem carrier_comm (X m : ℕ) (c : Color) :
    shift c * carrier X m = carrier X m * shift c := by
  unfold carrier
  rw [Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro d _
  split
  · rw [mul_smul_comm, smul_mul_assoc, translate_comm]
  · simp

theorem carrier_width {X n : ℕ} (hn : X / 2 < n ∧ n ≤ X) (m : ℕ) (u v : Vertex)
    (h : carrier X m u v ≠ 0) :
    n * divisor u < 2 * (m * divisor v) ∧ m * divisor v < 2 * (n * divisor u) := by
  have pos : ∀ i : Vertex, 0 < divisor i := by decide
  rw [carrier, Matrix.sum_apply] at h
  obtain ⟨d,_,hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at hd
  · rename_i ha
    have hdv : addFace d u = some v := by
      by_contra he
      apply hd
      simp only [Matrix.smul_apply, smul_eq_mul, pull, Matrix.of_apply, he, ↓reduceIte, mul_zero]
    rw [addFace_mul d u v hdv, Nat.mul_comm (divisor u), ← mul_assoc m,
        ← mul_assoc 2 (m * divisor d), ← mul_assoc 2 n]
    unfold active at ha
    constructor <;> apply Nat.mul_lt_mul_of_pos_right _ (pos u) <;> omega
  · exact False.elim (hd rfl)

private theorem div_antisym_layer : ∀ d k : Vertex,
    degree d = degree k → divisor d ∣ divisor k → k = d := by decide +kernel

theorem active_row {X m : ℕ} {d : Vertex} (ha : active X m d) :
    cut X m d 15 = 1 := by
  have diag : ∀ i : Vertex, mob i i = 1 := by
    unfold mob
    simp only [Matrix.of_apply]
    decide +kernel
  unfold cut
  rw [Matrix.mul_apply, sum_eq_single d]
  · rw [gate, Matrix.mul_diagonal, diag]
    simp [ha,zeta,top_dvd]
  · intro k _ hk
    rw [gate, Matrix.mul_diagonal]
    by_cases h : active X m k
    · have he : ¬ divisor d ∣ divisor k :=
        fun hd => hk (div_antisym_layer d k (active_same_degree ha h) hd)
      simp [mob,he]
    · simp [h]
  · simp

theorem pull_top (d : Vertex) (T : Mat Vertex) :
    (pull (addFace d) * T) 0 15 = T d 15 := by
  have h : ∀ v : Vertex, addFace v 0 = some v := by decide
  rw [Matrix.mul_apply]
  simp [pull,h]

theorem carrier_exact (X m : ℕ) (hp : m.Coprime 5005) :
    (carrier X m * signal X m) 0 15 = core X m := by
  rw [carrier, Finset.sum_mul, Matrix.sum_apply, core_entry X m hp, entry, Finset.mul_sum]
  apply sum_congr rfl
  intro d _
  split
  · rename_i ha
    rw [smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, pull_top, signal,
      Matrix.smul_apply, smul_eq_mul, active_row ha]
    ring
  · simp

theorem carrier_sum (X : ℕ) (S : Finset ℕ) (hp : ∀ m ∈ S, m.Coprime 5005) :
    (∑ m ∈ S, carrier X m * signal X m) 0 15 = ∑ m ∈ S, core X m := by
  rw [Matrix.sum_apply]
  exact sum_congr rfl fun m hm => carrier_exact X m (hp m hm)

theorem singleton_core {X m : ℕ} (h : X/2 < m ∧ m ≤ X) : core X m = μ m := by
  have h0 : divisor 0 = 1 := rfl
  have h1 : ∀ d : Vertex, d ≠ 0 → 5 ≤ divisor d := by decide
  rw [core, sum_eq_single 0]
  · simp [active,h0,h]
  · intro d _ hd
    have he : ¬ active X m d := by
      intro ha
      have := Nat.mul_le_mul_left m (h1 d hd)
      unfold active at ha
      omega
    simp [he]
  · simp

theorem non_scalar : carrier 720720 60013 0 2 = -1 ∧
    ¬ ∃ t : ℤ, carrier 720720 60013 = t • (1 : Mat Vertex) := by
  have h : carrier 720720 60013 0 2 = -1 := by
    rw [carrier, Matrix.sum_apply, sum_eq_single 2]
    · have ha : active 720720 60013 2 := by decide
      simp only [ha, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, divisor_moebius, pull,
        Matrix.of_apply]
      decide
    · intro d _ hd
      have he : ∀ v : Vertex, addFace v 0 = some v := by decide
      split
      · simp only [Matrix.smul_apply, smul_eq_mul, pull, Matrix.of_apply, he, Option.some.injEq,
          hd, ↓reduceIte, mul_zero]
      · rfl
    · simp
  refine ⟨h, ?_⟩
  rintro ⟨t,ht⟩
  rw [ht, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
  norm_num at h

/-- Concrete tensor-sector readout at X = 720720. The auxiliary row carries
the original weights. Reapplying the destination sign would destroy them. -/
theorem square_sink :
    720720 / 2 < (601:ℕ)^2 ∧ (601:ℕ)^2 ≤ 720720 ∧ μ (601^2) = 0 ∧
    Probes.coeff 601 (601^2) = 1 ∧
    (carrier 720720 60013 * signal 720720 60013) 0 15 = 2 := by
  have ht := Probes.silent_but_detected (by norm_num : Nat.Prime 601) (by decide : 2 ≤ 2)
  refine ⟨by decide, by decide, ht.1, ht.2, ?_⟩
  have hc : Nat.Coprime 60013 5005 := by decide
  rw [carrier_exact _ _ hc, core_entry _ _ hc,
    ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 60013), entry]
  simp_rw [divisor_moebius]
  decide +kernel

#print axioms translate_comm
#print axioms carrier_comm
#print axioms carrier_width
#print axioms active_row
#print axioms carrier_exact
#print axioms carrier_sum
#print axioms singleton_core
#print axioms non_scalar
#print axioms square_sink
end FVLT.CofactorLift
