import FVLT.Container
import Mathlib.Data.Nat.GCD.BigOperators

/-! Phase equality in a discrete container. Time is taken modulo N. -/
namespace FVLT.Address
variable {N : ℕ}

def meets (d k a s : ZMod N) : Prop := d*s = a + k*s

def addresses (d : ZMod N) (K : Set (ZMod N)) : Prop :=
  ∀ k ∈ K, ∀ a, ∃ s, meets d k a s

theorem diagonal (d k a s : ZMod N) :
    meets d k a s ↔ (d-k)*s = a := by
  rw [meets, sub_mul, sub_eq_iff_eq_add]

variable [NeZero N]

theorem reachable (d k a : ZMod N) :
    (∃ s, meets d k a s) ↔ (d-k).val.gcd N ∣ a.val := by
  simp only [diagonal]
  constructor
  · rintro ⟨s,rfl⟩
    rw [ZMod.val_mul, Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  · rintro ⟨b,hb⟩
    refine ⟨(d-k)⁻¹ * b, ?_⟩
    rw [← mul_assoc, ZMod.mul_inv_eq_gcd, ← Nat.cast_mul, ← hb, ZMod.natCast_zmod_val]

omit [NeZero N] in
theorem solve {d k : ZMod N} (h : IsUnit (d-k)) (a s : ZMod N) :
    meets d k a s ↔ s = (d-k)⁻¹*a := by
  rw [diagonal]
  have e : (d-k)*((d-k)⁻¹*a) = a := by rw [← mul_assoc, ZMod.mul_inv_of_unit _ h, one_mul]
  exact ⟨fun hs => h.mul_left_cancel (hs.trans e.symm), fun hs => hs.symm ▸ e⟩

omit [NeZero N] in
theorem all_offsets (d k : ZMod N) :
    (∀ a, ∃ s, meets d k a s) ↔ IsUnit (d-k) := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := h 1
    have e := (diagonal _ _ _ _).mp hs
    exact ⟨⟨d-k,s,e,(mul_comm _ _).trans e⟩, rfl⟩
  · exact fun h a => ⟨_, (solve h a _).mpr rfl⟩

omit [NeZero N] in
theorem family_units (d : ZMod N) (K : Set (ZMod N)) :
    addresses d K ↔ ∀ k ∈ K, IsUnit (d-k) := by
  simp only [addresses, all_offsets]

theorem family_gcd (d : ZMod N) (K : Set (ZMod N)) :
    addresses d K ↔ ∀ k ∈ K, (d-k).val.gcd N = 1 := by
  rw [family_units]
  simp only [← Nat.coprime_iff_gcd_eq_one, ← ZMod.isUnit_iff_coprime,
    ZMod.natCast_zmod_val]

omit [NeZero N] in
theorem unique_address {d : ZMod N} {K : Set (ZMod N)} (h : addresses d K)
    {k : ZMod N} (hk : k ∈ K) (a : ZMod N) : ∃! s, meets d k a s := by
  simp only [solve ((family_units _ _).mp h k hk)]
  exact ⟨_, rfl, fun _ he => he⟩

theorem relative_cycles (d k : ZMod N) :
    FVLT.Container.cycles N (d-k).val = (d-k).val.gcd N ∧
    FVLT.Container.period N (d-k).val = N / (d-k).val.gcd N := by
  rw [FVLT.Container.cycles_formula (NeZero.pos N), FVLT.Container.period_formula (NeZero.pos N),
    Nat.gcd_comm]
  exact ⟨rfl,rfl⟩

omit [NeZero N] in
theorem common_clock {ι : Type*} {d : ZMod N} (k a : ι → ZMod N)
    (h : addresses d (Set.range k)) :
    (∃ s, ∀ i, meets d (k i) (a i) s) ↔
    ∀ i j, (d-k i)⁻¹*a i = (d-k j)⁻¹*a j := by
  have hu (i : ι) := (family_units _ _).mp h (k i) (Set.mem_range_self i)
  simp only [solve (hu _)]
  constructor
  · rintro ⟨s,hs⟩ i j
    exact (hs i).symm.trans (hs j)
  · intro he
    by_cases hi : Nonempty ι
    · exact ⟨_, he (Classical.choice hi)⟩
    · exact ⟨0,fun i => (hi ⟨i⟩).elim⟩

end FVLT.Address
