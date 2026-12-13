import FVLT.ReferenceChoice

/-! Integer ticks of the combined oracle. b is the beta address and t the
outer displacement. The shared carrier speed d cancels. -/
namespace FVLT.Address
variable {N : ℕ}

def penHit (d t b s : ZMod N) : Prop := d*s-b = (d-t)*s

theorem pen_cancel (d t b s : ZMod N) : penHit d t b s ↔ t*s = b := by
  rw [penHit, sub_mul, sub_right_inj, eq_comm]

theorem opposite_clock (d t b s : ZMod N) :
    penHit d t b s ∧ penHit d (-t) b s ↔ penHit d t b s ∧ b+b = 0 := by
  rw [pen_cancel, pen_cancel, neg_mul, ← neg_eq_iff_add_eq_zero]
  exact and_congr_right fun e => by rw [e]

variable [NeZero N]

theorem pen_reachable (d t b : ZMod N) :
    (∃ s, penHit d t b s) ↔ t.val.gcd N ∣ b.val := by
  simpa only [pen_cancel, diagonal, sub_zero] using (reachable t 0 b)

theorem both_pens (d t b : ZMod N) :
    (∃ s, penHit d t b s ∧ penHit d (-t) b s) ↔
      t.val.gcd N ∣ b.val ∧ b+b = 0 := by
  simp only [opposite_clock, exists_and_right, pen_reachable]

theorem pen_family (d : ZMod N) (T : Set (ZMod N)) :
    (∀ t ∈ T, ∀ b, ∃ s, penHit d t b s) ↔
    ∀ t ∈ T, t.val.gcd N = 1 := by
  have h (t : ZMod N) : (∀ b, ∃ s, penHit d t b s) ↔ t.val.gcd N = 1 := by
    have e := ZMod.isUnit_iff_coprime t.val N
    rw [ZMod.natCast_zmod_val, Nat.coprime_iff_gcd_eq_one] at e
    rw [← e]
    simpa only [diagonal, pen_cancel, sub_zero] using all_offsets t 0
  simp only [h]

/-- The beta slider has denominator 240 turns. On an N-tooth wheel use
a 240*N grid, with displacement 240*t and beta address N*j. -/
theorem slider_hit (n t j : ℕ) [NeZero (240*n)] (d : ZMod (240*n)) :
    (∃ s, penHit d (↑(240*t : ℕ)) (↑(n*j : ℕ)) s) ↔ 240 * t.gcd n ∣ n*j := by
  rw [pen_reachable, ZMod.val_natCast, ZMod.val_natCast,
    ← Nat.gcd_rec, Nat.gcd_comm, Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _),
    Nat.gcd_mul_left]

theorem fixture_35 :
    meets (1 : ZMod 35) 5 1 26 ∧ meets (1 : ZMod 35) 5 2 17 ∧
    meets (1 : ZMod 35) 5 3 8 ∧ meets (1 : ZMod 35) 5 4 34 := by
  unfold meets
  decide

theorem fixture_8 (d : ZMod 16) :
    (∀ b, ∃ s, penHit d 3 b s) ∧
    (∃ s, penHit d 3 8 s ∧ penHit d (-3) 8 s) ∧
    ¬ (∃ s, penHit d 3 1 s ∧ penHit d (-3) 1 s) := by
  simp only [both_pens, pen_reachable]
  decide

theorem mixed_speeds_35 :
    addresses (1 : ZMod 35) {5,7} ∧ ¬ addresses (0 : ZMod 35) {5,7} := by
  simp only [family_gcd, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

end FVLT.Address
