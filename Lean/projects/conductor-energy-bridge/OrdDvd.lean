import ConductorDefs

namespace Ratioque.ConductorBridge

/-- A frequency is killed by a divisor `a` exactly on multiples of its complementary divisor. -/
theorem ordZ_dvd_iff (L k a : ℕ) (hL : 0 < L) (ha : a ∣ L) :
    ordZ L k ∣ a ↔ L / a ∣ k := by
  have hd : L / a ∣ L := Nat.div_dvd_of_dvd ha
  calc
    ordZ L k ∣ a ↔ L / k.gcd L ∣ L / (L / a) := by
      rw [Nat.div_div_self ha hL.ne']
      rfl
    _ ↔ L / a ∣ k.gcd L := Nat.div_dvd_div_iff_left hL (Nat.gcd_dvd_right _ _) hd
    _ ↔ L / a ∣ k := ⟨fun h => h.trans (Nat.gcd_dvd_left _ _), fun h => Nat.dvd_gcd h hd⟩

end Ratioque.ConductorBridge
