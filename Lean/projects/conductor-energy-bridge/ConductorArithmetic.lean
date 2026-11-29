import ConductorDefs

noncomputable section
namespace Ratioque.ConductorBridge
open Finset RHConnections.ArithmeticFourierInversion

/-- Common normalized Fourier coefficient at a frequency of conductor q. -/
def channel (B X q : ℕ) : ℝ :=
  ∑ a ∈ (Icc 1 X).filter (fun a => Nat.Coprime a B ∧ q ∣ a), M (X / a) / a

theorem channel_eq (B X q : ℕ) (hq : 0 < q) :
    channel B X q = if q ≤ X ∧ Nat.Coprime q B then S B (X/q) / q else 0 := by
  classical
  unfold channel
  split_ifs with active
  · let ks := (Ioc 0 (X/q)).filter (fun k => Nat.Coprime k B)
    have ix : (Icc 1 X).filter (fun a => Nat.Coprime a B ∧ q ∣ a) =
        ks.image (fun k => q*k) := by
      ext a
      constructor
      · intro ha
        obtain ⟨ha, hcop, k,rfl⟩ := mem_filter.mp ha
        have hak := mem_Icc.mp ha
        apply mem_image.mpr
        refine ⟨k,mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,(Nat.coprime_mul_iff_left.mp hcop).2⟩,rfl⟩
        · by_contra! hk
          simp [Nat.eq_zero_of_le_zero hk] at hak
        · exact (Nat.le_div_iff_mul_le hq).mpr (by simpa [Nat.mul_comm] using hak.2)
      · intro ha
        obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
        obtain ⟨hk,hc⟩ := mem_filter.mp hk
        obtain ⟨hp,hle⟩ := mem_Ioc.mp hk
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hq hp, by
          simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hq).mp hle⟩,
          Nat.coprime_mul_iff_left.mpr ⟨active.2,hc⟩, dvd_mul_right q k⟩
    rw [ix, sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hq h), S_from_M, sum_div]
    unfold ks
    rw [sum_filter]
    apply sum_congr rfl
    intro k hk
    rw [g_apply, Nat.div_div_eq_div_mul, Nat.cast_mul]
    split_ifs <;> simp [div_eq_mul_inv, mul_comm, mul_assoc]
  · apply sum_eq_zero
    intro a ha
    obtain ⟨ha,hcop,hd⟩ := mem_filter.mp ha
    have hax := mem_Icc.mp ha
    exact (active ⟨(Nat.le_of_dvd hax.1 hd).trans hax.2, hcop.of_dvd_left hd⟩).elim

end Ratioque.ConductorBridge
end
