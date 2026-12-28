import FourierHelix
open FourierHelix
namespace Tick

theorem zero_iff (x : ℝ) :
    phase (-x) + 1 + phase x = 0 ↔ phase (3*x) = 1 ∧ phase x ≠ 1 := by
  have h : phase x ≠ 0 := Complex.exp_ne_zero _
  have h3 : phase (3*x) = phase x ^ 3 := by
    rw [show (3:ℝ)*x = x+x+x by ring, phase_add, phase_add]; ring
  rw [phase_neg,h3]
  constructor
  · intro e
    constructor
    · apply sub_eq_zero.mp
      calc
        _ = (phase x - 1) * phase x * ((phase x)⁻¹ + 1 + phase x) := by field_simp; ring
        _ = 0 := by rw [e]; ring
    · intro hx
      rw [hx] at e
      norm_num at e
  · rintro ⟨e,hn⟩
    apply (mul_eq_zero.mp (show (phase x - 1) * phase x * ((phase x)⁻¹ + 1 + phase x) = 0 from ?_)).resolve_left (mul_ne_zero (sub_ne_zero.mpr hn) h)
    calc
      _ = phase x ^ 3 - 1 := by field_simp; ring
      _ = 0 := by rw [e]; ring

theorem no_tick {Q : ℤ} (hq : 0 < Q) (h3 : ¬ (3 : ℤ) ∣ Q) (B s : ℤ) :
    let x : ℝ := B * (s : ℝ) / Q
    phase (-x) + 1 + phase x ≠ 0 := by
  dsimp only
  intro e
  obtain ⟨he,hn⟩ := (zero_iff _).mp e
  obtain ⟨k,hk⟩ := (phase_eq_one_iff _).mp he
  have hQ : (Q : ℝ) ≠ 0 := by positivity
  field_simp at hk
  have hz : 3 * (B*s) = 2*k*Q := by
    exact_mod_cast (show (3:ℝ) * (B*(s:ℝ)) = 2*k*Q by linarith)
  have hd : (3:ℤ) ∣ 2*k*Q := hz ▸ dvd_mul_right 3 (B*s)
  have hk3 : (3:ℤ) ∣ k := by
    rw [Int.dvd_iff_emod_eq_zero] at hd h3 ⊢
    rw [Int.mul_emod, Int.mul_emod 2 k] at hd
    have hm : Q % 3 = 1 ∨ Q % 3 = 2 := by omega
    rcases hm with h | h <;> rw [h] at hd <;> omega
  obtain ⟨n,rfl⟩ := hk3
  apply hn
  apply (phase_eq_one_iff _).mpr
  refine ⟨n, ?_⟩
  field_simp
  push_cast at hk
  linarith
end Tick
#print axioms Tick.no_tick
