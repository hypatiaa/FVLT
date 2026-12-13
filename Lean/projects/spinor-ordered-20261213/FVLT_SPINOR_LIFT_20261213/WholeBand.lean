import Triple
import SquarefreeBandClip

/-! Exact identification with the existing coprime-six band, and no gain
when taking absolute values at the level of single cofactor carriers. -/
namespace FVLT.CofactorLift
open ClippedFaces720720 Windows Finset SquarefreeBandClip
local notation "μ" => ArithmeticFunction.moebius

private theorem wheel_squarefree : Squarefree 5005 := by
  change Squarefree (5 * (7 * (11 * 13)) : ℕ)
  simp only [Nat.squarefree_mul_iff]
  exact ⟨by decide, (by decide : Nat.Prime 5).squarefree, by decide,
    (by decide : Nat.Prime 7).squarefree, by decide,
    (by decide : Nat.Prime 11).squarefree, (by decide : Nat.Prime 13).squarefree⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem wheel_cover (d : ℕ) (hd : d ∣ 5005) : ∃ i : Vertex, divisor i = d := by
  have covered : ∀ x : Fin 5006, x.val ∣ 5005 → ∃ i : Vertex, divisor i = x.val := by
    decide +kernel
  exact covered ⟨d,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd

theorem clipped_entry (X m : ℕ) (hm : m.Coprime 6) :
    cut X m 0 15 = ∑ d ∈ clippedMultipliers X 5005 m, μ d := by
  rw [entry, ← sum_filter]
  refine sum_bij (fun v _ => divisor v) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v h
    have hv := (mem_filter.mp h).2
    unfold active at hv
    have hc : ∀ w : Vertex, (divisor w).Coprime 6 := by decide
    exact mem_clippedMultipliers.mpr ⟨divisor_dvd_wheel v, by decide,
      mem_band.mpr ⟨by omega, hv.2,Nat.coprime_mul_iff_left.mpr ⟨hm,hc v⟩⟩⟩
  · intro v _ u _ he
    have hi : ∀ a b : Vertex, divisor a = divisor b → a = b := by decide
    exact hi v u he
  · intro d hd
    obtain ⟨dd,_,hb⟩ := mem_clippedMultipliers.mp hd
    obtain ⟨v,rfl⟩ := wheel_cover d dd
    obtain ⟨ha,hb',_⟩ := mem_band.mp hb
    exact ⟨v, mem_filter.mpr ⟨mem_univ _,by unfold active; omega⟩,rfl⟩

/-- The common destination reads the original band at every natural cutoff.
No change of measure, sample selection, or altered Möbius sign. -/
theorem read_whole_band (X : ℕ) :
    (∑ m ∈ coreIndices X 5005, carrier X m * signal X m) 0 15 =
      ∑ n ∈ band X, μ n := by
  rw [Matrix.sum_apply, band_core_partition wheel_squarefree]
  apply sum_congr rfl
  intro m hm
  obtain ⟨h6,h5⟩ := Nat.coprime_mul_iff_right.mp (mem_filter.mp hm).2.2
  rw [carrier_exact X m h5, core_entry X m h5, clipped_entry X m h6]

theorem no_single_core_saving (X m : ℕ) (hm : m.Coprime 5005) :
    |(carrier X m * signal X m) 0 15| =
      ∑ v : Vertex, if active X m v then |μ (m * divisor v)| else 0 := by
  rw [carrier_exact X m hm, core, ← sum_filter, ← sum_filter]
  let S := univ.filter (active X m)
  by_cases h : S.Nonempty
  · obtain ⟨u,hu⟩ := h
    let a := μ m * (-1 : ℤ)^degree u
    have hc : ∀ v ∈ S, μ (m * divisor v) = a := by
      intro v hv
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (Nat.Coprime.coprime_dvd_right (divisor_dvd_wheel v) hm), divisor_moebius,
        active_same_degree (mem_filter.mp hv).2 (mem_filter.mp hu).2]
    calc
      _ = |∑ _v ∈ S, a| := congrArg (fun t : ℤ => |t|) (sum_congr rfl hc)
      _ = ∑ _v ∈ S, |a| := by simp [abs_mul]
      _ = _ := sum_congr rfl fun v hv => by rw [hc v hv]
  · change |∑ v ∈ S, μ (m * divisor v)| = ∑ v ∈ S, |μ (m * divisor v)|
    simp [not_nonempty_iff_eq_empty.mp h]

#print axioms clipped_entry
#print axioms read_whole_band
#print axioms no_single_core_saving
end FVLT.CofactorLift
