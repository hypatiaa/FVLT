import RealValuedLattice

/-! The three exponent axes for 900 and one freely translated real coordinate.
Only the lattice interfaces are used. -/
noncomputable section
open ArithmeticProofFramework Filter
open scoped Topology
namespace Shift900

abbrev Room := Fin 3 × Fin 3 × Fin 3

def label (x : Room) : ℕ := 2^x.1.val * 3^x.2.1.val * 5^x.2.2.val

theorem labels : ∀ x y : Room, x ≤ y ↔ label x ∣ label y := by decide +kernel
theorem onto : ∀ d : Fin 901, d.val ∣ 900 ↔ ∃ x : Room, label x = d.val := by
  set_option maxRecDepth 10000 in
    set_option maxHeartbeats 6000000 in
      decide +kernel

def v (x : Room) := Real.log (label x)
lemma pos (x : Room) : 0 < label x := by unfold label; positivity
lemma strict_v : StrictMono v := by
  intro x y h
  have ne : label x ≠ label y := by
    intro e
    exact h.not_ge ((labels y x).mpr (by rw [e]))
  exact Real.log_lt_log (by exact_mod_cast pos x)
    (by exact_mod_cast (Nat.le_of_dvd (pos y) ((labels x y).mp h.le)).lt_of_ne ne)
lemma lattice_v (x y : Room) : v (x ⊔ y) + v (x ⊓ y) = v x + v y := by
  have hm : ∀ a b : Room, label (a ⊔ b) * label (a ⊓ b) = label a * label b := by decide +kernel
  have hp (a : Room) : (label a : ℝ) ≠ 0 := by exact_mod_cast (pos a).ne'
  unfold v
  rw [← Real.log_mul (hp _) (hp _), ← Real.log_mul (hp _) (hp _),
    ← Nat.cast_mul, hm, Nat.cast_mul]
lemma vbot : v ⊥ = 0 := by
  rw [v, show label ⊥ = 1 by decide +kernel, Nat.cast_one, Real.log_one]

lemma stable {L : Type} [PartialOrder L] [Finite L] (a : ℕ → L) (ha : Monotone a) :
    ∃ k, (∀ n, a n ≤ a k) ∧ ∀ᶠ n in atTop, a n = a k := by
  obtain ⟨k,h⟩ := WellFoundedGT.monotone_chain_condition (⟨a,ha⟩ : ℕ →o L)
  change ∀ m, k ≤ m → a k = a m at h
  refine ⟨k,fun n => ?_, (eventually_ge_atTop k).mono fun n hn => (h n hn).symm⟩
  rcases le_total n k with hn|hn
  · exact ha hn
  · exact (h n hn).ge

@[instance_reducible] def bounded : CompleteRankLattice Room where
  val := v
  strict := strict_v
  val_sup_add_val_inf := lattice_v
  val_bot := vbot
  up a ha _ := by
    obtain ⟨k,h,e⟩ := stable a ha
    exact ⟨a k,h,tendsto_const_nhds.congr' (e.mono fun _ he => congrArg v he.symm)⟩
  down a ha _ := by
    obtain ⟨k,h,e⟩ := stable (L := Roomᵒᵈ) a ha
    exact ⟨a k,h,tendsto_const_nhds.congr' (e.mono fun _ he => congrArg v he.symm)⟩

abbrev Carrier := Room × ℝ
def height (a : Carrier) := v a.1 + a.2
lemma height_strict : StrictMono height := by
  intro a b h
  rcases Prod.lt_iff.mp h with h|h
  · exact add_lt_add_of_lt_of_le (strict_v h.1) h.2
  · exact add_lt_add_of_le_of_lt (strict_v.monotone h.1) h.2

def translate (t : ℝ) : Carrier ≃o Carrier where
  toFun a := (a.1,a.2+t)
  invFun a := (a.1,a.2-t)
  left_inv a := by simp
  right_inv a := by simp
  map_rel_iff' := by
    intro a b
    change (a.1 ≤ b.1 ∧ a.2+t ≤ b.2+t) ↔ a.1 ≤ b.1 ∧ a.2 ≤ b.2
    simp

@[instance_reducible] def extended : ShiftLattice Carrier where
  val := height
  strict := height_strict
  val_sup_add_val_inf a b := by
    change (v (a.1 ⊔ b.1) + max a.2 b.2) + (v (a.1 ⊓ b.1) + min a.2 b.2) = _
    unfold height
    linarith [lattice_v a.1 b.1, max_add_min a.2 b.2]
  up a ha hb := by
    obtain ⟨k,h,e⟩ := stable (fun i => (a i).1) (fun _ _ h => (ha h).1)
    let f := fun i => height (a i)
    have hm : Monotone f := height_strict.monotone.comp ha
    refine ⟨((a k).1,(⨆ i, f i) - v (a k).1), fun i => ⟨h i, ?_⟩, ?_⟩
    · change (a i).2 ≤ iSup f - v (a k).1

      obtain ⟨j,hj,hji⟩ := (e.and (eventually_ge_atTop i)).exists
      have hy := le_ciSup hb j
      change v (a j).1 + (a j).2 ≤ iSup f at hy
      rw [hj] at hy
      linarith [(ha hji).2]
    · change Tendsto f atTop (𝓝 (v (a k).1 + (iSup f - v (a k).1)))
      rw [add_sub_cancel]
      exact tendsto_atTop_ciSup hm hb
  down a ha hb := by
    obtain ⟨k,h,e⟩ := stable (L := Roomᵒᵈ) (fun i => (a i).1) (fun _ _ h => (ha h).1)
    let f := fun i => height (a i)
    have hm : Antitone f := height_strict.monotone.comp_antitone ha
    refine ⟨((a k).1,(⨅ i, f i) - v (a k).1), fun i => ⟨h i, ?_⟩, ?_⟩
    · change iInf f - v (a k).1 ≤ (a i).2
      obtain ⟨j,hj,hji⟩ := (e.and (eventually_ge_atTop i)).exists
      have hy := ciInf_le hb j
      change v (a j).1 + (a j).2 ≥ iInf f at hy
      change (a j).1 = (a k).1 at hj
      rw [hj] at hy
      linarith [(ha hji).2]
    · change Tendsto f atTop (𝓝 (v (a k).1 + (iInf f - v (a k).1)))
      rw [add_sub_cancel]
      exact tendsto_atTop_ciInf hm hb
  rank := 1
  shift := translate
  shift_add s t a := by
    change (a.1,a.2+(s+t)) = (a.1,a.2+t+s)
    rw [add_comm s t, add_assoc]
  val_shift s a := by change v a.1 + (a.2+s) = (v a.1+a.2)+s*1; ring
  base := (⊥,0)
  val_base := by show v ⊥ + 0 = 0; simp [vbot]
  base_le_shift s hs := ⟨le_rfl, by change (0:ℝ) ≤ 0+s; simpa using hs⟩



theorem injective_orbit {L : Type*} [Lattice L] [s : ShiftLattice L]
    (h : s.rank ≠ 0) (a : L) : Function.Injective (fun t => s.shift t a) := by
  intro x y e
  have hxy := congrArg s.val e
  change s.val (s.shift x a) = s.val (s.shift y a) at hxy
  rw [s.val_shift,s.val_shift] at hxy
  exact mul_right_cancel₀ h (add_left_cancel hxy)

theorem zero_of_countable {L : Type*} [Lattice L] [s : ShiftLattice L]
    [Countable L] : s.rank = 0 := by
  by_contra h
  exact not_countable ((injective_orbit h s.base).countable)

theorem extension_rank : extended.rank = 1 := rfl
theorem zero_slice (x : Room) : extended.val (x,0) = bounded.val x := by
  change v x + 0 = v x
  exact add_zero _
end Shift900


