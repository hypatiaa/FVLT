import Mathlib

namespace AtlasLog.Huxley
open Finset
noncomputable section

def separated (s : Finset ℝ) := ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ |x-y|
def logWeight (T : ℝ) := 2*(1+Real.log ((⌊2*T⌋₊+1:ℕ):ℝ))

/-- On either side of the center there is at most one observation per unit shell. -/
private theorem half_row (s : Finset ℝ) (d : ℝ → ℝ) (T : ℝ)
    (h : ∀ x ∈ s, 0 ≤ d x ∧ d x ≤ 2*T)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ |d x - d y|) :
    ∑ x ∈ s, 1/(1+d x) ≤ 1+Real.log ((⌊2*T⌋₊+1:ℕ):ℝ) := by
  classical
  let k := fun x => ⌊d x⌋₊
  have inj : Set.InjOn k s := by
    intro x hx y hy he
    by_contra hn
    have p := sep x hx y hy hn
    have ex : ⌊d x⌋₊ = ⌊d y⌋₊ := he
    have f := Nat.floor_le (h x hx).1
    have g := Nat.floor_le (h y hy).1
    have a := Nat.lt_floor_add_one (d x)
    have b := Nat.lt_floor_add_one (d y)
    rw [ex] at f a
    exact (not_lt_of_ge p) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  let b := ⌊2*T⌋₊+1
  have sub : s.image k ⊆ range b := by
    intro j hj; obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (h x hx).2))
  calc _ ≤ ∑ x ∈ s, 1/((k x : ℝ)+1) := by
         apply sum_le_sum; intro x hx
         exact div_le_div_of_nonneg_left zero_le_one (by positivity)
           (by linarith [show (k x:ℝ) ≤ d x from Nat.floor_le (h x hx).1])
       _ = ∑ j ∈ s.image k, 1/((j:ℝ)+1) := (sum_image (f := fun j : ℕ => 1/((j:ℝ)+1)) inj).symm
       _ ≤ ∑ j ∈ range b, 1/((j:ℝ)+1) := sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
       _ = (harmonic b : ℝ) := by simp [harmonic, one_div]
       _ ≤ _ := harmonic_le_one_add_log b

theorem reciprocal_row (s : Finset ℝ) (x T : ℝ) (sep : separated s)
    (box : ∀ y ∈ s, |x-y| ≤ 2*T) :
    ∑ y ∈ s, 1/(1+|x-y|) ≤ logWeight T := by
  classical
  let f := fun y : ℝ => 1/(1+|x-y|)
  have a := half_row (s.filter (fun y => y≤x)) (fun y => x-y) T (by
    intro y hy; obtain ⟨hy,l⟩ := mem_filter.mp hy
    simpa [abs_of_nonneg (sub_nonneg.mpr l)] using And.intro (sub_nonneg.mpr l) (box y hy))
    (by intro y hy z hz ne; simpa [sub_sub_sub_cancel_left, abs_sub_comm] using
          sep y (mem_filter.mp hy).1 z (mem_filter.mp hz).1 ne)
  have b := half_row (s.filter (fun y => ¬ y≤x)) (fun y => y-x) T (by
    intro y hy; obtain ⟨hy,l⟩ := mem_filter.mp hy
    have h := (lt_of_not_ge l).le
    exact ⟨sub_nonneg.mpr h, by simpa [abs_of_nonpos (sub_nonpos.mpr h)] using box y hy⟩)
    (by intro y hy z hz ne; simpa using sep y (mem_filter.mp hy).1 z (mem_filter.mp hz).1 ne)
  rw [← sum_filter_add_sum_filter_not s (fun y => y≤x) f]
  have ea : ∑ y ∈ s.filter (fun y => y≤x), f y =
      ∑ y ∈ s.filter (fun y => y≤x), 1/(1+(x-y)) := sum_congr rfl
    (fun y hy => by dsimp [f]; rw [abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp hy).2)])
  have eb : ∑ y ∈ s.filter (fun y => ¬ y≤x), f y =
      ∑ y ∈ s.filter (fun y => ¬ y≤x), 1/(1+(y-x)) := sum_congr rfl
    (fun y hy => by dsimp [f]; rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge (mem_filter.mp hy).2)), neg_sub])
  rw [ea, eb]; unfold logWeight; linarith only [a,b]

/-- Local counts at diameter D pay at most 1+2T/D cells, including both endpoints. -/
theorem partition_count (s : Finset ℝ) (T D B : ℝ) (ht : 0≤T) (hd : 0<D) (hb : 0≤B)
    (box : ∀ t ∈ s, |t|≤T)
    (each : ∀ f ⊆ s, (∀ x ∈ f, ∀ y ∈ f, |x-y|≤D) → (f.card:ℝ) ≤ B) :
    (s.card:ℝ) ≤ (1+2*T/D)*B := by
  classical
  let k := fun t : ℝ => ⌊(t+T)/D⌋₊
  let n := ⌊2*T/D⌋₊ + 1
  have maps : ∀ t ∈ s, k t ∈ range n := by
    intro t h
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (box t h)).2]) hd.le)
  have within (i : ℕ) (x : ℝ) (hx : x ∈ s.filter (fun t => k t = i)) :
      (i:ℝ)*D ≤ x+T ∧ x+T < ((i:ℝ)+1)*D := by
    obtain ⟨hs,he⟩ := mem_filter.mp hx
    have nn : 0≤(x+T)/D := div_nonneg (by linarith [(abs_le.mp (box x hs)).1]) hd.le
    have h1 := Nat.floor_le nn
    have h2 := Nat.lt_floor_add_one ((x+T)/D)
    change ⌊(x+T)/D⌋₊=i at he
    rw [he] at h1 h2
    exact ⟨(le_div_iff₀ hd).mp h1, (div_lt_iff₀ hd).mp h2⟩
  have eqn := sum_fiberwise_of_maps_to maps (fun _ => (1:ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at eqn
  rw [← eqn]
  calc _ ≤ ∑ _i ∈ range n, B := by
         apply sum_le_sum; intro i _
         exact each _ (filter_subset ..) (by
           intro x hx y hy
           obtain ⟨a,b⟩ := within i x hx
           obtain ⟨c,e⟩ := within i y hy
           exact abs_le.mpr ⟨by linarith,by linarith⟩)
       _ ≤ _ := by
         simp only [sum_const, card_range, nsmul_eq_mul]
         apply mul_le_mul_of_nonneg_right _ hb
         dsimp [n]; push_cast
         linarith [Nat.floor_le (div_nonneg (by linarith : 0≤2*T) hd.le)]

end
end AtlasLog.Huxley
