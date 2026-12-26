import Mathlib
namespace PrimitiveAtlas
open Finset
def band (X : ℕ) := (Ioc (X/2) X).filter fun n => n.Coprime 6
def live (X : ℕ) := (band X).filter Squarefree
def oddBase (i : ℕ) := 2*i+5

theorem many (m : ℕ) : 2*m ≤ (band (12*m)).card := by
  let f := fun i : ℕ => 6*m+3*i+1+i%2
  have h : Set.InjOn f (range (2*m)) := by
    intro i _ j _ e
    dsimp [f] at e
    omega
  rw [← card_range (2*m), ← card_image_of_injOn h]
  apply card_le_card
  intro n hn
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  rw [mem_range] at hi
  refine mem_filter.mpr ⟨mem_Ioc.mpr (by dsimp [f];omega),?_⟩
  rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec]
  have he : f i % 6 = 1 ∨ f i % 6 = 5 := by dsimp [f]; omega
  rcases he with e|e <;> rw [e] <;> decide

theorem rare (X : ℕ) :
    ((band X \ live X).card : ℝ) ≤ ∑ i ∈ range X, (X : ℝ) / (oddBase i : ℝ)^2 := by
  let blocks := fun i => (Icc 1 (X/(oddBase i*oddBase i))).image (fun n => oddBase i*oddBase i*n)
  have sub : band X \ live X ⊆ (range X).biUnion blocks := by
    intro n hn
    obtain ⟨h,h'⟩ := mem_sdiff.mp hn
    have ns : ¬Squarefree n := fun hh => h' (mem_filter.mpr ⟨h,hh⟩)
    obtain ⟨intv,cop⟩ := mem_filter.mp h
    obtain ⟨l,u⟩ := mem_Ioc.mp intv
    rw [Nat.squarefree_iff_prime_squarefree] at ns
    push Not at ns
    obtain ⟨p,hp,dvd⟩ := ns
    have pc := cop.of_dvd_left (dvd_trans (dvd_mul_right p p) dvd)
    have np := hp.coprime_iff_not_dvd.mp pc
    have big : 5 ≤ p := by
      by_contra! small
      interval_cases p <;> first | exact absurd hp (by decide) | exact np (by decide)
    have odd := hp.odd_of_ne_two (by omega)
    obtain ⟨j,hj⟩ := odd
    have pl := Nat.le_of_dvd (show 0 < n by omega) (dvd_trans (dvd_mul_right p p) dvd)
    refine mem_biUnion.mpr ⟨j-2,mem_range.mpr (by omega),?_⟩
    have eq : oddBase (j-2) = p := by unfold oddBase;omega
    obtain ⟨k,hk⟩ := dvd
    unfold blocks
    rw [eq]
    refine mem_image.mpr ⟨k,mem_Icc.mpr ⟨?_,?_⟩,hk.symm⟩
    · by_contra! hk0
      have : k=0 := by omega
      simp [this] at hk
      omega
    · rw [Nat.le_div_iff_mul_le (by positivity),mul_comm,← hk]
      exact u
  have h := (card_le_card sub).trans (card_biUnion_le)
  apply le_trans (Nat.cast_le.mpr h)
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro i _
  have hle := card_image_le (f := fun n => oddBase i*oddBase i*n) (s := Icc 1 (X/(oddBase i*oddBase i)))
  rw [Nat.card_Icc] at hle
  simp only [Nat.add_sub_cancel] at hle
  apply le_trans (Nat.cast_le.mpr hle)
  rw [le_div_iff₀ (by unfold oddBase;positivity)]
  rw [sq]
  exact_mod_cast Nat.div_mul_le_self X (oddBase i*oddBase i)
theorem price (X n : ℕ) :
    (∑ i ∈ range n, (X : ℝ) / (oddBase i : ℝ)^2) + (X : ℝ) / (2*(2*n+4)) ≤ (X : ℝ)/8 := by
  induction n with
  | zero => simp;norm_num
  | succ n ih =>
    rw [sum_range_succ,add_assoc]
    apply le_trans _ ih
    apply add_le_add_right
    unfold oddBase
    push_cast
    field_simp
    ring_nf
    linarith [Nat.cast_nonneg (α := ℝ) X]

theorem density (m : ℕ) : (12*m : ℝ)/24 ≤ ((live (12*m)).card : ℝ) := by
  have sub : live (12*m) ⊆ band (12*m) := filter_subset _ _
  have h := (rare (12*m)).trans ((le_add_of_nonneg_right (by positivity)).trans (price (12*m) (12*m)))
  rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)] at h
  have lo := many m
  have lo' : ((2*m : ℕ) : ℝ) ≤ (band (12*m)).card := by exact_mod_cast lo
  push_cast at h lo'
  linarith
end PrimitiveAtlas
