import Energy42
open Finset
namespace Rect43

def fiber (s : Finset ℕ) (g L r : ℕ) := s.filter fun u => g*u%L = r
def rows (s : Finset ℕ) (g L : ℕ) := s.image fun u => g*u%L
def off (a : Finset ℕ) (f : ℕ → ℤ) :=
  ∑ u ∈ a, ∑ v ∈ a.erase u, f u * f v

theorem expand (a : Finset ℕ) (f : ℕ → ℤ) :
    (∑ u ∈ a, f u)^2 = (∑ u ∈ a, (f u)^2) + off a f := by
  rw [sq, sum_mul, off, ← sum_add_distrib]
  apply sum_congr rfl
  intro u hu
  rw [mul_sum, sq, add_comm, sum_erase_add _ _ hu]

theorem spaced {u v g L r : ℕ} {s : Finset ℕ} (hg : Nat.Coprime g L)
    (hu : u ∈ fiber s g L r) (hv : v ∈ fiber s g L r) (hlt : u < v) :
    ∃ d : ℕ, 0 < d ∧ v = u+d*L := by
  have he : g*v%L = g*u%L := (mem_filter.mp hv).2.trans (mem_filter.mp hu).2.symm
  have hd : L ∣ g*(v-u) := by
    rw [Nat.mul_sub_left_distrib]
    have h := Nat.mod_add_div (g*v) L
    have k := Nat.mod_add_div (g*u) L
    rw [he] at h
    exact ⟨g*v/L-g*u/L, by rw [Nat.mul_sub]; omega⟩
  obtain ⟨d,h⟩ := hg.symm.dvd_of_dvd_mul_left hd
  refine ⟨d, ?_, ?_⟩
  · by_contra! hz
    have : d = 0 := by omega
    rw [this, mul_zero] at h
    omega
  · rw [mul_comm d L]; omega

theorem partition (s : Finset ℕ) (g L : ℕ) (f : ℕ → ℤ) :
    ∑ r ∈ rows s g L, ∑ u ∈ fiber s g L r, f u = ∑ u ∈ s, f u := by
  exact sum_fiberwise_of_maps_to (fun u hu => mem_image_of_mem (fun x => g*x%L) hu) f

theorem occupied (s : Finset ℕ) (g L : ℕ) (f : ℕ → ℤ) :
    (∑ u ∈ s, f u)^2 ≤ ((rows s g L).card : ℤ) *
      ((∑ u ∈ s, (f u)^2) + ∑ r ∈ rows s g L, off (fiber s g L r) f) := by
  have h := sum_mul_sq_le_sq_mul_sq (rows s g L) (fun _ => (1:ℤ))
    (fun r => ∑ u ∈ fiber s g L r, f u)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, partition, expand,
    sum_add_distrib] at h
  rw [expand]
  exact h
end Rect43
