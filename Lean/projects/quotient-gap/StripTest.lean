import Mathlib

namespace StripTest
open ArithmeticFunction Finset

theorem fixed_sign {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    moebius d * moebius e = liouville (d*e) := by
  rw [liouville_apply_mul, liouville_apply hd.ne_zero, liouville_apply he.ne_zero,
      moebius_apply_of_squarefree hd, moebius_apply_of_squarefree he]

theorem partner {d e f : ℕ} (h : 0 < d) (eq : d*e = d*f) : e = f := by
  exact Nat.eq_of_mul_eq_mul_left h eq

def prodKey (p : ℕ × ℕ) := p.1*p.2
def coeff (p : ℕ × ℕ) := moebius p.1 * moebius p.2
def fiber (S : Finset (ℕ × ℕ)) (k : ℕ) := S.filter fun p => prodKey p = k

theorem reinforcement (S : Finset (ℕ × ℕ)) (k : ℕ)
    (h : ∀ p ∈ S, Squarefree p.1 ∧ Squarefree p.2) :
    ∑ p ∈ fiber S k, coeff p = ((fiber S k).card : ℤ) * liouville k := by
  calc
    _ = ∑ _p ∈ fiber S k, liouville k := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hs,he⟩ := Finset.mem_filter.mp hp
      rw [← he]
      exact fixed_sign (h p hs).1 (h p hs).2
    _ = _ := by simp

theorem convolution (S : Finset (ℕ × ℕ))
    (h : ∀ p ∈ S, Squarefree p.1 ∧ Squarefree p.2) :
    ∑ p ∈ S, coeff p =
      ∑ k ∈ S.image prodKey, ((fiber S k).card : ℤ) * liouville k := by
  simp_rw [← reinforcement S _ h]
  exact (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem prodKey hp) coeff).symm

theorem global_strip (U : Finset ℕ) (n : ℕ) (h : ∀ d ∈ U, Squarefree d) :
    let S := (U ×ˢ U).filter fun p => 3*n^2 < 2*prodKey p ∧ 2*prodKey p ≤ 4*n^2
    (∑ p ∈ U ×ˢ U, coeff p) + (∑ p ∈ S, coeff p) =
    (∑ d ∈ U, moebius d)^2 +
      ∑ k ∈ S.image prodKey, ((fiber S k).card : ℤ) * liouville k := by
  intro S
  have hs : ∀ p ∈ S, Squarefree p.1 ∧ Squarefree p.2 := by
    intro p hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact ⟨h _ ha,h _ hb⟩
  rw [convolution S hs,Finset.sum_product,sq,Finset.sum_mul]
  simp only [coeff, Finset.mul_sum]

def lo : Fin 3 → ℤ := ![21,25,33]
def hi : Fin 3 → ℤ := ![22,26,34]
def active (i j : Fin 3) : ℤ :=
  if (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) ∨ (i=1 ∧ j=1) then 1 else 0

theorem corners (i j : Fin 3) :
    (active i j = 1 ∧ 600 < lo i * lo j ∧ hi i * hi j ≤ 800) ∨
    (active i j = 0 ∧ (hi i * hi j ≤ 600 ∨ 800 < lo i * lo j)) := by
  fin_cases i <;> fin_cases j <;> decide

theorem boxes (i j : Fin 3) (t d e : ℤ) (ht : 0 < t)
    (hd : lo i*t ≤ d ∧ d ≤ hi i*t) (he : lo j*t ≤ e ∧ e ≤ hi j*t) :
    (if 3*(20*t)^2 < 2*d*e ∧ 2*d*e ≤ 4*(20*t)^2 then (1:ℤ) else 0) = active i j := by
  have li : 0 ≤ lo i := by fin_cases i <;> decide
  have lj : 0 ≤ lo j := by fin_cases j <;> decide
  have he0 : 0 ≤ e := le_trans (by positivity) he.1
  have below := mul_le_mul hd.1 he.1 (by positivity) (le_trans (by positivity) hd.1)
  have above := mul_le_mul hd.2 he.2 he0 (le_trans (le_trans (by positivity) hd.1) hd.2)
  rcases corners i j with ⟨a,b,c⟩ | ⟨a,b|b⟩
  · rw [a, ite_eq_left]
    constructor
    · nlinarith [mul_lt_mul_of_pos_right b (sq_pos_of_pos ht)]
    · nlinarith [mul_le_mul_of_nonneg_right c (sq_nonneg t)]
  · rw [a, ite_eq_right]
    intro h
    nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg t)]
  · rw [a, ite_eq_right]
    intro h
    nlinarith [mul_lt_mul_of_pos_right b (sq_pos_of_pos ht)]

def form (v : Fin 3 → ℤ) := ∑ i, ∑ j, v i * v j * (1 + active i j)

theorem tiles (v : Fin 3 → ℤ) :
    form v = (v 0 + v 1 + v 2)^2 + v 1 ^ 2 + 2*v 0*v 2 := by
  norm_num [form, Fin.sum_univ_succ, active]
  ring

theorem compress (t : ℤ) (ht : 0 < t) (U : Fin 3 → Finset ℤ) (s : ℤ → ℤ)
    (h : ∀ i, ∀ d ∈ U i, lo i*t ≤ d ∧ d ≤ hi i*t) :
    (∑ i, ∑ j, ∑ d ∈ U i, ∑ e ∈ U j, s d * s e *
      (1 + if 3*(20*t)^2 < 2*d*e ∧ 2*d*e ≤ 4*(20*t)^2 then 1 else 0)) =
    form (fun i => ∑ d ∈ U i, s d) := by
  unfold form
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [boxes i j t d e ht (h i d hd) (h j e he)]

theorem balanced (a : ℤ) :
    form ![2*a,-4*a,2*a] = 24*a^2 ∧ form ![4*a,0,-4*a] = -32*a^2 := by
  rw [tiles,tiles]
  norm_num
  constructor <;> ring

theorem robust (a n x y : ℤ) (hx : |x| ≤ 2*n) (hy : |y| ≤ 2*n)
    (h : 2*n < 12*a^2) :
    12*a^2 < form ![2*a,-4*a,2*a] + x ∧
    form ![4*a,0,-4*a] + y < -20*a^2 := by
  rw [(balanced a).1,(balanced a).2]
  rw [abs_le] at hx hy
  constructor <;> linarith

end StripTest

#print axioms StripTest.fixed_sign
#print axioms StripTest.partner
#print axioms StripTest.reinforcement
#print axioms StripTest.convolution
#print axioms StripTest.global_strip
#print axioms StripTest.corners
#print axioms StripTest.boxes
#print axioms StripTest.tiles
#print axioms StripTest.compress
#print axioms StripTest.balanced
#print axioms StripTest.robust
