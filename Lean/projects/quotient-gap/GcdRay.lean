import Mathlib

namespace GcdRay

theorem common (x u v : ℤ) (h : x*x = 1) :
    (x*u)*(x*v) = u*v := by
  calc
    _ = x*x*(u*v) := by ring
    _ = _ := by rw [h, one_mul]

theorem scale (g a b n : ℕ) :
    2*(g*a)*(g*b) ≤ 4*n^2 ↔ g^2*(a*b) ≤ 2*n^2 := by
  rw [show 2*(g*a)*(g*b) = 2*(g^2*(a*b)) by ring]
  omega

theorem smallPrime : ∀ a : Fin 35, 1 < a.val → a.val % 2 ≠ 0 →
    a.val % 3 ≠ 0 → a.val ≠ 25 → Nat.Prime a.val := by decide

theorem nonunit (g a b n H : ℕ) (h : n < g*a) (hab : a < b)
    (he : g*b ≤ H) (hH : H < 2*n) : 1 < a := by
  by_contra! hle
  have ha := Nat.mul_le_mul_left g hle
  have hb := Nat.mul_le_mul_left g hab
  rw [Nat.mul_one] at ha
  have h2 : 2 ≤ b := by
    by_cases hz : a = 0
    · simp [hz] at h
    omega
  have hc := Nat.mul_le_mul_left g h2
  omega

theorem prime_below (g a H : ℕ) (ha : 1 < a) (h : g*a ≤ H) (ht : H < 35*g)
    (h2 : a%2 ≠ 0) (h3 : a%3 ≠ 0) (hs : a ≠ 25) : Nat.Prime a := by
  have hlt : a < 35 := by
    by_contra! hu
    have hh := Nat.mul_le_mul_left g hu
    rw [Nat.mul_comm g 35] at hh
    omega
  exact smallPrime ⟨a,hlt⟩ ha h2 h3 hs

theorem positive (w : ℕ → ℤ) (g a b : ℕ) (ha : Nat.Prime a) (hb : Nat.Prime b)
    (hp : ∀ p, Nat.Prime p → w p = -1) (hg : w g*w g = 1)
    (hd : w (g*a) = w g*w a) (he : w (g*b) = w g*w b) :
    w (g*a)*w (g*b) = 1 := by
  rw [hd,he,common _ _ _ hg,hp a ha,hp b hb]
  norm_num

theorem sharp (g : ℕ) (h : 0 < g) :
    22*g < 23*g ∧ 23*g < 35*g ∧ (35*g)^2 ≤ 3*(22*g)^2 ∧
    34*g < 35*g := by
  have hh := Nat.mul_pos h h
  constructor
  · omega
  constructor
  · omega
  constructor
  · nlinarith
  · omega

theorem cross (a b g h : ℕ) (hc : Nat.Coprime a b) (ha : 1 < a)
    (hh : Nat.Coprime a h) (he : g*a = h*b) : False := by
  have hd : a ∣ h*b := he ▸ (dvd_mul_left a g)
  have ht := (hh.mul_right hc).eq_one_of_dvd hd
  omega

theorem no_reuse (a b g h : ℕ) (hc : Nat.Coprime a b) (ha : 1 < a) (hb : 1 < b)
    (hg : Nat.Coprime a g) (hh : Nat.Coprime a h) (hne : g ≠ h) :
    g*a ≠ h*a ∧ g*b ≠ h*b ∧ g*a ≠ h*b ∧ g*b ≠ h*a := by
  refine ⟨fun e => hne (Nat.eq_of_mul_eq_mul_right (by omega : 0 < a) e),
    fun e => hne (Nat.eq_of_mul_eq_mul_right (by omega : 0 < b) e),
    fun e => cross a b g h hc ha hh e, fun e => cross a b h g hc ha hg e.symm⟩

theorem cardinal (V : Finset ℕ) (E : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ)
    (hin : ∀ x ∈ E, x.1 ∈ V ∧ f x < 20)
    (hu : ∀ x ∈ E, ∀ y ∈ E, x.1 = y.1 → f x = f y → x = y) :
    E.card ≤ V.card * 20 := by
  let F := fun x : ℕ × ℕ => (x.1,f x)
  have he : Set.InjOn F E := by
    intro x hx y hy eq
    have a := congrArg Prod.fst eq
    have b := congrArg Prod.snd eq
    exact hu x hx y hy a b
  have hs : E.image F ⊆ V ×ˢ Finset.range 20 := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_product.mpr ⟨(hin x hx).1,Finset.mem_range.mpr (hin x hx).2⟩
  simpa [Finset.card_image_of_injOn he] using Finset.card_le_card hs

theorem tail (V : Finset ℕ) (E : Finset (ℕ × ℕ)) (K : ℕ × ℕ → ℕ)
    (hk : ∀ x ∈ E, K x ≤ 2) (hc : E.card ≤ V.card*20) :
    (∑ x ∈ E, K x) ≤ 40*V.card := by
  have h := Finset.sum_le_sum hk
  simp at h
  omega

theorem reduction (C S T B : ℤ) :
    |C + S + T| ≤ B ↔ -B-T-C ≤ S ∧ S ≤ B-T-C := by
  rw [abs_le]
  omega

theorem slots (k : ℕ) (h : k ≤ 9) : k*(9-k) ≤ 20 := by
  interval_cases k <;> decide

theorem absorb (C S T D n A : ℤ) (ht : 0 ≤ T) (hu : T ≤ 40*n)
    (hd : 0 ≤ D) (hv : D ≤ 2*n) (h : |C+S| ≤ A*n) :
    |C+S+T+D| ≤ (A+42)*n := by
  rw [abs_le] at *
  constructor <;> nlinarith

theorem row_budget (P U : Finset ℕ) (d : ℕ) (hp : P.card = 9)
    (addr : ℕ → ℕ × ℕ)
    (ha : ∀ e ∈ U, (addr e).1 ∈ P ∧ (addr e).1 ∣ d ∧
      (addr e).2 ∈ P ∧ ¬ (addr e).2 ∣ d)
    (he : ∀ e ∈ U, e = d / (addr e).1 * (addr e).2) :
    U.card ≤ 20 := by
  let L := P.filter fun p => p ∣ d
  have hl : L ⊆ P := Finset.filter_subset _ _
  have hk := Finset.card_le_card hl
  have hs : U.image addr ⊆ L ×ˢ (P \ L) := by
    intro t ht
    obtain ⟨e,hu,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨a,b,c,f⟩ := ha e hu
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨a,b⟩,
      Finset.mem_sdiff.mpr ⟨c,fun h => f (Finset.mem_filter.mp h).2⟩⟩
  have hi : Set.InjOn addr U := by
    intro x hx y hy eq
    exact (he x hx).trans (by rw [eq]; exact (he y hy).symm)
  have hm := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hi,Finset.card_product,Finset.card_sdiff_of_subset hl,hp] at hm
  exact hm.trans (slots L.card (by omega))

theorem total_budget (P V : Finset ℕ) (U : ℕ → Finset ℕ) (hp : P.card = 9)
    (addr : ℕ → ℕ → ℕ × ℕ) (K : ℕ → ℕ → ℕ)
    (ha : ∀ d ∈ V, ∀ e ∈ U d, (addr d e).1 ∈ P ∧ (addr d e).1 ∣ d ∧
      (addr d e).2 ∈ P ∧ ¬ (addr d e).2 ∣ d)
    (he : ∀ d ∈ V, ∀ e ∈ U d, e = d / (addr d e).1 * (addr d e).2)
    (hk : ∀ d ∈ V, ∀ e ∈ U d, K d e ≤ 2) :
    (∑ d ∈ V, ∑ e ∈ U d, K d e) ≤ V.card * 40 := by
  calc
    _ ≤ ∑ _d ∈ V, (40 : ℕ) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hc := row_budget P (U d) d hp (addr d) (ha d hd) (he d hd)
      have hm := Finset.sum_le_sum (hk d hd)
      simp at hm
      omega
    _ = _ := by simp

end GcdRay

#print axioms GcdRay.row_budget
#print axioms GcdRay.total_budget

#print axioms GcdRay.slots
#print axioms GcdRay.absorb
#print axioms GcdRay.common
#print axioms GcdRay.scale
#print axioms GcdRay.smallPrime
#print axioms GcdRay.nonunit
#print axioms GcdRay.prime_below
#print axioms GcdRay.positive
#print axioms GcdRay.sharp
#print axioms GcdRay.cross
#print axioms GcdRay.no_reuse
#print axioms GcdRay.cardinal
#print axioms GcdRay.tail
#print axioms GcdRay.reduction
