import Prime46
open Finset ArithmeticFunction
namespace Tail46
theorem one {x P : ℕ} (hx : 0 < x) (h : x < P^2) :
    (x.primeFactors.filter (P ≤ ·)).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  obtain ⟨ha,pa⟩ := mem_filter.mp ha
  obtain ⟨hb,pb⟩ := mem_filter.mp hb
  by_contra ne
  have cop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
    (Nat.prime_of_mem_primeFactors hb)).mpr ne
  have e := Nat.le_of_dvd hx (cop.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors ha) (Nat.dvd_of_mem_primeFactors hb))
  exact (not_le_of_gt h) (by rw [sq]; exact le_trans (Nat.mul_le_mul pa pb) e)

theorem count {x y P B : ℕ} (hx : 0 < x) (hy : 0 < y) (h : x < P^2) (k : y < P^2)
    (large : ∀ p ∈ (x*y).primeFactors \ B.primeFactors, P ≤ p) :
    ((x*y).primeFactors \ B.primeFactors).card ≤ 2 := by
  apply le_trans _ (add_le_add (one hx h) (one hy k))
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro p hp
  have e := (mem_sdiff.mp hp).1
  rw [Nat.primeFactors_mul hx.ne' hy.ne'] at e
  exact mem_union.mpr ((mem_union.mp e).imp
    (fun f => mem_filter.mpr ⟨f,large p hp⟩) (fun f => mem_filter.mpr ⟨f,large p hp⟩))

theorem compare {A B P N : ℕ} (ha : Squarefree A) (hb : Squarefree B)
    (ratio : A ≤ 4*B) (hp : 4 < P) (size : 4*N < P^2)
    (large : ∀ p ∈ A.primeFactors \ B.primeFactors, P ≤ p)
    (small : ∀ p ∈ B.primeFactors, p ≤ N)
    (two : (A.primeFactors \ B.primeFactors).card ≤ 2) :
    A.primeFactors.card ≤ B.primeFactors.card := by
  let X := A.primeFactors \ B.primeFactors
  let Y := B.primeFactors \ A.primeFactors
  let C := A.primeFactors ∩ B.primeFactors
  have hA : (∏ p ∈ X, p)*(∏ p ∈ C,p) = A := by
    rw [← Nat.prod_primeFactors_of_squarefree ha] -- avoid rewriting X
    have hX : X = A.primeFactors \ C := by ext; simp [X,C]
    rw [hX, prod_sdiff (inter_subset_left)]
  have hB : (∏ p ∈ Y, p)*(∏ p ∈ C,p) = B := by
    have hY : Y = B.primeFactors \ C := by ext; simp [Y,C]
    rw [hY, prod_sdiff (inter_subset_right),Nat.prod_primeFactors_of_squarefree hb]
  have hc : 0 < ∏ p ∈ C,p := prod_pos fun _ h =>
    (Nat.prime_of_mem_primeFactors (mem_inter.mp h).1).pos
  have low : P^X.card ≤ 4 * ∏ p ∈ Y,p := by
    refine le_trans (b := ∏ p ∈ X,p) ?_ (Nat.le_of_mul_le_mul_right (c := ∏ p ∈ C,p) ?_ hc)
    · exact le_trans (le_of_eq (prod_const (s := X) (b := P)).symm)
        (prod_le_prod (g := fun p => p) large)
    · rw [hA,mul_assoc,hB]; exact ratio
  have i := card_sdiff_add_card_inter A.primeFactors B.primeFactors
  have j := card_sdiff_add_card_inter B.primeFactors A.primeFactors
  rw [inter_comm] at j
  change X.card + _ = _ at i
  change Y.card + _ = _ at j
  change X.card ≤ 2 at two
  by_contra! bad
  by_cases hy : Y.card = 0
  · have l := Nat.pow_le_pow_right (by omega : 0 < P) (show 1 ≤ X.card by omega)
    rw [pow_one] at l
    simp [card_eq_zero.mp hy] at low
    omega
  · obtain ⟨p,e⟩ := card_eq_one.mp (show Y.card = 1 by omega)
    have h : p ∈ Y := by simp [e]
    have z := small p (mem_sdiff.mp h).1
    rw [show X.card = 2 by omega,e,prod_singleton] at low
    omega
theorem value {n : ℕ} (h : Squarefree n) : moebius n = (-1 : ℤ)^n.primeFactors.card := by
  rw [moebius_apply_of_squarefree h,cardFactors_apply]
  exact congrArg (fun k : ℕ => (-1 : ℤ)^k)
    (List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList h.ne_zero).mp h)).symm

theorem both {x y : ℕ} (h : 0 < x*y) : 0 < x ∧ 0 < y := by
  constructor <;> by_contra! e <;> simp [Nat.eq_zero_of_le_zero e] at h

theorem side {x y N : ℕ} (h : Squarefree (x*y)) (hx : x ≤ N) (hy : y ≤ N) :
    ∀ p ∈ (x*y).primeFactors, p ≤ N := by
  intro p hp
  have h0 := Nat.pos_of_ne_zero h.ne_zero
  obtain ⟨a,b⟩ := both h0
  rcases (Nat.prime_of_mem_primeFactors hp).dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with k|k
  · exact (Nat.le_of_dvd a k).trans hx
  · exact (Nat.le_of_dvd b k).trans hy

theorem positive {x y z w N P : ℕ} (a : Squarefree (x*y)) (b : Squarefree (z*w))
    (hx : x ≤ N) (hy : y ≤ N) (hz : z ≤ N) (hw : w ≤ N)
    (r : x*y ≤ 4*(z*w)) (s : z*w ≤ 4*(x*y))
    (hp : 4 < P) (hs : 4*N < P^2)
    (agree : ∀ p : ℕ, p.Prime → p < P → (p ∣ x*y ↔ p ∣ z*w)) :
    moebius (x*y) * moebius (z*w) = 1 := by
  have large : ∀ A B : ℕ, B ≠ 0 → (∀ p : ℕ, p.Prime → p < P → (p ∣ A ↔ p ∣ B)) →
      ∀ p ∈ A.primeFactors \ B.primeFactors, P ≤ p := by
    intro A B hn he p h
    obtain ⟨i,j⟩ := mem_sdiff.mp h
    have pr := Nat.prime_of_mem_primeFactors i
    by_contra! q
    exact j (Nat.mem_primeFactors.mpr ⟨pr,(he p pr q).mp (Nat.dvd_of_mem_primeFactors i),hn⟩)
  have f := large _ _ b.ne_zero agree
  have l := large _ _ a.ne_zero (fun p pr q => (agree p pr q).symm)
  obtain ⟨x0,y0⟩ := both (Nat.pos_of_ne_zero a.ne_zero)
  obtain ⟨z0,w0⟩ := both (Nat.pos_of_ne_zero b.ne_zero)
  have i := compare a b r hp hs f (side b hz hw) (count x0 y0 (by omega) (by omega) f)
  have j := compare b a s hp hs l (side a hx hy) (count z0 w0 (by omega) (by omega) l)
  rw [value a,value b,le_antisymm i j,← mul_pow,neg_one_mul,neg_neg,one_pow]
#print axioms positive
end Tail46
