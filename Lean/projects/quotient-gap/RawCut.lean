import PrimeReturn
open Finset
namespace RawCut

def edge (T a : ℕ) := T/(2*a)

theorem close (T a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hab : a*b ≤ T) (he : edge T a = edge T b) : b < a+2 := by
  by_contra! h
  have x := Nat.div_mul_le_self T (2*b)
  have y : T < (T/(2*a)+1)*(2*a) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0<2*a)).mp (by omega)
  unfold edge at he
  rw [he] at y
  have w : T*b < (T/(2*b)+1)*(2*a)*b := Nat.mul_lt_mul_of_pos_right y hb
  nlinarith [Nat.mul_le_mul_right T h, Nat.mul_le_mul_right a x]

theorem count (T : ℕ) (V B : Finset ℕ)
    (ho : ∀ a ∈ V, a%2=1) (hp : ∀ a ∈ V, 0<a) (hv : ∀ a ∈ V, ∀ b ∈ V, a*b ≤ T) :
    (V.filter (fun a => edge T a ∈ B)).card ≤ B.card := by
  apply card_le_card_of_injOn (edge T)
  · intro a ha
    exact (mem_filter.mp ha).2
  · intro a ha b hb e
    have u := (mem_filter.mp ha).1
    have v := (mem_filter.mp hb).1
    have g := e
    have p := ho a u
    have q := ho b v
    have t := close T a b (hp a u) (hp b v) (hv a u b v) g
    have t' := close T b a (hp b v) (hp a u) (hv b v a u) g.symm
    omega

theorem transfer (T : ℕ) (V B : Finset ℕ) (r : ℕ → ℤ) (D H : ℤ)
    (ho : ∀ a ∈ V, a%2=1) (hp : ∀ a ∈ V, 0<a) (hv : ∀ a ∈ V, ∀ b ∈ V, a*b ≤ T)
    (hd : 0 ≤ D) (hh : 0 ≤ H)
    (good : ∀ a ∈ V, edge T a ∉ B → |r a| ≤ D)
    (all : ∀ a ∈ V, |r a| ≤ H) :
    ∑ a ∈ V, |r a| ≤ V.card*D + (B.card:ℤ)*H := by
  calc
    _ ≤ ∑ a ∈ V, (D + if edge T a ∈ B then H else 0) := by
      apply sum_le_sum
      intro a ha
      split
      · exact (all a ha).trans (by omega)
      · simpa using good a ha (by assumption)
    _ = V.card*D + ((V.filter (fun a => edge T a ∈ B)).card:ℤ)*H := by
      rw [sum_add_distrib,← sum_filter]
      simp
    _ ≤ _ := by
      have hc := count T V B ho hp hv
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh)

theorem both (V : Finset ℕ) (s u l : ℕ → ℤ) (P Q : ℤ)
    (hs : ∀ a ∈ V, |s a| ≤ 1)
    (hu : ∑ a ∈ V, |u a| ≤ P) (hl : ∑ a ∈ V, |l a| ≤ Q) :
    |∑ a ∈ V, s a*(u a-l a)| ≤ P+Q := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans _ (add_le_add hu hl)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (hs a ha) (abs_nonneg _)).trans
    (by rw [one_mul]; exact abs_sub _ _)

theorem contact (n a b : ℕ) (hn : 10 ≤ n) (ha : 0<a) (hb : 0<b)
    (hu : a%6=1 ∨ a%6=5) (ho : b%2=1) (hs : b*b ≤ 3*n*n)
    (eq : edge (3*n*n) a = edge (4*n*n) b) :
    4*a+1=3*b ∨ 3*b+1=4*a := by
  let t := edge (3*n*n) a
  have x : t*(2*a) ≤ 3*n*n := Nat.div_mul_le_self _ _
  have y : 3*n*n < (t+1)*(2*a) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0<2*a)).mp (by unfold t edge; omega)
  have u : t*(2*b) ≤ 4*n*n := by
    unfold t
    rw [eq]
    exact Nat.div_mul_le_self _ _
  have v : 4*n*n < (t+1)*(2*b) := by
    unfold t
    rw [eq]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0<2*b)).mp (by unfold edge; omega)
  have bn : b ≤ 2*n := by nlinarith
  have l : 5*b ≤ n*n := by nlinarith
  have r : 2*b ≤ 3*t+2 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right b (show 3*t+3 ≤ 2*b by omega)]
  have tp : 6<t := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right b h]
  have w : 4*a < 3*b+5 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right t h]
  have z : 3*b < 4*a+5 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right (t+1) h]
  omega

theorem sides (n a b : ℕ) (hn : 10 ≤ n) (ha : n<a) (hb : 0<b)
    (hu : a%6=1 ∨ a%6=5) (ho : b%2=1) (hs : b*b ≤ 3*n*n)
    (eq : edge (3*n*n) a = edge (4*n*n) b) :
    3*a < 4*n+2 ∧ 4*n+2 < 3*b := by
  have h := contact n a b hn (by omega) hb hu ho hs eq
  have t : 4*b ≤ 7*n := by nlinarith
  omega

end RawCut

#print axioms RawCut.close
#print axioms RawCut.count
#print axioms RawCut.transfer
#print axioms RawCut.both
#print axioms RawCut.contact
#print axioms RawCut.sides
