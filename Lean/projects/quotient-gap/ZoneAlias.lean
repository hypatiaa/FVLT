import CutOrder
open Finset CutTwin
namespace ZoneAlias

theorem period {R : Type} [CommMonoid R] (z : R) (a b q : ℕ)
    (hz : z^q = 1) (hab : a%q = b%q) : z^a = z^b := by
  have f (t : ℕ) : z^t = z^(t%q) := by
    calc
      _ = z^(t%q + q*(t/q)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,hz,one_pow,mul_one]
  rw [f a,f b,hab]

theorem reading {R : Type} [CommRing R] (z k : R) (a b q : ℕ)
    (hz : z^q = 1) (hab : a%q = b%q) : k*(z^b-z^a) = 0 := by
  rw [period z a b q hz hab, sub_self,mul_zero]

theorem below (n a b : ℕ) (ha : 100*a ≤ 105*n) (hb : 100*b ≤ 139*n) :
    K n a b = 1 := by
  have t := Nat.mul_le_mul ha hb
  unfold K
  split <;> nlinarith

theorem narrow (n b c : ℕ) (hb : 100*b ≤ 118*n) (hc : 100*c ≤ 126*n) :
    K n b c = 1 := by
  have t := Nat.mul_le_mul hb hc
  unfold K
  split <;> nlinarith

theorem inside (n b d : ℕ) (hn : 0 < n)
    (hb : 114*n ≤ 100*b ∧ 100*b ≤ 118*n) (hd : 135*n ≤ 100*d ∧ 100*d ≤ 139*n) :
    K n b d = 2 := by
  have u := Nat.mul_le_mul hb.2 hd.2
  have v := Nat.mul_le_mul hb.1 hd.1
  have t := Nat.mul_pos hn hn
  have h : 3*n*n < 2*b*d ∧ 2*b*d ≤ 4*n*n := by constructor <;> nlinarith
  simp [K,h]

def delta (n a b c d : ℕ) := K n b d-K n b c-K n a d+K n a c

theorem rectangle (n a b c d : ℕ) (hn : 0 < n) (ha : 100*a ≤ 105*n)
    (hb : 114*n ≤ 100*b ∧ 100*b ≤ 118*n) (hc : 100*c ≤ 126*n)
    (hd : 135*n ≤ 100*d ∧ 100*d ≤ 139*n) : delta n a b c d = 1 := by
  have t : 100*c ≤ 139*n := by omega
  unfold delta
  rw [inside n b d hn hb hd,narrow n b c hb.2 hc,below n a d ha hd.2,below n a c ha t]
  decide

theorem polar (n : ℕ) (V : Finset ℕ) (s f g : ℕ → ℤ) :
    W n (fun i => s i + f i + g i) V - W n (fun i => s i + f i) V -
    W n (fun i => s i + g i) V + W n s V =
    2 * ∑ i ∈ V, f i * row n g V i := by
  have cross : (∑ i ∈ V, g i * row n f V i) = ∑ i ∈ V, f i * row n g V i := by
    simp only [row,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [symmetry n i j]
    ring
  rw [two_mul]
  conv_rhs => lhs; rw [← cross]
  simp only [W,row,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem gain (n m k : ℕ) (a b : Fin m → ℕ) (c d : Fin k → ℕ)
    (h : ∀ i j, delta n (a i) (b i) (c j) (d j) = 1) :
    2 * (∑ i, ∑ j, 4 * delta n (a i) (b i) (c j) (d j)) = 8*(m:ℤ)*k := by
  simp [h]
  ring

theorem spread (p q r s t : ℤ) (h : p-q-r+s=8*t) :
    2*t ≤ max (max |p| |q|) (max |r| |s|) := by
  have hp := le_abs_self p
  have hq := neg_le_abs q
  have hr := neg_le_abs r
  have hs := le_abs_self s
  omega

def Move (V : Finset ℕ) (f : ℕ → ℤ) {m : ℕ} (a b : Fin m → ℕ) :=
  ∀ h : ℕ → ℤ, (∑ i ∈ V, f i*h i) = ∑ j, 2*(h (b j)-h (a j))

theorem mixed (n : ℕ) (V : Finset ℕ) (s f g : ℕ → ℤ)
    {m k : ℕ} (a b : Fin m → ℕ) (c d : Fin k → ℕ)
    (hf : Move V f a b) (hg : Move V g c d)
    (h : ∀ i j, delta n (a i) (b i) (c j) (d j) = 1) :
    W n (fun i => s i + f i + g i) V - W n (fun i => s i + f i) V -
    W n (fun i => s i + g i) V + W n s V = 8*(m:ℤ)*k := by
  rw [polar, hf (row n g V), ← gain n m k a b c d h]
  congr 1
  apply sum_congr rfl
  intro i _
  have e (t : ℕ) : row n g V t = ∑ j, 2*(K n t (d j)-K n t (c j)) := by
    unfold row
    rw [hg (fun u => K n u t)]
    apply sum_congr rfl
    intro j _
    rw [symmetry n (d j) t,symmetry n (c j) t]
  rw [e,e,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold delta
  ring

theorem moment (V : Finset ℕ) (f : ℕ → ℤ) {m : ℕ} (a b : Fin m → ℕ)
    (hf : Move V f a b) (n : ℕ)
    (h : ∀ i, 100*a i + 9*n ≤ 100*b i) :
    18*(n:ℤ)*m ≤ ∑ t ∈ V, f t*(100*(t:ℤ)) := by
  rw [hf (fun t => 100*(t:ℤ))]
  have e : (∑ _i : Fin m, 18*(n:ℤ)) = 18*(n:ℤ)*m := by simp; ring
  rw [← e]
  apply sum_le_sum
  intro i _
  have := h i
  omega

end ZoneAlias
#print axioms ZoneAlias.period
#print axioms ZoneAlias.reading
#print axioms ZoneAlias.below
#print axioms ZoneAlias.narrow
#print axioms ZoneAlias.inside
#print axioms ZoneAlias.rectangle
#print axioms ZoneAlias.polar
#print axioms ZoneAlias.gain
#print axioms ZoneAlias.spread
#print axioms ZoneAlias.mixed
#print axioms ZoneAlias.moment
