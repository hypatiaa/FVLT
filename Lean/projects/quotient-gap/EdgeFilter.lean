import CrossSquare

namespace EdgeFilter

open ArithmeticFunction

theorem liftPair (p q x y : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hc : p.Coprime q) (hx : (p*q).Coprime x) (hy : (p*q).Coprime y)
    (he : moebius x = -moebius y) : moebius (p*q*x) + moebius (p*q*y) = 0 := by
  rw [CrossSquare.lift p q x hp hq hc hx, CrossSquare.lift p q y hp hq hc hy, he]
  ring

theorem packetHit (x : ℕ) (hx : CrossSquare.ready x) :
    moebius (95*x) + moebius (97*x) = 0 ∧ moebius (119*x) + moebius (127*x) = 0 := by
  have a : moebius (95*x) = moebius x := CrossSquare.lift 5 19 x (by decide) (by decide) (by decide) hx.1.2.2.1
  have b : moebius (119*x) = moebius x := CrossSquare.lift 7 17 x (by decide) (by decide) (by decide) hx.1.2.1
  rw [a,b,CrossSquare.flip 97 x (by decide) hx.2.1,CrossSquare.flip 127 x (by decide) hx.2.2.2.2]
  simp

theorem arc (z : ℂ) (l d : ℕ) :
    (1-z)*(z^l * ∑ j ∈ Finset.range d, z^j) = z^l - z^(l+d) := by
  rw [pow_add, show (1-z)*(z^l * ∑ j ∈ Finset.range d, z^j) =
    -(z^l*((∑ j ∈ Finset.range d, z^j)*(z-1))) by ring, geom_sum_mul]
  ring

theorem denominator (z : ℂ) (u w : ℕ) :
    (z-1)*(∑ j ∈ Finset.range w, (z⁻¹)^(u+1+j)) =
      z*((z⁻¹)^(u+1) - (z⁻¹)^(u+1+w)) := by
  by_cases h : z = 0
  · subst z
    simp
  rw [← arc, show z * ((1-z⁻¹)*((z⁻¹)^(u+1) * ∑ j ∈ Finset.range w, (z⁻¹)^j)) =
      (z-1)*((z⁻¹)^(u+1) * ∑ j ∈ Finset.range w, (z⁻¹)^j) by field_simp]
  simp_rw [pow_add, Finset.mul_sum]

theorem phase (z A B Y c d : ℂ) (h : A-B = (1-z)*Y) (hc : (z-1)*c = d) :
    c*(A^2-B^2) = -d*Y*(A+B) := by
  rw [sq_sub_sq, h, ← hc]
  ring

theorem zeroMode (A B Y : ℂ) (h : A-B = (1-1)*Y) : A = B := by
  apply sub_eq_zero.mp
  simpa using h

theorem expand {α : Type} (V : Finset α) (f g : α → ℤ) (K : α → α → ℤ)
    (hs : ∀ a b, K a b = K b a) :
    (∑ a ∈ V, ∑ b ∈ V, K a b * f a * f b) - (∑ a ∈ V, ∑ b ∈ V, K a b * g a * g b) =
    ∑ a ∈ V, (f a + g a) * ∑ b ∈ V, K a b * (f b - g b) := by
  have hc : (∑ a ∈ V, ∑ b ∈ V, K a b * f a * g b) = ∑ a ∈ V, ∑ b ∈ V, K a b * g a * f b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hs b a]
    ring
  rw [← sub_zero ((∑ a ∈ V, ∑ b ∈ V, K a b * f a * f b) - _), ← sub_self (∑ a ∈ V, ∑ b ∈ V, K a b * g a * f b)]
  conv_lhs => rhs; lhs; rw [← hc]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem interval (h x y : ℤ) (hx : |x| ≤ h) (hy : |y| ≤ h) :
    |x-y| ≤ 2*h := by
  rw [abs_le] at hx hy ⊢
  omega

theorem sweep {α : Type} (V : Finset α) (r : α → ℤ) (l u : α → Prop)
    [DecidablePred l] [DecidablePred u] (hz : ∑ b ∈ V, r b = 0) :
    (∑ b ∈ V, (1 + (if u b then 1 else 0) - (if l b then 1 else 0)) * r b) =
    (∑ b ∈ V, if u b then r b else 0) - (∑ b ∈ V, if l b then r b else 0) := by
  simp only [sub_mul, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hz, zero_add]

theorem account {α : Type} (V : Finset α) (a b : α → ℤ) (H : ℤ)
    (ha : ∀ i ∈ V, |a i| ≤ 2) (hb : ∀ i ∈ V, |b i| ≤ 2*H) :
    |∑ i ∈ V, a i*b i| ≤ 4*H*(V.card : ℤ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ V, (4*H:ℤ) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul]
      nlinarith [mul_le_mul (ha i hi) (hb i hi) (abs_nonneg (b i)) (by decide : (0:ℤ) ≤ 2)]
    _ = _ := by simp [mul_comm]

theorem linear {α : Type} (V : Finset α) (f g : α → ℤ) (H : ℤ)
    (l u : α → α → Prop) [DecidableRel l] [DecidableRel u]
    (K : α → α → ℤ) (hs : ∀ a b, K a b = K b a)
    (hk : ∀ a b, K a b = 1 + (if u a b then 1 else 0) - (if l a b then 1 else 0))
    (hz : ∑ b ∈ V, (f b - g b) = 0) (ha : ∀ a ∈ V, |f a + g a| ≤ 2)
    (hl : ∀ a ∈ V, |∑ b ∈ V, if l a b then f b - g b else 0| ≤ H)
    (hu : ∀ a ∈ V, |∑ b ∈ V, if u a b then f b - g b else 0| ≤ H) :
    |(∑ a ∈ V, ∑ b ∈ V, K a b * f a * f b) - (∑ a ∈ V, ∑ b ∈ V, K a b * g a * g b)| ≤
      4*H*(V.card : ℤ) := by
  rw [expand V f g K hs]
  refine account V _ _ H ha ?_
  intro a h
  simp only [hk]
  rw [sweep V (fun b => f b - g b) (l a) (u a) hz]
  exact interval H _ _ (hu a h) (hl a h)

theorem cost {α : Type} (V : Finset α) (a b : α → ℤ) :
    2*|∑ i ∈ V, a i*b i| ≤ (∑ i ∈ V, (a i)^2) + ∑ i ∈ V, (b i)^2 := by
  rw [← Finset.sum_add_distrib, ← abs_of_nonneg (by decide : (0:ℤ) ≤ 2), ← abs_mul, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (a i - b i),sq_nonneg (a i + b i)]

theorem returnToL (L F G B n : ℤ) (he : |L-F| ≤ 12*n) (hr : |F-G| ≤ B) :
    |L| ≤ |G|+B+12*n ∧ |G| ≤ |L|+B+12*n := by
  rw [abs_le] at he hr
  simp only [abs_eq_max_neg]
  omega

def clip (h t : ℤ) : ℤ := max (-h) (min h t)

theorem projection (h t v : ℤ) (hv : |v| ≤ h) :
    |t - clip h t| + |clip h t - v| = |t-v| := by
  rw [abs_le] at hv
  unfold clip
  simp only [abs_eq_max_neg]
  omega

theorem greedy (h s v w u c d : ℤ) (hc : c + |s-v| ≤ d) (hv : |v+u| ≤ h) :
    c + |s+w - clip h (s+w)| + |clip h (s+w) - (v+u)| ≤ d + |w-u| := by
  rw [add_assoc, projection h (s+w) (v+u) hv]
  simp only [abs_eq_max_neg] at *
  omega

theorem optimal (h : ℤ) (w u s v c d : ℕ → ℤ)
    (hi : s 0 = 0 ∧ v 0 = 0 ∧ c 0 = 0 ∧ d 0 = 0)
    (hs : ∀ i, s (i+1) = clip h (s i+w i))
    (hc : ∀ i, c (i+1) = c i + |s i+w i-s (i+1)|)
    (hv : ∀ i, v (i+1) = v i+u i) (hd : ∀ i, d (i+1) = d i+|w i-u i|)
    (hb : ∀ i, |v i| ≤ h) (k : ℕ) (hz : v k = 0) :
    c k + |s k| ≤ d k := by
  have aux (j : ℕ) : c j + |s j-v j| ≤ d j := by
    induction j with
    | zero => simp [hi.1,hi.2.1,hi.2.2.1,hi.2.2.2]
    | succ i ih =>
      rw [hc i, hs i, hd i, hv i]
      exact greedy h _ _ _ _ _ _ ih (by rw [← hv i]; exact hb _)
  simpa [hz] using aux k

end EdgeFilter

#print axioms EdgeFilter.projection
#print axioms EdgeFilter.greedy
#print axioms EdgeFilter.optimal

#print axioms EdgeFilter.liftPair
#print axioms EdgeFilter.packetHit
#print axioms EdgeFilter.arc
#print axioms EdgeFilter.denominator
#print axioms EdgeFilter.phase
#print axioms EdgeFilter.zeroMode
#print axioms EdgeFilter.expand
#print axioms EdgeFilter.sweep
#print axioms EdgeFilter.interval
#print axioms EdgeFilter.account
#print axioms EdgeFilter.linear
#print axioms EdgeFilter.cost
#print axioms EdgeFilter.returnToL
