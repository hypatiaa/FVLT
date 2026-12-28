import Mathlib.NumberTheory.ArithmeticFunction.Moebius
open Finset ArithmeticFunction
namespace Wheel57
noncomputable section

def w (W n : ℕ) : ℤ := if n.Coprime W then moebius n else 0
def M (W x : ℕ) : ℤ := ∑ n ∈ Ioc 0 x, w W n

theorem step (W x : ℕ) : M W (x+1) = M W x + w W (x+1) :=
  sum_Ioc_succ_top (Nat.zero_le _) _

theorem stepDiv (W x d : ℕ) :
    M W ((x+1)/d) - M W (x/d) =
      if d ∣ x+1 then w W ((x+1)/d) else 0 := by
  by_cases h : d ∣ x+1
  · rw [ite_eq_left h, Nat.succ_div_of_dvd h, step]; omega
  · rw [ite_eq_right h, Nat.succ_div_of_not_dvd h, sub_self]

lemma prime_mul (W p n : ℕ) (hp : p.Prime) (hc : p.Coprime W) :
    w W (p*n) = -w (p*W) n := by
  have e : n.Coprime p ↔ ¬p ∣ n := by rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  simp only [w, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, e]
  by_cases h : p ∣ n
  · have hn : ¬Squarefree (p*n) := fun hs =>
      hp.ne_one (Nat.isUnit_iff.mp (hs p (mul_dvd_mul_left p h)))
    simp [h,moebius_eq_zero_of_not_squarefree hn]
  · rw [isMultiplicative_moebius.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr h),
        moebius_apply_prime hp]
    by_cases c : n.Coprime W
    · rw [ite_eq_left ⟨hc,c⟩, ite_eq_left ⟨h,c⟩, neg_one_mul]
    · rw [ite_eq_right (fun t => c t.2), ite_eq_right (fun t => c t.2), neg_zero]

theorem insert_prime (W x p : ℕ) (hp : p.Prime) (hc : p.Coprime W) :
    M W x = M (p*W) x - M (p*W) (x/p) := by
  induction x with
  | zero => simp [M]
  | succ x ih =>
    rw [step, step (p*W) x, ih]
    have h := stepDiv (p*W) x p
    have e : (x+1).Coprime p ↔ ¬p ∣ x+1 := by rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    by_cases d : p ∣ x+1
    · rw [ite_eq_left d] at h
      have r := prime_mul W p ((x+1)/p) hp hc
      rw [Nat.mul_div_cancel' d] at r
      have z : w (p*W) (x+1) = 0 := by simp [w,Nat.coprime_mul_iff_right,e,d]
      omega
    · rw [ite_eq_right d] at h
      have z : w (p*W) (x+1) = w W (x+1) := by simp [w,Nat.coprime_mul_iff_right,e,d]
      omega

lemma unique_echo (W n d : ℕ) (hd : d ∣ W) (hn : d ∣ n)
    (hc : (n/d).Coprime W) : n.gcd W = d := by
  have h : W/d ∣ W := Nat.div_dvd_of_dvd hd
  have c := Nat.Coprime.of_dvd_right h hc
  have r := Nat.gcd_mul_left d (n/d) (W/d)
  rw [Nat.mul_div_cancel' hd, Nat.mul_div_cancel' hn, c.gcd_eq_one, Nat.mul_one] at r
  exact r

theorem local_echo (W n : ℕ) (hw : W ≠ 0) (hn : 0 < n) :
    ∑ d ∈ W.divisors, moebius d * (if d ∣ n then w W (n/d) else 0) = moebius n := by
  rw [sum_eq_single_of_mem (n.gcd W) (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hw⟩)]
  · have hd := Nat.gcd_dvd_left n W
    have he := Nat.mul_div_cancel' hd
    rw [ite_eq_left hd]
    unfold w
    by_cases hc : (n/n.gcd W).Coprime W
    · rw [ite_eq_left hc, ← isMultiplicative_moebius.map_mul_of_coprime
          (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right n W) hc).symm, he]
    · have ns : ¬Squarefree n := by
        intro hs
        have c := Nat.coprime_of_squarefree_mul (show Squarefree (n.gcd W * (n/n.gcd W)) by rwa [he])
        apply hc
        have h := c.symm.mul_right (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left W hn))
        rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right n W)] at h
      simp [hc,moebius_eq_zero_of_not_squarefree ns]
  · intro d hd hne
    by_cases h : d ∣ n
    · have c : ¬(n/d).Coprime W := fun hc =>
        hne (unique_echo W n d (Nat.mem_divisors.mp hd).1 h hc).symm
      simp [w,h,c]
    · simp [h]

theorem inversion (W x : ℕ) (hw : W ≠ 0) :
    M 1 x = ∑ d ∈ W.divisors, moebius d * M W (x/d) := by
  induction x with
  | zero => simp [M]
  | succ x ih =>
    rw [step, ih, add_comm, ← eq_sub_iff_add_eq, ← sum_sub_distrib]
    simp_rw [← mul_sub, stepDiv, local_echo W (x+1) hw (Nat.succ_pos _)]
    simp [w]

#print axioms insert_prime
#print axioms inversion
end
end Wheel57
