import Support25
open Finset Disp23 Disp24
namespace Disp25
theorem point (X H g : ℕ) (hh : 0 < H) (hg : 0 < g) (B : ℝ) (hb : 0 ≤ B)
    (e : (energy X H g : ℝ) ≤ B/(g:ℝ)^2) :
    mass X H g ≤ Real.sqrt (2*H*B) * weight g := by
  have b := (supportCS X H g hh hg).trans (mul_le_mul_of_nonneg_left e (by positivity))
  have p : 0 ≤ weight g := by unfold weight; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  unfold weight
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  exact b.trans (le_of_eq (by ring))
theorem largePoint (X H g : ℕ) (hh : 0 < H) (hg : 0 < g) :
    mass X H g ≤ 2*(H:ℝ)*X*(1/(g:ℝ)^2) := by
  have k (m : ℕ) : ((m/g:ℕ):ℝ) ≤ (m:ℝ)/g := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<g)).mpr
    exact_mod_cast Nat.div_mul_le_self m g
  have e := (Int.cast_le (R:=ℝ)).mpr (energyBound X H g hh)
  push_cast at e
  have a := e.trans (mul_le_mul (k (2*H)) (pow_le_pow_left₀ (by positivity) (k X) 2) (sq_nonneg _) (by positivity))
  push_cast at a
  apply le_of_sq_le_sq _ (by positivity)
  exact ((supportCS X H g hh hg).trans (mul_le_mul_of_nonneg_left a (by positivity))).trans (le_of_eq (by ring))
theorem collect (X H : ℕ) (hh : 0 < H) :
    (∑ r ∈ shifts H, |(corr (band X) (X-X/2) r : ℝ)|) ≤ ∑ g ∈ Icc 1 (2*H), mass X H g := by
  unfold mass
  rw [sum_comm (s := Icc 1 (2*H))]
  apply sum_le_sum
  intro r hr
  obtain ⟨a,b⟩ := mem_Ico.mp (mem_filter.mp hr).1
  rw [decompose X r (hh.trans_le a),Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity))
  intro g hg
  exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hg,(Nat.le_of_dvd (hh.trans_le a) (Nat.mem_divisors.mp hg).1).trans b.le⟩
theorem noDivisorLoss (X H T : ℕ) (hh : 0 < H) (ht : 1 ≤ T) (htb : T ≤ 2*H)
    (C : ℝ) (hc : 0 ≤ C)
    (small : ∀ g ∈ Icc 1 T, (energy X H g : ℝ) ≤ C*(X:ℝ)^2/(g:ℝ)^2) :
    (∑ r ∈ shifts H, |(corr (band X) (X-X/2) r : ℝ)|) ≤
      3*Real.sqrt (2*H*(C*(X:ℝ)^2)) + 2*H*(X:ℝ)/T := by
  refine (collect X H hh).trans ?_
  have u : Icc 1 (2*H) = Icc 1 T ∪ Ioc T (2*H) := by ext; simp;omega
  rw [u,sum_union (by rw [disjoint_left];simp; intros;omega)]
  apply add_le_add
  · refine (sum_le_sum (fun g h => point X H g hh (mem_Icc.mp h).1 _ (by positivity : 0 ≤ C*(X:ℝ)^2) (small g h))).trans ?_
    rw [← mul_sum,mul_comm 3]
    exact mul_le_mul_of_nonneg_left ((weightSum T ht).trans (sub_le_self _ (by positivity))) (by positivity)
  · refine (sum_le_sum (fun g h => largePoint X H g hh (lt_trans ht (mem_Ioc.mp h).1))).trans ?_
    rw [← mul_sum]
    have z := (telescoping T _ ht htb).trans (sub_le_self _ (by positivity))
    simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 2*(H:ℝ)*X)
#print axioms point
#print axioms largePoint
#print axioms collect
#print axioms noDivisorLoss
end Disp25
