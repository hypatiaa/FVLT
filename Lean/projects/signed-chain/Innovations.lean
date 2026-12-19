import DoublingCost
noncomputable section
namespace SignedCut.Scales.Sieve.Gram.Doubling

def cross (n : ℕ) (a m p q : ℕ → ℝ) :=
  dot n (remVec a p) (remVec m q)

/-- New loss equals old loss plus the change in the fit on old rows
and the new row's error. Only old residual orthogonality is needed. -/
theorem update (n : ℕ) (a m p q u v : ℕ → ℝ)
    (ha : dot n (remVec a p) (remVec q v) = 0)
    (hm : dot n (remVec p u) (remVec m q) = 0) :
    cross (n+1) a m u v - cross n a m p q =
      dot n (remVec p u) (remVec q v) + (a n-u n)*(m n-v n) := by
  have he : cross n a m u v = cross n a m p q +
      dot n (remVec a p) (remVec q v) + dot n (remVec p u) (remVec m q) +
      dot n (remVec p u) (remVec q v) := by
    unfold cross dot remVec
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [ha,hm] at he
  have hs : cross (n+1) a m u v = cross n a m u v + (a n-u n)*(m n-v n) := by
    unfold cross dot remVec
    rw [Finset.sum_range_succ]
  linarith only [he,hs]

theorem one_change (n : ℕ) (a m p q u v : ℕ → ℝ)
    (ha : dot n (remVec a p) (remVec q v) = 0)
    (hm : dot n (remVec p u) (remVec m q) = 0)
    (hp : dot n (remVec a p) (remVec p u) = 0)
    (hq : dot n (remVec m q) (remVec q v) = 0) :
    (cross (n+1) a m u v - cross n a m p q)^2 ≤
      (loss (n+1) a u-loss n a p)*(loss (n+1) m v-loss n m q) := by
  have swap (f g : ℕ → ℝ) : dot n f g = dot n g f := by
    unfold dot
    simp only [mul_comm]
  have hx := update n a a p p u u hp ((swap _ _).trans hp)
  have hy := update n m m q q v v hq ((swap _ _).trans hq)
  have hc := update n a m p q u v ha hm
  let r := fun i => if i=n then a n-u n else remVec p u i
  let s := fun i => if i=n then m n-v n else remVec q v i
  have extend (f g : ℕ → ℝ) (x y : ℝ) :
      dot (n+1) (fun i => if i=n then x else f i) (fun i => if i=n then y else g i) =
      dot n f g + x*y := by
    unfold dot
    rw [Finset.sum_range_succ]
    simp only [ite_true, add_left_inj]
    apply Finset.sum_congr rfl
    intro i hi
    simp [(Finset.mem_range.mp hi).ne]
  have bound : dot (n+1) r s ^ 2 ≤ dot (n+1) r r * dot (n+1) s s := by
    simpa only [dot,sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n+1)) r s
  unfold r s at bound
  rw [extend (remVec p u) (remVec q v), extend (remVec p u) (remVec p u),
      extend (remVec q v) (remVec q v)] at bound
  rw [hc]
  change _ ≤ (cross (n+1) a a u u - cross n a a p p)*(cross (n+1) m m v v - cross n m m q q)
  rw [hx,hy]
  exact bound

theorem carry (S P Z old X Y B : ℝ) (split : S = P + Z)
    (cs : (Z-old)^2 ≤ X*Y) (sign : P+old ≤ B)
    (budget : X*Y ≤ (B-P-old)^2) : S ≤ B := by
  have h := Real.sqrt_le_sqrt (cs.trans budget)
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg (show 0 ≤ B-P-old by linarith)] at h
  linarith [(le_abs_self _).trans h]
end SignedCut.Scales.Sieve.Gram.Doubling

