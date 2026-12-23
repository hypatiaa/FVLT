import Dyadic
open Finset
namespace WindCap
noncomputable section
set_option maxHeartbeats 1500000
theorem countControl (j : ℕ) : U (fun x => Q x j) := by
  intro k _
  refine ⟨6^k * (k.factorial:ℝ) * Real.exp 1 * 3, by positivity, ?_⟩
  intro x hx
  have e : Q x j = E (ht x) (fun d => layer x d j) (fun _ _ => (1:ℝ)) := by
    simp [Q,E]
  dsimp only
  rw [e]
  exact uniform x (ht x) k (heightRules x hx).1 (heightRules x hx).2 _ _
    (fun _ _ _ => by simp) (fun d n hn => dual x d n ((layers x d n j).mp hn).1)
def Thins (x : ℕ) := ∀ j : ℕ, 4 ≤ j → j+1 < depth x → 4*Q x (j+1) ≤ Q x j
theorem priceLe (x : ℕ) (t : Thins x) : price x ≤ (depth x:ℝ)*256*Q x 4 := by
  have step (j : ℕ) (hj : j < depth x) : (4:ℝ)^j * Q x j ≤ 256*Q x 4 := by
    by_cases sm : j < 4
    · have z (d : ℕ) : layer x d j = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro n hn
        exact (not_le.mpr sm) ((layers x d n j).mp hn).2.1
      have q : 0 ≤ Q x 4 := by unfold Q; positivity
      have r : Q x j = 0 := by simp [Q,z]
      rw [r,mul_zero]; positivity
    · have ge := Nat.le_of_not_lt sm
      clear sm
      induction j,ge using Nat.le_induction with
      | base => norm_num
      | succ j ge ih =>
        rw [pow_succ,mul_assoc]
        exact (mul_le_mul_of_nonneg_left (t j ge hj) (by positivity)).trans (ih (by omega))
  have s := sum_le_sum (s:=range (depth x)) (fun j hj => step j (mem_range.mp hj))
  simpa only [price,sum_const,card_range,nsmul_eq_mul,mul_assoc] using s
theorem logarithmic (F G : ℕ → ℝ) (f : ∀ x, 0 ≤ F x) (g : ∀ x, 0 ≤ G x)
    (t : ∀ x : ℕ, 0 < x → F x ≤ (depth x:ℝ)*256*G x) (u : U G) : U F := by
  intro k hk
  obtain ⟨C,hc,hu⟩ := u (2*k) (by omega)
  let D := (256 / Real.log 2)^(2*k) * ((2*k).factorial:ℝ) * 6 * C
  have dn : 0 ≤ D := by unfold D; positivity
  refine ⟨Real.sqrt D,by positivity,?_⟩
  intro x hx
  have h0 := f x
  have p := pow_le_pow_left₀ h0 (t x hx) (2*k)
  have pp := g x
  have hl : 0 < Real.log 2 := by positivity
  have eq : (depth x:ℝ)*256 = (256/Real.log 2)*((depth x:ℝ)*Real.log 2) := by field_simp
  have a : (F x ^ k)^2 ≤ (Real.sqrt D * (x:ℝ)^(k+1))^2 := by
    rw [← pow_mul, mul_comm k 2, mul_pow,Real.sq_sqrt dn]
    apply le_trans p
    rw [eq,mul_pow,mul_pow]
    calc
      _ ≤ (256/Real.log 2)^(2*k) * ((2*k).factorial * (6*(x:ℝ))) * (C*(x:ℝ)^(2*k+1)) := by
        gcongr
        · exact depthBound x k hx
        · exact hu x hx
      _ = _ := by unfold D; ring
  exact le_of_sq_le_sq a (by positivity)
theorem thinningSuffices (t : ∀ x : ℕ, 0 < x → Thins x) : U A := by
  have q (x j : ℕ) : 0 ≤ Q x j := sum_nonneg (fun _ _ => sq_nonneg _)
  have p (x : ℕ) : 0 ≤ price x := sum_nonneg (fun j _ => mul_nonneg (by positivity) (q x j))
  exact sufficient (logarithmic price (fun x => Q x 4) p (fun x => q x 4)
    (fun x hx => priceLe x (t x hx)) (countControl 4))
#print axioms countControl
#print axioms priceLe
#print axioms thinningSuffices
end
end WindCap
