import SpinOrbit
noncomputable section
open SpinOrbit
namespace SpinReturn

def other : Q := ⟨1/2,1/2,-1/2,-1/2⟩

theorem conjugateAxis : other = act (v 1 0 0) rotor ∧ other*star other=1 ∧ other^3 = -1 := by
  refine ⟨?_,?_,?_⟩ <;> ext <;> norm_num [act,v,other,rotor,pow_succ]

theorem step (x y z : ℝ) : act other (v x y z) = v (-z) (-x) y := by
  ext <;> simp [act,v,other] <;> ring

theorem distinct : act other (act rotor (v 1 (-1) 0)) ≠ act rotor (act other (v 1 (-1) 0)) := by
  simp only [step,cycle]
  norm_num [v]

def flips (x y z : ℝ) (u : Q) := u=v x y z ∨ u=v x (-y) (-z) ∨
    u=v (-x) y (-z) ∨ u=v (-x) (-y) z

def turn (b : Bool) (u : Q) := act (if b then other else rotor) u

theorem advance (x y z : ℝ) (u : Q) (b : Bool) (h : flips x y z u) :
    flips z x y (turn b u) := by
  rcases h with rfl|rfl|rfl|rfl <;> cases b <;> simp [flips,turn,step,cycle]

def run : List Bool → Q → Q
  | [], u => u
  | b::bs, u => turn b (run bs u)

theorem orbit (x y z : ℝ) (w : List Bool) :
    flips x y z (run w (v x y z)) ∨ flips z x y (run w (v x y z)) ∨
    flips y z x (run w (v x y z)) := by
  induction w with
  | nil => exact Or.inl (Or.inl rfl)
  | cons b bs ih =>
    rcases ih with h|h|h
    · exact Or.inr (Or.inl (advance _ _ _ _ b h))
    · exact Or.inr (Or.inr (advance _ _ _ _ b h))
    · exact Or.inl (advance _ _ _ _ b h)

def plane (u : Q) : Prop := match u with | ⟨_,x,y,z⟩ => x+y+z=0

theorem cut (x y z : ℝ) (u : Q) (h : flips x y z u) (hp : plane u)
    (hs : x+y+z=0) (hn : x*y*z ≠ 0) : u=v x y z := by
  rcases h with rfl|rfl|rfl|rfl
  · rfl
  · simp [plane,v] at hp
    exact False.elim (hn (by rw [show x=0 by linarith]; ring))
  · simp [plane,v] at hp
    exact False.elim (hn (by rw [show y=0 by linarith]; ring))
  · simp [plane,v] at hp
    exact False.elim (hn (by rw [show z=0 by linarith]; ring))

theorem returns (x y z : ℝ) (w : List Bool) (hs : x+y+z=0) (hn : x*y*z ≠ 0)
    (hp : plane (run w (v x y z))) :
    run w (v x y z) = v x y z ∨ run w (v x y z) = v z x y ∨ run w (v x y z) = v y z x := by
  rcases orbit x y z w with h|h|h
  · exact Or.inl (cut _ _ _ _ h hp hs hn)
  · exact Or.inr (Or.inl (cut _ _ _ _ h hp (by linarith) (by convert hn using 1; ring)))
  · exact Or.inr (Or.inr (cut _ _ _ _ h hp (by linarith) (by convert hn using 1; ring)))

open Real

def Y (t : ℝ) := (-sin t - √3*cos t)/2
def Z (t : ℝ) := (-sin t + √3*cos t)/2

theorem cubic (t : ℝ) : 4*(sin t * Y t * Z t) = -sin (3*t) := by
  unfold Y Z
  rw [Real.sin_three_mul]
  linear_combination (sin t * cos t ^ 2 * (-1)) * (Real.sq_sqrt (by norm_num : (3:ℝ) ≥ 0)) -
    3*sin t * Real.sin_sq_add_cos_sq t

theorem obstruction (n p : ℕ) (lo : n^2 < p) (hi : p < 3*n^2) (hu : MirrorSix.unit6 p) :
    ¬ n^2 ∣ 3*p := by
  intro h
  unfold MirrorSix.unit6 at hu
  by_cases hn : 3 ∣ n
  · obtain ⟨k,hk⟩ := hn
    have e : 9 ∣ 3*p := dvd_trans (show 9 ∣ n^2 from ⟨k^2,by rw [hk];ring⟩) h
    omega
  · have hc : Nat.Coprime (n^2) 3 :=
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hn).symm).pow_left 2
    obtain ⟨k,hk⟩ := hc.dvd_of_dvd_mul_left h
    have l : 1 < k := by
      by_contra! e
      have := Nat.mul_le_mul_left (n^2) e
      omega
    have r : k < 3 := by
      by_contra! e
      have := Nat.mul_le_mul_left (n^2) e
      omega
    rw [show k=2 by omega] at hk
    omega

def angle (n p : ℕ) : ℝ := (p:ℝ)*π/n^2

theorem regular (n p : ℕ) (lo : n^2 < p) (hi : p < 3*n^2) (hu : MirrorSix.unit6 p) :
    sin (3*angle n p) ≠ 0 := by
  intro h
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp h
  have hn : n ≠ 0 := by intro e; simp [e] at hi
  unfold angle at hk
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp at hk
  have e : (3:ℝ)*p = (n:ℝ)^2*k := by
    rw [mul_comm _ (k:ℝ)]
    exact hk.symm
  have ei : (3:ℤ)*p = (n:ℤ)^2*k := by exact_mod_cast e
  apply obstruction n p lo hi hu
  have hd : (n:ℤ)^2 ∣ 3*p := ⟨k,ei⟩
  exact_mod_cast hd

theorem productReturn (n p : ℕ) (lo : n^2 < p) (hi : p < 3*n^2)
    (hu : MirrorSix.unit6 p) (w : List Bool) (t : ℝ) (ht : t = angle n p)
    (hp : plane (run w (v (sin t) (Y t) (Z t)))) :
    run w (v (sin t) (Y t) (Z t)) = v (sin t) (Y t) (Z t) ∨
    run w (v (sin t) (Y t) (Z t)) = v (Z t) (sin t) (Y t) ∨
    run w (v (sin t) (Y t) (Z t)) = v (Y t) (Z t) (sin t) := by
  apply returns _ _ _ _ (by unfold Y Z;ring) _ hp
  intro h
  have e := cubic t
  rw [h,ht] at e
  exact regular n p lo hi hu (by linarith)

theorem twoReturns (a b x y u w : ℝ) (h : a*x+b*y=0) (k : a*u+b*w=0)
    (tilt : a ≠ 0 ∨ b ≠ 0) : x*w-y*u=0 := by
  rcases tilt with ha|hb
  · apply mul_left_cancel₀ ha
    linear_combination w*h-y*k
  · apply mul_left_cancel₀ hb
    linear_combination x*k-u*h

theorem axisLoss (x y z : ℝ) :
    v x y z + v x (-y) (-z) + v (-x) y (-z) + v (-x) (-y) z = 0 := by
  ext <;> simp [v]

theorem synthetic (x y z : ℝ) :
    v x y z + run [false,true,false] (v x y z) + run [false,false,true] (v x y z) +
      run [true,false,false] (v x y z) = 0 := by
  simp only [run,turn,Bool.false_eq_true,↓reduceIte,cycle,step]
  exact axisLoss x y z

theorem thirdTurn (t : ℝ) :
    act rotor (v (sin t) (Y t) (Z t)) =
    v (sin (t+2*π/3)) (Y (t+2*π/3)) (Z (t+2*π/3)) := by
  rw [cycle,show 2*π/3=π-π/3 by ring]
  unfold Y Z
  rw [sin_add,cos_add,sin_pi_sub,cos_pi_sub,sin_pi_div_three,cos_pi_div_three]
  have h := Real.sq_sqrt (by norm_num : (3:ℝ) ≥ 0)
  congr 1 <;> ring_nf <;> rw [h] <;> ring

theorem fiber (V : Finset ℕ) (f : ℕ → ℕ → ℝ) (a p : ℕ) (ha : 0<a)
    (bound : ∀ b ∈ V, |f a b| ≤ 2) :
    |∑ b ∈ V, if a*b=p then f a b else 0| ≤ 2 := by
  by_cases h : ∃ b ∈ V, a*b=p
  · obtain ⟨b,hb,rfl⟩ := h
    simp only [Nat.mul_right_inj ha.ne', Finset.sum_ite_eq', ite_eq_left hb]
    exact bound b hb
  · push Not at h
    rw [Finset.sum_eq_zero (fun b hb => ite_eq_right (h b hb))]
    norm_num

theorem twoCost (V : Finset ℕ) (f : ℕ → ℕ → ℝ) (p q : ℕ)
    (pos : ∀ a ∈ V, 0<a) (bound : ∀ a ∈ V, ∀ b ∈ V, |f a b| ≤ 2) :
    |∑ a ∈ V, ∑ b ∈ V, if a*b=p ∨ a*b=q then f a b else 0| ≤ 4*(V.card:ℝ) := by
  let g : ℕ → ℕ → ℝ := fun a b => if a*b=p then 0 else f a b
  have e (a b : ℕ) : (if a*b=p ∨ a*b=q then f a b else 0) =
      (if a*b=p then f a b else 0) + (if a*b=q then g a b else 0) := by
    unfold g
    split_ifs <;> simp_all
  rw [show 4*(V.card:ℝ) = ∑ _a ∈ V, (4:ℝ) by simp [mul_comm]]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro a ha
  simp only [e, Finset.sum_add_distrib]
  have hg : ∀ b ∈ V, |g a b| ≤ 2 := by
    intro b hb
    unfold g
    split
    · norm_num
    · exact bound a ha b hb
  refine (abs_add_le _ _).trans ?_
  linarith [fiber V f a p (pos a ha) (bound a ha),fiber V g a q (pos a ha) hg]

end SpinReturn
#print axioms SpinReturn.fiber
#print axioms SpinReturn.twoCost
#print axioms SpinReturn.synthetic
#print axioms SpinReturn.twoReturns
#print axioms SpinReturn.axisLoss
#print axioms SpinReturn.thirdTurn
#print axioms SpinReturn.conjugateAxis
#print axioms SpinReturn.step
#print axioms SpinReturn.distinct
#print axioms SpinReturn.advance
#print axioms SpinReturn.orbit
#print axioms SpinReturn.cut
#print axioms SpinReturn.returns
#print axioms SpinReturn.cubic
#print axioms SpinReturn.obstruction
#print axioms SpinReturn.regular
#print axioms SpinReturn.productReturn
