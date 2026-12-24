import Gram900
namespace AtomAtlas
open Gram900 RouteWitness
noncomputable section
set_option maxHeartbeats 1600000
def g (m t : ℕ) := Nat.gcd t (2*m)
theorem twoChoices (m t : ℕ) (hm : 0 < m) :
    g m t = Nat.gcd t m ∨ g m t = 2*Nat.gcd t m := by
  have a : Nat.gcd t m ∣ g m t :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right t m) 2)
  have b : g m t ∣ 2*Nat.gcd t m := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2) (Nat.gcd_dvd_right _ _)
  obtain ⟨k,hk⟩ := a
  rw [hk,mul_comm 2] at b
  have p : 0 < Nat.gcd t m := Nat.gcd_pos_of_pos_right _ hm
  have q := (Nat.dvd_prime Nat.prime_two).mp (Nat.dvd_of_mul_dvd_mul_left p b)
  rcases q with rfl|rfl <;> simp [hk,mul_comm]

theorem classify (m t : ℕ) (hm : 0 < m) :
    let u := Nat.gcd t m
    (2*u ∣ m ∧ g m t = u ∧ g m (t+m) = u) ∨
    (¬ 2*u ∣ m ∧ ((g m t = u ∧ g m (t+m) = 2*u) ∨
      (g m t = 2*u ∧ g m (t+m) = u))) := by
  let u := Nat.gcd t m
  have up : 0 < u := Nat.gcd_pos_of_pos_right _ hm
  have l := twoChoices m t hm
  have r := twoChoices m (t+m) hm
  rw [Nat.gcd_add_self_left] at r
  have a : 2*u ∣ t ↔ g m t = 2*u := by
    constructor
    · intro h
      have z : 2*u ∣ g m t := Nat.dvd_gcd h (Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_right t m))
      rcases l with e|e
      · have le := Nat.le_of_dvd (show 0 < g m t by unfold g;exact Nat.gcd_pos_of_pos_right _ (by omega)) z
        unfold u at *;omega
      · exact e
    · intro h
      rw [← h];exact Nat.gcd_dvd_left _ _
  have b : 2*u ∣ t+m ↔ g m (t+m) = 2*u := by
    constructor
    · intro h
      have z : 2*u ∣ g m (t+m) := Nat.dvd_gcd h (Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_right t m))
      rcases r with e|e
      · have le := Nat.le_of_dvd (show 0 < g m (t+m) by unfold g;exact Nat.gcd_pos_of_pos_right _ (by omega)) z
        unfold u at *;omega
      · exact e
    · intro h
      rw [← h];exact Nat.gcd_dvd_left _ _
  have impossible (x : 2*u ∣ t) (y : 2*u ∣ m) : False := by
    have le := Nat.le_of_dvd up (Nat.dvd_gcd x y)
    omega
  have either (h : ¬ 2*u ∣ m) : 2*u ∣ t ∨ 2*u ∣ t+m := by
    obtain ⟨i,ei⟩ := (show u ∣ t from Nat.gcd_dvd_left _ _)
    obtain ⟨j,ej⟩ := (show u ∣ m from Nat.gcd_dvd_right _ _)
    have odd : ¬ 2 ∣ j := by
      intro z
      exact h (ej.symm ▸ (show 2*u ∣ u*j by rw [mul_comm 2];exact Nat.mul_dvd_mul_left u z))
    rw [ei,ej,← mul_add,mul_comm 2 u]
    exact (show 2 ∣ i ∨ 2 ∣ i+j by omega).imp (Nat.mul_dvd_mul_left u) (Nat.mul_dvd_mul_left u)
  by_cases h : 2*u ∣ m
  · have no := fun z => impossible z h
    have no' := mt (Nat.dvd_add_iff_left h).mpr no
    exact Or.inl ⟨h,l.resolve_right (mt a.mpr no),r.resolve_right (mt b.mpr no')⟩
  · have notBoth : ¬(2*u ∣ t ∧ 2*u ∣ t+m) := fun z => h ((Nat.dvd_add_iff_right z.1).mpr z.2)
    rcases either h with z|z
    · exact Or.inr ⟨h,Or.inr ⟨a.mp z,r.resolve_right (fun v => notBoth ⟨z,b.mpr v⟩)⟩⟩
    · exact Or.inr ⟨h,Or.inl ⟨l.resolve_right (fun v => notBoth ⟨a.mpr v,z⟩),b.mp z⟩⟩

def best (m d : ℕ) : ℝ := if 2*d ∣ m then 1 else if d ∣ m then 2 else -2
def term (m t : ℕ) (f : ℕ → ℝ) := -2*f (g m t)*f (g m (t+m))
def ceilingTerm (m t : ℕ) : ℝ := if g m t = g m (t+m) then -2 else 8
def bounded (f : ℕ → ℝ) := ∀ d, 1 ≤ |f d| ∧ |f d| ≤ 2
theorem bestBounds (m : ℕ) : bounded (best m) := by
  intro d
  unfold best
  split_ifs <;> norm_num

theorem attains (m t : ℕ) (hm : 0 < m) : term m t (best m) = ceilingTerm m t := by
  have u := Nat.gcd_dvd_right t m
  have p := Nat.gcd_pos_of_pos_right t hm
  have ne : Nat.gcd t m ≠ 2*Nat.gcd t m := by omega
  rcases classify m t hm with ⟨a,b,c⟩|⟨a,bc⟩
  · simp [term,ceilingTerm,b,c,best,a]
  · have no : ¬ 2*(2*Nat.gcd t m) ∣ m := fun h => a (dvd_trans (dvd_mul_left _ _) h)
    rcases bc with ⟨b,c⟩|⟨b,c⟩ <;>
      norm_num [term,ceilingTerm,b,c,best,a,u,no,ne,Ne.symm ne]

theorem upperTerm (m t : ℕ) (f : ℕ → ℝ) (hf : bounded f) :
    term m t f ≤ ceilingTerm m t := by
  have a := hf (g m t)
  have b := hf (g m (t+m))
  unfold term ceilingTerm
  split
  · rename_i h
    rw [← h]
    nlinarith [sq_abs (f (g m t))]
  · have u := mul_le_mul a.2 b.2 (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at u
    nlinarith [neg_le_abs (f (g m t)*f (g m (t+m)))]

def cross (m : ℕ) (ts : List ℕ) (f : ℕ → ℝ) := (ts.map fun t => term m t f).sum
def stays (m : ℕ) (ts : List ℕ) := (ts.filter fun t => decide (g m t = g m (t+m))).length
def changes (m : ℕ) (ts : List ℕ) := (ts.filter fun t => decide (g m t ≠ g m (t+m))).length

theorem extremum (m : ℕ) (ts : List ℕ) (hm : 0 < m) (f : ℕ → ℝ) (hf : bounded f) :
    cross m ts f ≤ cross m ts (best m) ∧
    cross m ts (best m) = 8*(changes m ts : ℝ)-2*(stays m ts : ℝ) := by
  induction ts with
  | nil => simp [cross,changes,stays]
  | cons t ts ih =>
    have a := upperTerm m t f hf
    have e := attains m t hm
    have add (v : ℕ → ℝ) : cross m (t::ts) v = term m t v + cross m ts v := by simp [cross]
    rw [add,add,e,ih.2]
    constructor
    · linarith [ih.1,ih.2]
    · by_cases h : g m t = g m (t+m) <;> simp [ceilingTerm,stays,changes,h] <;> ring

theorem forcedIff (m : ℕ) (ts : List ℕ) (hm : 0 < m) :
    (∀ f, bounded f → cross m ts f < 0) ↔ 4*changes m ts < stays m ts := by
  have e := (extremum m ts hm _ (bestBounds m)).2
  constructor
  · intro h
    have t := h _ (bestBounds m)
    have q : 4*(changes m ts : ℝ) < stays m ts := by linarith
    exact_mod_cast q
  · intro h f hf
    have q : 4*(changes m ts : ℝ) < stays m ts := by exact_mod_cast h
    linarith [(extremum m ts hm f hf).1]

theorem clockScale (c d : ℕ) (ps : List ℕ) : clock (c*d) ps = c*clock d ps := by
  induction ps generalizing d with
  | nil => simp [clock]
  | cons p ps ih => simp only [clock,mul_assoc,ih,mul_add]

theorem scaleClass (m t c : ℕ) : g (c*m) (c*t) = c*g m t := by
  unfold g
  rw [mul_left_comm 2 c, Nat.gcd_mul_left]

theorem scaleTerm (m t c : ℕ) (f v : ℕ → ℝ) (k : ℝ)
    (compat : ∀ d, v (c*d) = k*f d) :
    term (c*m) (c*t) v = k^2 * term m t f := by
  unfold term
  rw [← mul_add,scaleClass,scaleClass,compat,compat]
  ring
#print axioms classify
#print axioms forcedIff
#print axioms scaleTerm
#print axioms clockScale
end
end AtomAtlas
namespace AtomAtlas
open RouteWitness
noncomputable section
theorem scaleCross (m c : ℕ) (ts : List ℕ) (f v : ℕ → ℝ) (k : ℝ)
    (compat : ∀ d, v (c*d) = k*f d) :
    cross (c*m) (ts.map (c*·)) v = k^2 * cross m ts f := by
  induction ts with
  | nil => simp [cross]
  | cons t ts ih =>
    simp only [cross,List.map_cons,List.sum_cons,scaleTerm m t c f v k compat,mul_add] at *
    rw [ih]

theorem prefixShift (ps qs : List ℕ) (d : ℕ) :
    clock d (ps++qs) = clock d ps + clock (d*ps.prod) qs := by
  induction ps generalizing d with
  | nil => simp [clock]
  | cons p ps ih => simp only [List.cons_append,clock,ih,List.prod_cons,mul_assoc,add_assoc]

theorem subbox (d n c : ℕ) (h : d ∣ n) : c*d ∣ c*n := Nat.mul_dvd_mul_left c h
theorem scaledOrder (a b c : ℕ) (hc : 0 < c) :
    c*a ∣ c*b ↔ a ∣ b :=
  ⟨Nat.dvd_of_mul_dvd_mul_left hc, Nat.mul_dvd_mul_left c⟩

theorem anchor : stays 450 RoutePhase.lows = 5 ∧ changes 450 RoutePhase.lows = 1 := by decide
theorem anchorSharp : cross 450 RoutePhase.lows (best 450) = -2 := by
  rw [(extremum 450 RoutePhase.lows (by decide) (best 450) (bestBounds 450)).2,anchor.1,anchor.2]
  norm_num
#print axioms scaleCross
#print axioms prefixShift
#print axioms anchorSharp
end
end AtomAtlas
