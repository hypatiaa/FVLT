import Delayed

def negRow (v : List Int) := pos v - raw v
def energy (v : List Int) := (v.map fun a => a*a).sum
def N (x : Nat) := (total negRow x).toNat
def G (x : Nat) := (total gap x).toNat

theorem energyPos (v : List Int) : 0 ≤ energy v := by
  unfold energy
  induction v with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Int.add_nonneg (sq a) ih

theorem negLe (v : List Int) : negRow v ≤ energy v := by
  have h := energyPos v
  have s := sq v.sum
  unfold negRow pos raw
  unfold energy at *
  omega

theorem height (m n : Nat) :
    let a := ((List.range n).filter fun i => i*i ≤ m).length - 1
    a*a ≤ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append]
    by_cases h : n*n ≤ m
    · simp [h]
      have he := List.length_filter_le (fun i : Nat => decide (i*i ≤ m)) (List.range n)
      rw [List.length_range] at he
      exact Nat.le_trans (Nat.mul_le_mul he he) h
    · simpa [h] using ih

theorem weight (d : Nat) : mu d = 0 ∨ mu d = 1 ∨ mu d = -1 := by
  have powers (n : Nat) : (-1:Int)^n = 1 ∨ (-1:Int)^n = -1 := by
    induction n with
    | zero => simp
    | succ n ih => rcases ih with h|h <;> simp [Int.pow_succ,h]
  unfold mu
  dsimp only
  split
  · exact Or.inl rfl
  · exact Or.inr (powers _)

theorem kernelCap : ∀ i : Fin 72, K i.val * K i.val ≤ 25 := by decide +kernel

theorem termCap (d e t : Nat) :
    let z := mu d * mu e * K (t%72)
    z*z ≤ 25 := by
  have h := kernelCap ⟨t%72, Nat.mod_lt _ (by decide)⟩
  have he : -(K (t%72)) * -(K (t%72)) = K (t%72) * K (t%72) := by grind
  rcases weight d with a|a|a <;> rcases weight e with b|b|b <;>
    simp [a,b,he,Int.neg_mul,Int.mul_neg] <;> exact h

theorem sumCap {α : Type} (s : List α) (f : α → Int) (c : Int)
    (h : ∀ i, f i ≤ c) : (s.map f).sum ≤ (s.length : Int)*c := by
  induction s with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    have := h a
    omega

theorem squareCap (x h : Nat) (ds : List Nat) :
    (ds.map fun d =>
      let v := (ds.filter fun e => d < e && h < d*e).map fun e =>
        mu d * mu e * K ((6*x/(d*e))%72)
      energy v).sum ≤ (ds.length:Int)*((ds.length:Int)*25) := by
  apply sumCap
  intro d
  unfold energy
  simp only [List.map_map, Function.comp_def]
  apply Int.le_trans (sumCap _ _ 25 (fun e => termCap d e (6*x/(d*e))))
  have he := List.length_filter_le (fun e => decide (d < e) && decide (h < d*e)) ds
  omega

theorem energyBound (x : Nat) : total energy x ≤ 75*(x:Int) := by
  let h := ((List.range (3*x+1)).filter fun a => a*a ≤ 3*x).length - 1
  let ds := (List.range (h+1)).filter fun d => mu d != 0
  have hd : ds.length ≤ h := by
    have aux (n : Nat) : ((List.range (n+1)).filter fun d => mu d != 0).length ≤ n := by
      induction n with
      | zero => decide
      | succ n ih =>
        rw [List.range_succ,List.filter_append,List.length_append]
        have := List.length_filter_le (fun d => mu d != 0) [n+1]
        simp only [List.length_cons,List.length_nil] at this
        omega
    exact aux h
  have hh : h*h ≤ 3*x := height _ _
  have hn := Nat.le_trans (Nat.mul_le_mul hd hd) hh
  unfold total rows
  rw [List.map_map]
  apply Int.le_trans (squareCap x h ds)
  rw [← Int.mul_assoc, ← Int.natCast_mul]
  omega

theorem negativeBudget (x : Nat) : N x ≤ 75*x := by
  have h := Int.le_trans (monoTotal negRow energy negLe x) (energyBound x)
  unfold N
  omega

theorem lost (v : List Int) : phase v ≤ net v + negRow v := by
  have hp : 0 ≤ pos v := by unfold pos; omega
  have hn : 0 ≤ negRow v := by unfold negRow pos; omega
  have ht := (trim v).1
  unfold phase net gap
  dsimp only
  split
  · unfold negRow
    omega
  · let w := v.filter (· != 0)
    let n := w.length / 2
    have e := congrArg List.sum (List.take_append_drop n w)
    rw [List.sum_append] at e
    have h := e.trans ht
    have a := alg (w.take n).sum (w.drop n).sum (energy v)
    rw [h] at a
    unfold raw energy at *
    have b := sq ((w.take n).sum - (w.drop n).sum)
    unfold negRow at *
    unfold raw at *
    apply Int.le_trans a
    dsimp [n,w] at *
    omega
where
  alg (l r q : Int) :
      Int.ofNat (2*l*l+2*r*r-q).toNat ≤
        (↑(((l+r)*(l+r)-q+(l-r)*(l-r)).toNat) : Int) := by
    have he : (l+r)*(l+r)-q+(l-r)*(l-r) = 2*l*l+2*r*r-q := by grind
    rw [he]
    exact Int.le_refl _

theorem clippingCost (x : Nat) : P x ≤ delayed x + N x := by
  have h := monoTotal phase (fun v => net v + negRow v) lost x
  have he : total (fun v => net v + negRow v) x = total net x + total negRow x := by
    unfold total
    induction rows x with
    | nil => simp
    | cons a t ih => simp only [List.map_cons,List.sum_cons]; omega
  rw [he] at h
  unfold P delayed N
  omega

theorem signedFloor (x : Nat) : 0 ≤ B x + total negRow x := by
  rw [actual]
  unfold total
  induction rows x with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons]
    have h : 0 ≤ raw a + negRow a := by unfold negRow pos; omega
    omega

theorem gapCost (x : Nat) : G x ≤ delayed x + N x := by
  have := signedFloor x
  unfold G delayed N
  rw [netSum]
  omega

theorem addUniform {f g : Nat → Nat} (hf : Uniform f) (hg : Uniform g) :
    Uniform (fun x => f x + g x) := by
  intro k hk
  obtain ⟨c,hc⟩ := hf k hk
  obtain ⟨d,hd⟩ := hg k hk
  refine ⟨2^k * (c+d), ?_⟩
  intro x hx
  rw [Nat.mul_assoc]
  by_cases h : f x ≤ g x
  · apply Nat.le_trans (Nat.pow_le_pow_left (show f x + g x ≤ 2*g x by omega) k)
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (hd x hx) (Nat.mul_le_mul_right _ (by omega)))
  · apply Nat.le_trans (Nat.pow_le_pow_left (show f x + g x ≤ 2*f x by omega) k)
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (hc x hx) (Nat.mul_le_mul_right _ (by omega)))

theorem refundUniform : Uniform N := by
  intro k _
  refine ⟨75^k, ?_⟩
  intro x hx
  apply Nat.le_trans (Nat.pow_le_pow_left (negativeBudget x) k)
  rw [Nat.mul_pow,Nat.pow_succ x]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hx)

theorem clippingEquiv : Uniform P ↔ Uniform delayed :=
  ⟨down (fun x => (delayedBounds x).2),
   fun h => down clippingCost (addUniform h refundUniform)⟩

theorem gapCriterion : Uniform delayed ↔ Uniform T ∧ Uniform G := by
  constructor
  · exact fun h => ⟨delayedTransfer h,down gapCost (addUniform h refundUniform)⟩
  · rintro ⟨ht,hg⟩
    apply down _ (addUniform ht hg)
    intro x
    unfold delayed T G
    rw [netSum]
    omega

theorem uncovered : Uniform (fun x => G x - N x) ↔ Uniform G :=
  ⟨fun h => down (fun x => by omega) (addUniform h refundUniform),
   down (fun x => Nat.sub_le _ _)⟩

set_option maxHeartbeats 4000000 in
theorem failure41 : B 41 = -10 ∧ N 41 = 10 ∧ G 41 = 36 ∧ delayed 41 = 26 := by
  decide +kernel

#print axioms negativeBudget
#print axioms clippingCost
#print axioms clippingEquiv
#print axioms gapCriterion
#print axioms uncovered
#print axioms failure41

