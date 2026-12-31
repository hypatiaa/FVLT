import FiveLane
noncomputable section
namespace SparseArea
open FiveLane

def table : List V → List ℝ
  | [] => []
  | x::xs => xs.map (area x) ++ table xs

theorem row (x : V) (xs : List V) : (xs.map (area x)).sum = area x xs.sum := by
  induction xs with
  | nil => simp [area]
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons, ih, List.sum_cons]
    simp only [area, Pi.add_apply]
    ring

theorem total (xs : List V) : (table xs).sum = sweep xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [table,List.sum_append,row,ih,sweep]

theorem count (xs : List V) :
    2 * (table xs).length + xs.length = xs.length ^ 2 := by
  induction xs with
  | nil => simp [table]
  | cons x xs ih =>
    rw [table,List.length_append,List.length_map,List.length_cons]
    nlinarith

def unitStep (x : V) := evenMass x + oddMass x ≤ 1

theorem entries (xs : List V) (h : ∀ x ∈ xs, unitStep x) :
    ∀ a ∈ table xs, |a| ≤ 1 := by
  induction xs with
  | nil => simp [table]
  | cons x xs ih =>
    intro a ha
    rw [table,List.mem_append] at ha
    rcases ha with ha|ha
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
      have hx := h x (by simp)
      have hy' := h y (by simp [hy])
      unfold unitStep at hx hy'
      have pos (z : V) : 0 ≤ evenMass z ∧ 0 ≤ oddMass z := by
        unfold evenMass oddMass
        constructor <;> positivity
      refine (pairBound x y).trans ?_
      have m := mul_le_mul hx hy' (add_nonneg (pos y).1 (pos y).2) zero_le_one
      nlinarith [mul_nonneg (pos x).1 (pos y).1, mul_nonneg (pos x).2 (pos y).2]
    · exact ih (fun z hz => h z (by simp [hz])) a ha

def options (xs : List V) : List ℝ :=
  if table xs = [] then [0] else (table xs).map (fun a => (table xs).length * a)

theorem nonempty (xs : List V) : 0 < (options xs).length := by
  unfold options
  split
  · simp
  · rw [List.length_map]; exact List.length_pos_iff.mpr (by assumption)

theorem unbiased (xs : List V) :
    (options xs).sum = (options xs).length * sweep xs := by
  unfold options
  rw [← total]
  split
  · simp [*]
  · rw [List.length_map, List.sum_map_mul_left]; simp

def avg (xs : List ℝ) (f : ℝ → ℝ) := (xs.map f).sum / xs.length

theorem step (xs : List V) (h : ∀ x ∈ xs, unitStep x) (z c : ℝ) :
    avg (options xs) (fun a => (z+a-sweep xs)^2+c) ≤ z^2 + ((table xs).length:ℝ)^2 + c := by
  have bound : ∀ a ∈ options xs, |a| ≤ (table xs).length := by
    intro a ha
    unfold options at ha
    split at ha
    · simp at ha; simp [ha]
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (by positivity) (entries xs h b hb)
  have aux (l : List ℝ) (hl : ∀ a ∈ l, |a| ≤ (table xs).length) :
      (l.map (fun a => (z+a-sweep xs)^2+c)).sum ≤
      l.length * ((z-sweep xs)^2+((table xs).length:ℝ)^2+c) +
        2*(z-sweep xs)*l.sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := pow_le_pow_left₀ (abs_nonneg _) (hl a (by simp)) 2
      rw [sq_abs] at ha
      have ht := ih (fun b hb => hl b (by simp [hb]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith
  have hp : (0:ℝ) < (options xs).length := by exact_mod_cast nonempty xs
  unfold avg
  rw [div_le_iff₀ hp]
  have t := aux _ bound
  rw [unbiased] at t
  linarith [mul_nonneg hp.le (sq_nonneg (sweep xs))]
theorem mono (l : List ℝ) (f g : ℝ → ℝ) (h : ∀ x, f x ≤ g x) : avg l f ≤ avg l g := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons]; exact add_le_add (h a) ih

def sample : List (List V) → (ℝ → ℝ) → ℝ
  | [], f => f 0
  | b::bs, f => avg (options b) (fun a => sample bs (fun y => f (a+y)))

def legal (K : ℝ) (bs : List (List V)) :=
  ∀ b ∈ bs, (b.length:ℝ) ≤ K ∧ ∀ x ∈ b, unitStep x

theorem cost (b : List V) (K : ℝ) (h : (b.length:ℝ) ≤ K) :
    ((table b).length:ℝ)^2 ≤ b.length * K^3 / 4 := by
  have hc : 2 * ((table b).length:ℝ) + b.length = (b.length:ℝ)^2 := by
    exact_mod_cast count b
  have h1 : 2 * ((table b).length:ℝ) ≤ (b.length:ℝ)^2 := by linarith [(show (0:ℝ) ≤ b.length by positivity)]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 3)
    (show (0:ℝ) ≤ b.length by positivity)
  linarith

theorem moment (K : ℝ) (bs : List (List V)) (h : legal K bs) (f : ℝ → ℝ) (z : ℝ)
    (hf : ∀ y, f y ≤ (z+y-(bs.map sweep).sum)^2) :
    sample bs f ≤ z^2 + bs.flatten.length * K^3 / 4 := by
  induction bs generalizing f z with
  | nil => simpa [sample] using hf 0
  | cons b bs ih =>
    obtain ⟨hb,hu⟩ := h b (by simp)
    have ht : legal K bs := fun a ha => h a (by simp [ha])
    rw [sample]
    refine (mono _ _ (fun a => (z+a-sweep b)^2 + bs.flatten.length * K^3/4) ?_).trans ?_
    · intro a
      apply ih ht _ (z+a-sweep b)
      intro y
      refine (hf (a+y)).trans ?_
      simp only [List.map_cons,List.sum_cons]
      exact le_of_eq (by ring)
    · refine (step b hu z _).trans ?_
      rw [List.flatten_cons,List.length_append,Nat.cast_add]
      linarith [cost b K hb]

def estimate (bs : List (List V)) (q y : ℝ) := q + sweep (bs.map List.sum) + y

theorem sparse (K n : ℝ) (bs : List (List V)) (q : ℝ) (h : legal K bs)
    (hk : K^3 ≤ n) (hn : (bs.flatten.length:ℝ) ≤ n)
    (f : ℝ → ℝ) (hf : ∀ y, f y ≤ (estimate bs q y - (q+sweep bs.flatten))^2) :
    sample bs f ≤ n^2/4 := by
  refine (moment K bs h f 0 ?_).trans ?_
  · intro y
    refine (hf y).trans ?_
    rw [estimate,blocks]
    exact le_of_eq (by ring)
  · have h1 := mul_le_mul_of_nonneg_left hk (show (0:ℝ) ≤ bs.flatten.length by positivity)
    have h2 := mul_le_mul_of_nonneg_right hn (show 0 ≤ n by exact le_trans (by positivity) hn)
    linarith

theorem scale (bs : List (List V)) (f : ℝ → ℝ) (r : ℝ) :
    sample bs (fun x => r * f x) = r * sample bs f := by
  induction bs generalizing f with
  | nil => simp [sample]
  | cons b bs ih =>
    rw [sample, sample]
    unfold avg
    simp only [ih, List.sum_map_mul_left, mul_div_assoc]

theorem quarter (K n : ℝ) (bs : List (List V)) (q : ℝ) (h : legal K bs)
    (hk : K^3 ≤ n) (hn : (bs.flatten.length:ℝ) ≤ n) (hp : 0 < n) :
    sample bs (fun y => if n < |estimate bs q y - (q+sweep bs.flatten)| then 1 else 0) ≤ 1/4 := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  rw [← scale, ← mul_div_assoc, mul_one]
  apply sparse K n bs q h hk hn
  intro y
  split
  · rename_i he
    simpa using pow_le_pow_left₀ hp.le he.le 2
  · simp [sq_nonneg]

#print axioms row
#print axioms total
#print axioms count
#print axioms entries
#print axioms nonempty
#print axioms unbiased
#print axioms step
#print axioms mono
#print axioms cost
#print axioms moment
#print axioms sparse
#print axioms scale
#print axioms quarter
end SparseArea
