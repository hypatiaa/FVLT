import Std

/- Finite Bryant–Tupper tests. Lists present finite sets via membership only.
   Cut totals are L1 widths. No floating point and no analytic mean-width axiom. -/
namespace Garden
variable {X : Type}

def Split (f : X → Bool) (s : List X) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, f x ≠ f y

def score (f : X → Bool) (s : List X) : Nat :=
  if s.any (fun x => s.any (fun y => f x != f y)) then 1 else 0

theorem score_pos (f : X → Bool) (s : List X) :
    score f s = 1 ↔ Split f s := by
  simp [score, List.any_eq_true, Split]

theorem bound (f : X → Bool) (s : List X) : score f s ≤ 1 := by
  unfold score
  split <;> decide

def delta (fs : List (X → Bool)) (s : List X) : Nat :=
  (fs.map (fun f => score f s)).sum

theorem extensional (fs : List (X → Bool)) (s t : List X)
    (h : ∀ x, x ∈ s ↔ x ∈ t) : delta fs s = delta fs t := by
  unfold delta
  congr 1
  apply List.map_congr_left
  intro f _
  have e : score f s = 1 ↔ score f t = 1 := by simp only [score_pos, Split,h]
  have := bound f s
  have := bound f t
  omega

def Uniform (s : List X) (q : X → Bool) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, q x = q y

theorem zero_iff (fs : List (X → Bool)) (s : List X) :
    delta fs s = 0 ↔ ∀ q ∈ fs, Uniform s q := by
  induction fs with
  | nil => simp [delta]
  | cons f fs ih =>
    have hf : score f s = 0 ↔ Uniform s f := by
      have e : score f s ≠ 1 ↔ Uniform s f := by
        simp [score_pos, Split, Uniform]
      rw [← e]
      have := bound f s
      omega
    change score f s + delta fs s = 0 ↔ _
    simp [hf, ih]

def Separates (fs : List (X → Bool)) :=
  ∀ x y : X, (∀ f ∈ fs, f x = f y) → x = y

theorem D1 (fs : List (X → Bool)) (sep : Separates fs) (s : List X) :
    delta fs s = 0 ↔ ∀ x ∈ s, ∀ y ∈ s, x = y := by
  rw [zero_iff]
  exact ⟨fun h x hx y hy => sep x y (fun f hf => h f hf x hx y hy),
    fun h f _ x hx y hy => congrArg f (h x hx y hy)⟩

theorem D2 (fs : List (X → Bool)) (a b c : List X) (hb : ∃ z, z ∈ b) :
    delta fs (a ++ c) ≤ delta fs (a ++ b) + delta fs (b ++ c) := by
  induction fs with
  | nil => simp [delta]
  | cons f fs ih =>
    obtain ⟨z,hz⟩ := hb
    have hz' : score f (a ++ b) = 0 → score f (b ++ c) = 0 →
        score f (a ++ c) = 0 := by
      have un (s : List X) : score f s = 0 ↔ Uniform s f := by
        simpa [delta] using zero_iff [f] s
      rw [un,un,un]
      intro hab hbc x hx y hy
      have same (u : X) (hu : u ∈ a ++ c) : f u = f z := by
        rcases List.mem_append.mp hu with ha|hc
        · exact hab u (by simp [ha]) z (by simp [hz])
        · exact hbc u (by simp [hc]) z (by simp [hz])
      exact (same x hx).trans (same y hy).symm
    have := bound f (a ++ c)
    change score f (a ++ c) + delta fs (a ++ c) ≤
      (score f (a ++ b) + delta fs (a ++ b)) + (score f (b ++ c) + delta fs (b ++ c))
    omega

/-- The decoder must work on every history carrying this memory key. -/
theorem decoder_safe {K : Type} (key : X → K) (read : K → Bool)
    (q : X → Bool) (h : ∀ x, read (key x) = q x)
    (s : List X) (same : ∀ x ∈ s, ∀ y ∈ s, key x = key y) :
    Uniform s q := by
  intro x hx y hy
  rw [← h x, ← h y,same x hx y hy]

abbrev Room := Fin 3 × Fin 3 × Fin 3
local instance (p : Room → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (∀ i j k : Fin 3, p (i,j,k))
    ⟨fun h x => h x.1 x.2.1 x.2.2, fun h i j k => h (i,j,k)⟩
set_option maxHeartbeats 4000000
def number (x : Room) := 2^x.1.val * 3^x.2.1.val * 5^x.2.2.val
def a : Room := (1,2,0)
def b : Room := (2,0,1)
def c : Room := (1,1,1)
def d : Room := (0,1,2)
def four := [a,b,c,d]
def moves (x : Room) := [decide (x.1.val > 0), decide (x.1.val < 2),
  decide (x.2.1.val > 0), decide (x.2.1.val < 2), decide (x.2.2.val > 0), decide (x.2.2.val < 2)]
def cuts : List (Room → Bool) := (List.range 6).map fun i x => (moves x)[i]?.getD false
def bits (x : Room) := (decide (x.1.val = 1), decide (x.2.1.val = 1))
/-- Numerator of the horizontal sum in the basis (1,ω), ω² = -1-ω.
    For three equally spaced seats the three anchor offsets sum to zero. -/
def root (i : Nat) : Int × Int :=
  match i % 3 with
  | 0 => (1,0)
  | 1 => (0,1)
  | _ => (-1,-1)
def key (x : Room) : Nat × Int × Int :=
  let u := root x.1.val
  let v := root (1+x.2.1.val)
  let w := root (2+x.2.2.val)
  (x.1.val+x.2.1.val+x.2.2.val,u.1+v.1+w.1,u.2+v.2+w.2)
theorem rooms : four.map number = [18,20,30,75] := by decide
theorem spine : ∀ x : Room, key x = (3,0,0) ↔ x ∈ four := by decide +kernel
theorem loss : delta cuts four = 6 := by decide
theorem twoBits : ∀ x y : Room, key x = key y → bits x = bits y → x = y := by
  decide +kernel
theorem moves_inj : ∀ x y : Room, moves x = moves y → x = y := by decide +kernel
theorem oneBitFails (tag : Room → Bool) :
    ¬ (∀ x y : Room, key x = key y → tag x = tag y → moves x = moves y) := by
  intro h
  have ab := h a b (by decide)
  have ac := h a c (by decide)
  have bc := h b c (by decide)
  have h1 : tag a ≠ tag b := fun he => (by decide : moves a ≠ moves b) (ab he)
  have h2 : tag a ≠ tag c := fun he => (by decide : moves a ≠ moves c) (ac he)
  have h3 : tag b ≠ tag c := fun he => (by decide : moves b ≠ moves c) (bc he)
  cases ha : tag a <;> cases hb : tag b <;> cases hc : tag c <;> simp_all

def corners := [a,b,d]
theorem same_score : delta cuts corners = delta cuts four := by decide
def free (x : Room) := (moves x).all id
theorem lost_answer : corners.any free = false ∧ four.any free = true := by decide
theorem middle : ∀ x : Room, free x = true ↔ x = c := by decide +kernel

theorem moveCutsSeparate : Separates cuts := by
  intro x y h
  have h0 := h (fun u => (moves u)[0]?.getD false) (by simp [cuts]; exact ⟨0, by decide, rfl⟩)
  have h1 := h (fun u => (moves u)[1]?.getD false) (by simp [cuts]; exact ⟨1, by decide, rfl⟩)
  have h2 := h (fun u => (moves u)[2]?.getD false) (by simp [cuts]; exact ⟨2, by decide, rfl⟩)
  have h3 := h (fun u => (moves u)[3]?.getD false) (by simp [cuts]; exact ⟨3, by decide, rfl⟩)
  have h4 := h (fun u => (moves u)[4]?.getD false) (by simp [cuts]; exact ⟨4, by decide, rfl⟩)
  have h5 := h (fun u => (moves u)[5]?.getD false) (by simp [cuts]; exact ⟨5, by decide, rfl⟩)
  apply moves_inj
  simp [moves] at *
  exact ⟨h0,h1,h2,h3,h4,h5⟩

def axis (x : Room) (u v w : Int) : Int :=
  u*x.1.val + v*x.2.1.val + w*x.2.2.val

theorem centroid (u v w : Int) :
    axis a u v w + axis b u v w + axis d u v w = 3 * axis c u v w := by
  change (u*1+v*2+w*0)+(u*2+v*0+w*1)+(u*0+v*1+w*2)=3*(u*1+v*1+w*1)
  omega

/-- Equality of all enclosing projection intervals, including rational
    directions by clearing denominators. The coordinate identity is exact. -/
theorem same_intervals (u v w lo hi : Int) :
    (∀ x ∈ corners, lo ≤ axis x u v w ∧ axis x u v w ≤ hi) ↔
    (∀ x ∈ four, lo ≤ axis x u v w ∧ axis x u v w ≤ hi) := by
  have h := centroid u v w
  simp only [corners,four,List.forall_mem_cons,List.not_mem_nil, false_implies,
    implies_true, and_true]
  omega

def distSq (x y : Room) : Int :=
  ((x.1.val : Int) - y.1.val)^2 + ((x.2.1.val : Int) - y.2.1.val)^2 +
  ((x.2.2.val : Int) - y.2.2.val)^2

theorem triangle : distSq a b = 6 ∧ distSq b d = 6 ∧ distSq d a = 6 := by decide
def deck : List Room :=
  [0,1,2].flatMap fun i => [0,1,2].flatMap fun j =>
    [0,1,2].map fun k => (i,j,k)
def encode (x : Room) := (key x,bits x)
def decode (k : (Nat × Int × Int) × Bool × Bool) :=
  deck.find? fun x => decide (encode x = k)
theorem roundTrip : ∀ x : Room, decode (encode x) = some x := by decide +kernel
theorem recover {Y : Type} (q : Room → Y) (x : Room) :
    (decode (encode x)).map q = some (q x) := by rw [roundTrip]; rfl

theorem safe_bucket {K : Type} (k : X → K) (fs : List (X → Bool))
    (s : List X) (h : ∀ x ∈ s, ∀ y ∈ s, k x = k y)
    (reads : ∀ q ∈ fs, ∃ read : K → Bool, ∀ x, read (k x) = q x) :
    delta fs s = 0 := by
  apply (zero_iff fs s).mpr
  intro q hq
  obtain ⟨r,hr⟩ := reads q hq
  exact decoder_safe k r q hr s h

theorem no_key_only :
    ¬ (∀ q ∈ cuts, ∃ read : (Nat × Int × Int) → Bool, ∀ x, read (key x) = q x) := by
  intro reads
  have h := safe_bucket key cuts four (fun x hx y hy =>
    ((spine x).mpr hx).trans ((spine y).mpr hy).symm) reads
  rw [loss] at h
  contradiction

#print axioms D1
#print axioms zero_iff
#print axioms safe_bucket
#print axioms no_key_only
#print axioms moves_inj
#print axioms middle
#print axioms extensional
#print axioms deck
#print axioms decode
#print axioms roundTrip
#print axioms spine
#print axioms centroid
#print axioms same_score
#print axioms triangle
#print axioms D2
#print axioms moveCutsSeparate
#print axioms twoBits
#print axioms oneBitFails
#print axioms same_intervals
#print axioms recover
#print axioms lost_answer

end Garden
