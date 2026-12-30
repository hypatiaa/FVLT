import Mathlib

namespace MixedProbe

def a (z : ℤ) : ℤ := if 16 < |z| ∧ |z| ≤ 32 then 1 else 0
def b (z : ℤ) : ℤ := if 32 < |z| ∧ |z| ≤ 64 then 1 else 0
def m (z : ℤ) : ℤ := if 32 < |z| then 1 else 0
def A (w : List ℤ) := (w.map a).sum
def B (w : List ℤ) := (w.map b).sum
def M (w : List ℤ) := (w.map m).sum

-- Each head contributes its offset to all later high events.
def F : List ℤ → ℤ
  | [] => 0
  | z :: w => 5*m z + (2*a z + 8*b z)*M w + F w
def R (w : List ℤ) := F w.reverse
def D (w : List ℤ) := F (w ++ [65]) - F w
def margin (w : List ℤ) := A w ^ 2 - 4 * B w ^ 2
def readout (w : List ℤ) := (M w, F w, R w, D w)

theorem join (u v : List ℤ) :
    F (u ++ v) = F u + F v + (2*A u + 8*B u)*M v := by
  induction u with
  | nil => simp [A,B,F]
  | cons z u ih =>
    simp only [List.cons_append, F, ih]
    simp [A,B,M]
    ring

theorem mixed (w : List ℤ) :
    F w + R w = 2*A w*M w + 10*M w + 8*(M w-1)*B w := by
  induction w with
  | nil => simp [A,B,M,F,R]
  | cons z w ih =>
    have ha : a z * m z = 0 := by unfold a m; split_ifs <;> omega
    have hb : b z * m z = b z := by unfold b m; split_ifs <;> omega
    unfold R at *
    rw [List.reverse_cons, join]
    simp [A,B,M,F] at ih ⊢
    linear_combination ih - 2*ha - 8*hb

theorem probe (w : List ℤ) : D w = 2*A w + 8*B w + 5 := by
  have h : m 65 = 1 := by decide
  unfold D
  rw [join]
  simp [F,M,h]
  ring

def eightB (w : List ℤ) := M w * (D w + 5) - F w - R w
def twoA (w : List ℤ) := D w - eightB w - 5

theorem counts (w : List ℤ) : eightB w = 8*B w ∧ twoA w = 2*A w := by
  have h : eightB w = 8*B w := by
    unfold eightB
    rw [probe]
    linear_combination -(mixed w)
  exact ⟨h, by unfold twoA; rw [h, probe]; ring⟩

theorem decode (w : List ℤ) :
    4 * twoA w ^ 2 - eightB w ^ 2 = 16 * margin w := by
  rw [(counts w).1, (counts w).2]
  unfold margin
  ring

theorem initial_collision :
    let u : List ℤ := [32,-24,-79,75]
    let v : List ℤ := [64,-68,-14,12]
    (M u,F u,R u) = (M v,F v,R v) ∧ margin u = 4 ∧ margin v = -4 ∧
      D u = 9 ∧ D v = 13 := by
  decide +kernel

theorem same_weight :
    let u : List ℤ := [40,-30,-72,63]
    let v : List ℤ := [41,-32,-69,59]
    readout u = readout v ∧ margin u = margin v ∧ u.sum = 1 ∧ v.sum = -1 := by
  decide +kernel

theorem same_triple_after :
    let u : List ℤ := [-16,-9,54,-78]
    let v : List ℤ := [-64,68,14,-12]
    readout u = readout v ∧ u.sum = -49 ∧ v.sum = 6 := by
  decide +kernel

-- Two fresh list positions per step. All entries are class 3.
def blocks (t : ℤ) : ℕ → List ℤ
  | 0 => []
  | n+1 => 65 :: t :: blocks t n

theorem totals (t : ℤ) (ht : |t| = 65) (n : ℕ) :
    A (blocks t n) = 0 ∧ B (blocks t n) = 0 ∧ M (blocks t n) = 2*n ∧
    F (blocks t n) = 10*n ∧ (blocks t n).sum = (65+t)*n := by
  induction n with
  | zero => simp [blocks,A,B,M,F]
  | succ n ih =>
    rcases ih with ⟨h1,h2,h3,h4,h5⟩
    unfold A at h1
    unfold B at h2
    unfold M at h3
    simp only [blocks,A,B,M,F,List.map_cons,List.sum_cons,h1,h2,h3,h4,h5]
    norm_num [a,b,m,ht]
    refine ⟨?_, ?_, ?_⟩ <;> ring

theorem constant_read (t : ℤ) (ht : |t| = 65) (n : ℕ) :
    readout (blocks t n) = (2*(n:ℤ),10*(n:ℤ),10*(n:ℤ),5) := by
  obtain ⟨ha,hb,hm,hf,_⟩ := totals t ht n
  have h := mixed (blocks t n)
  rw [ha,hb,hm,hf] at h
  unfold readout
  rw [probe,ha,hb,hm,hf,show R (blocks t n) = 10*(n:ℤ) by linarith]
  norm_num

theorem unbounded_lifts (k : ℕ) :
    let u := blocks 65 (k+1)
    let v := blocks (-65) (k+1)
    readout u = readout v ∧ v.sum = 0 ∧ (k:ℤ)*(2*(k+1)) < u.sum ^ 2 := by
  dsimp only
  rw [constant_read 65 (by decide),constant_read (-65) (by decide),
      (totals 65 (by decide) (k+1)).2.2.2.2,(totals (-65) (by decide) (k+1)).2.2.2.2]
  norm_num
  nlinarith [sq_nonneg (k:ℤ)]

theorem polarity (s t : ℤ) : (s+t)^2 - (s-t)^2 = 4*t*s := by
  ring

end MixedProbe

#print axioms MixedProbe.join
#print axioms MixedProbe.mixed
#print axioms MixedProbe.probe
#print axioms MixedProbe.counts
#print axioms MixedProbe.decode
#print axioms MixedProbe.initial_collision
#print axioms MixedProbe.same_weight
#print axioms MixedProbe.same_triple_after
#print axioms MixedProbe.totals
#print axioms MixedProbe.constant_read
#print axioms MixedProbe.unbounded_lifts
#print axioms MixedProbe.polarity
