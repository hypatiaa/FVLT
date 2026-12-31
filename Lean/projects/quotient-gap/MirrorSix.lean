import SkyMirror

namespace MirrorSix

def unit6 (p : ℕ) := p%6=1 ∨ p%6=5

theorem square (n : ℕ) : (4*n^2)%6 = if n%3=0 then 0 else 4 := by
  let k := n/3
  have hn : n=3*k ∨ n=3*k+1 ∨ n=3*k+2 := by unfold k; omega
  rcases hn with h|h|h
  · have e : 4*n^2=6*(6*k^2) := by rw [h]; ring
    split <;> omega
  · have e : 4*n^2=6*(6*k^2+4*k)+4 := by rw [h]; ring
    split <;> omega
  · have e : 4*n^2=6*(6*k^2+8*k+2)+4 := by rw [h]; ring
    split <;> omega

theorem swap (n p q : ℕ) (h : SkyMirror.mirrored n p q) (hp : unit6 p) :
    (n%3=0 → p%6+q%6=6) ∧
    (n%3≠0 → q%6=if p%6=1 then 3 else 5) := by
  unfold SkyMirror.mirrored at h
  unfold unit6 at hp
  have e := square n
  split at e <;> constructor <;> intro <;> first | omega | split <;> omega

theorem product (a b : ℕ) (ha : unit6 a) (hb : unit6 b) :
    unit6 (a*b) ∧ ((a*b)%6=1 ↔ a%6=b%6) := by
  unfold unit6 at *
  rw [Nat.mul_mod]
  rcases ha with h|h <;> rcases hb with k|k <;> rw [h,k] <;> decide

theorem eligible (n a b q : ℕ) (h : SkyMirror.mirrored n (a*b) q)
    (ha : unit6 a) (hb : unit6 b) :
    unit6 q ↔ n%3=0 ∨ a%6≠b%6 := by
  obtain ⟨hp,he⟩ := product a b ha hb
  obtain ⟨hs,ht⟩ := swap n _ _ h hp
  unfold unit6 at *
  by_cases hn : n%3=0
  · specialize hs hn
    omega
  · specialize ht hn
    split at ht <;> omega

theorem higher (n a b c d j : ℕ) (hn : n%3≠0)
    (ha : unit6 a) (hb : unit6 b) (hc : unit6 c) (hd : unit6 d)
    (same : a%6=b%6) :
    ¬ Nat.ModEq (6*2^j) (a*b+c*d) (4*n^2) := by
  intro h
  have e : Nat.ModEq 6 (a*b+c*d) (4*n^2) := h.of_dvd (dvd_mul_right 6 _)
  change (a*b+c*d)%6=(4*n^2)%6 at e
  rw [square,ite_eq_right hn] at e
  have x := (product a b ha hb).2.mpr same
  have y := (product c d hc hd).1
  unfold unit6 at y
  omega

theorem poles : SkyLift.cusp 1 = 1/4 ∧ SkyLift.cusp (-1) = -3/4 := by
  norm_num [SkyLift.cusp]

theorem twice (u : ℂ) :
    (((u-1/2)^2-3/4)^2-3/4)+1/2 = u-2*u^3+u^4 := by
  ring

theorem lowMirror (n a b c d : ℕ) (ha : n < a) (hb : n < b)
    (hc : n < c) (hd : n < d) : 2*n^2 < a*b+c*d := by
  rw [pow_two,two_mul]
  exact Nat.add_lt_add (Nat.mul_lt_mul_of_lt_of_lt ha hb) (Nat.mul_lt_mul_of_lt_of_lt hc hd)

end MirrorSix
#print axioms MirrorSix.poles
#print axioms MirrorSix.twice
#print axioms MirrorSix.lowMirror
#print axioms MirrorSix.square
#print axioms MirrorSix.swap
#print axioms MirrorSix.product
#print axioms MirrorSix.eligible
#print axioms MirrorSix.higher
