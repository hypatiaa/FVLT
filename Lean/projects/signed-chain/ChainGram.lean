import TorusSieve
noncomputable section
namespace SignedCut.Scales.Sieve.Gram
open SignedCut.Scales.Dilation

def dot (n : ℕ) (f g : ℕ → ℝ) := ∑ t ∈ Finset.range n, f t * g t
def K (x h t : ℕ) : ℝ := (survivors (2^t*x) (2^t*h)).card
def L (x h t : ℕ) : ℝ :=
  lower (primesTo (2*(2^t*x)+2*(2^t*h))) (target (2^t*x) (2^t*h))
def det (n : ℕ) (f k : ℕ → ℝ) := dot n f f * dot n k k - (dot n f k)^2
def wedge (f k : ℕ → ℝ) (i j : ℕ) := f i * k j - f j * k i

theorem minors (n : ℕ) (a l k : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, wedge a k i j * wedge l k i j) =
      2 * (dot n k k * dot n a l - dot n a k * dot n l k) := by
  have e (i j : ℕ) :
      wedge a k i j * wedge l k i j =
      (a i*l i)*(k j*k j) + (k i*k i)*(a j*l j) -
      (a i*k i)*(l j*k j) - (l i*k i)*(a j*k j) := by unfold wedge; ring
  simp_rw [e]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,dot]
  ring

theorem signed_split (x h n : ℕ) :
    let a := A 2 x h
    let l := L x h
    let k := K x h
    dot n k k * dot n a (model x h) =
      dot n a k * (dot n l k - dot n k k) +
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, wedge a k i j * wedge l k i j)/2 := by
  dsimp only
  rw [minors,show dot n (A 2 x h) (model x h) =
    dot n (A 2 x h) (L x h) - dot n (A 2 x h) (K x h) by
      simp only [dot,model,mainTerm,L,K,mul_sub,Finset.sum_sub_distrib]]
  ring

theorem gram_bound (n : ℕ) (a l k : ℕ → ℝ) :
    (dot n k k * dot n a l - dot n a k * dot n l k)^2 ≤ det n a k * det n l k := by
  let S := Finset.range n
  let u := fun ij : ℕ × ℕ => wedge a k ij.1 ij.2
  let v := fun ij : ℕ × ℕ => wedge l k ij.1 ij.2
  have h := Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ S) u v
  simp only [S,u,v,Finset.sum_product] at h
  have aux (f : ℕ → ℝ) : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, wedge f k i j ^2) =
      2 * det n f k := by
    simp only [sq]
    rw [minors]
    unfold det
    ring
  rw [aux,aux,minors] at h
  linarith

theorem certificate (x h n : ℕ) (hx : 0 < x) (budget : ℝ)
    (pos : 0 < dot n (K x h) (K x h))
    (ok : dot n (A 2 x h) (K x h) * (dot n (L x h) (K x h) - dot n (K x h) (K x h)) +
      Real.sqrt (det n (A 2 x h) (K x h) * det n (L x h) (K x h)) ≤
      dot n (K x h) (K x h) * budget) :
    (∑ t ∈ Finset.range n, A 2 x h t * A 2 x h (t+1)) ≤
      budget + (B 2 x h 0)^2 - (B 2 x h n)^2 -
      dot n (A 2 x h) (A 2 x h)/8 + n*(2*((h:ℝ)/x)^2) := by
  have e := signed_split x h n
  dsimp only at e
  rw [minors] at e
  have m : dot n (A 2 x h) (model x h) ≤ budget := by
    apply le_of_mul_le_mul_left _ pos
    have g := gram_bound n (A 2 x h) (L x h) (K x h)
    have v := Real.sqrt_le_sqrt g
    rw [Real.sqrt_sq_eq_abs] at v
    linarith [(le_abs_self _).trans v]
  unfold dot at *
  simp only [← sq (A 2 x h _)]
  linarith only [m, scale_bound x h n hx]
end SignedCut.Scales.Sieve.Gram
