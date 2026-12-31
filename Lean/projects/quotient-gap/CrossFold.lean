import OddTurn

namespace CrossFold

theorem grid (n h m : ℕ) (red : Nat.Coprime m h) :
    (∃ k : ℕ, m*(2*k)=2*n^2*h) ↔ m ∣ n^2 := by
  constructor
  · rintro ⟨k,hk⟩
    apply red.dvd_of_dvd_mul_right
    exact ⟨k,by nlinarith⟩
  · rintro ⟨t,ht⟩
    exact ⟨t*h,by rw [ht]; ring⟩

theorem deepest (n a b j : ℕ) (ha : Odd a)
    (h : 2^j ∣ n^2*(a+2*b)) : 2^j ∣ n^2 := by
  have ho : Odd (a+2*b) := ha.add_even (even_two_mul b)
  have hc : Nat.Coprime 2 (a+2*b) := Nat.coprime_two_left.mpr ho
  exact (hc.pow_left j).dvd_of_dvd_mul_right h

def q2 (x y : ℤ) := (x+y)^2
def q6 (x y : ℤ) := x^2+y^2+(x-y)^2
def diff (x y : ℤ) := q6 x y-2*q2 x y

theorem contrast (x y : ℤ) : diff x y = -6*x*y := by
  unfold diff q6 q2
  ring

theorem split (a b c d : ℤ) :
    diff (a-b) (c-d) + 2*(6*a*c+6*b*d) = 6*(a+b)*(c+d) := by
  rw [contrast]
  ring

variable {ι : Type} (x y : ι → ℤ) (test : ℕ → ι → Bool)

def cross (s : Finset ι) := 6*(∑ i ∈ s, x i)*(∑ i ∈ s, y i)

def localDiff (s t : Finset ι) :=
  diff ((∑ i ∈ s, x i)-(∑ i ∈ t, x i)) ((∑ i ∈ s, y i)-(∑ i ∈ t, y i))

def scan (endValue : Finset ι → ℤ) : ℕ → ℕ → Finset ι → ℤ
  | 0, _, s => endValue s
  | r+1, j, s =>
    let l := s.filter (fun i => test j i = true)
    let u := s.filter (fun i => ¬test j i = true)
    localDiff x y l u + 2*(scan endValue r (j+1) l + scan endValue r (j+1) u)

theorem telescope (r j : ℕ) (s : Finset ι) :
    scan x y test (cross x y) r j s = cross x y s := by
  induction r generalizing j s with
  | zero => rfl
  | succ r ih =>
    simp only [scan,ih,localDiff,cross]
    rw [split,Finset.sum_filter_add_sum_filter_not,Finset.sum_filter_add_sum_filter_not]

theorem partition (j : ℕ) (s : Finset ι) :
    Disjoint (s.filter (fun i => test j i = true)) (s.filter (fun i => ¬test j i = true)) := by
  simp [Finset.disjoint_left]
  intro i _ h _
  exact h

theorem single (r j : ℕ) (s : Finset ι) :
    scan x (fun _ => 0) test (fun _ => 0) r j s = 0 := by
  induction r generalizing j s with
  | zero => rfl
  | succ r ih => simp [scan,ih,localDiff,contrast]

theorem slots (b c e f : ℤ) :
    (0-(e-b))^2+((e-b)-(c-f))^2+((c-f)-0)^2-2*(0-b+c-0+e-f)^2 =
    diff (e-b) (c-f) := by
  rw [contrast]
  ring

theorem recover (r j : ℕ) (s : Finset ι) :
    3*((∑ i ∈ s, x i)+(∑ i ∈ s, y i))^2 =
    3*((∑ i ∈ s, x i)^2+(∑ i ∈ s, y i)^2) + scan x y test (cross x y) r j s := by
  rw [telescope]
  unfold cross
  ring

theorem necessity (a b B : ℤ) :
    (a+b)^2 ≤ B ↔ 6*a*b ≤ 3*B-3*(a^2+b^2) := by
  constructor <;> intro h <;> nlinarith

end CrossFold
#print axioms CrossFold.single
#print axioms CrossFold.slots
#print axioms CrossFold.grid
#print axioms CrossFold.deepest
#print axioms CrossFold.contrast
#print axioms CrossFold.split
#print axioms CrossFold.telescope
#print axioms CrossFold.partition
#print axioms CrossFold.recover
#print axioms CrossFold.necessity
