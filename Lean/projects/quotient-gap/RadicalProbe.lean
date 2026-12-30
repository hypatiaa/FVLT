import Mathlib

namespace RadicalProbe

-- Complete subgroup sums at an integer tick, then take a first difference.
def complete (q s : ℕ) : ℤ := if q ∣ s then q else 0
def shell (q p s : ℕ) : ℤ := complete (p*q) s - complete q s

theorem telescope (p s h : ℕ) :
    (∑ j ∈ Finset.range h, shell (p^j) p s) = complete (p^h) s - 1 := by
  induction h with
  | zero => simp [complete]
  | succ h ih =>
    rw [Finset.sum_range_succ, ih, shell, pow_succ, Nat.mul_comm p]
    ring

theorem visible (q p s : ℕ) (h : p*q ∣ s) : shell q p s = (p:ℤ)*q-q := by
  have a : q ∣ s := dvd_trans (dvd_mul_left q p) h
  simp [shell,complete,h,a]

theorem edge (q p s : ℕ) (h : q ∣ s) (g : ¬ p*q ∣ s) :
    shell q p s = -(q:ℤ) := by simp [shell,complete,h,g]

theorem hidden (q p s : ℕ) (h : ¬ q ∣ s) : shell q p s = 0 := by
  have g : ¬ p*q ∣ s := fun a => h (dvd_trans (dvd_mul_left q p) a)
  simp [shell,complete,h,g]

-- Order 12,18,20,30,45,50,75.
def layer (s : ℕ) : List ℤ :=
  [shell 2 2 s * shell 1 3 s, shell 1 2 s * shell 3 3 s,
   shell 2 2 s * shell 1 5 s, shell 1 2 s * shell 1 3 s * shell 1 5 s,
   shell 3 3 s * shell 1 5 s, shell 1 2 s * shell 5 5 s,
   shell 1 3 s * shell 5 5 s]

theorem layer_one : layer 1 = [0,0,0,-1,0,0,0] := by decide
theorem layer_radical : layer 30 = [-4,-3,-8,8,-12,-5,-10] := by decide
theorem distinct : (layer 30).Nodup := by rw [layer_radical]; decide

-- The squarefree input list stores (p-1)/2 for each odd prime.
def amp (xs : List ℕ) := (xs.map (fun x => 2*x)).prod
def sign (xs : List ℕ) : ℤ := (-1)^xs.length

theorem pair_reading (xs : List ℕ) :
    amp (20::xs) = amp (2::5::xs) ∧ sign (20::xs) = -sign (2::5::xs) := by
  simp [amp,sign,pow_succ]
  ring

theorem pair_error (u a b : ℤ) :
    sign [20]*u*a + sign [2,5]*u*b = u*(b-a) := by
  norm_num [sign]
  ring

theorem multiple (a b : ℕ) (xs : List ℕ) : 4 ∣ amp (a::b::xs) := by
  refine ⟨a*b*amp xs, ?_⟩
  simp [amp]
  ring

theorem forced (xs : List ℕ) (hne : xs ≠ []) (h : ¬ 4 ∣ amp xs) :
    sign xs = -1 := by
  match xs with
  | [] => contradiction
  | [a] => simp [sign]
  | a::b::t => exact False.elim (h (multiple a b t))

theorem even_amp (xs : List ℕ) (hne : xs ≠ []) : 2 ∣ amp xs := by
  cases xs with
  | nil => contradiction
  | cons a t => exact ⟨a * amp t, by simp [amp,mul_assoc]⟩

theorem protected_pair (xs ys : List ℕ) (hx : xs ≠ []) (hy : ys ≠ [])
    (h : ¬ 8 ∣ amp xs * amp ys) : sign xs * sign ys = 1 := by
  have a : ¬ 4 ∣ amp xs := fun d => h (show 4*2 ∣ _ from Nat.mul_dvd_mul d (even_amp ys hy))
  have b : ¬ 4 ∣ amp ys := fun d => h (show 2*4 ∣ _ from Nat.mul_dvd_mul (even_amp xs hx) d)
  rw [forced xs hx a, forced ys hy b]
  norm_num

theorem prime_product (a b : ℕ) : ¬ 8 ∣ (4*a+2)*(4*b+2) := by
  rw [show (4*a+2)*(4*b+2) = 8*(2*a*b+a+b)+4 by ring]
  omega

def flip (p base dropped : ℤ) := 2*(p-1)*dropped - (p-2)*base

theorem absent (p u : ℤ) : flip p u u = p*u := by unfold flip; ring

theorem present (p u : ℤ) : flip p ((p-1)*u) (-u) = -p*((p-1)*u) := by
  unfold flip
  ring

theorem expense (p : ℤ) (hp : 5 ≤ p) : 2*p < 2*(p-1)+(p-2) := by omega

end RadicalProbe

#print axioms RadicalProbe.absent
#print axioms RadicalProbe.present
#print axioms RadicalProbe.expense
#print axioms RadicalProbe.telescope
#print axioms RadicalProbe.visible
#print axioms RadicalProbe.edge
#print axioms RadicalProbe.hidden
#print axioms RadicalProbe.layer_one
#print axioms RadicalProbe.layer_radical
#print axioms RadicalProbe.distinct
#print axioms RadicalProbe.pair_reading
#print axioms RadicalProbe.pair_error
#print axioms RadicalProbe.multiple
#print axioms RadicalProbe.forced
#print axioms RadicalProbe.even_amp
#print axioms RadicalProbe.protected_pair
#print axioms RadicalProbe.prime_product
