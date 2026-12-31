import PrimeRead
open PrimeRead Finset
namespace PrimePack

def cof := ((List.range 828).map (fun i => i+1130)).filter
  (fun i => (i%6 == 1 || i%6 == 5) && coeff i != 0)

def terms (r : ℕ) := cof.map (fun s => (r*s,coeff r*coeff s))
def change (u : ℕ) (v : ℤ) : List (ℕ × ℤ) :=
  if 7659698 < u ∧ u < 7661400 then [(u,v)] else []

def changes (r : ℕ) := (terms r).flatMap (fun (u,v) => change (3*u) v ++ change (4*u) (-v))
def start (r : ℕ) := ((terms r).map (fun (u,v) =>
  if 3*u ≤ 7659698 ∧ 7659698 < 4*u then v else 0)).sum

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem population : cof.length = 252 ∧ (cof.map coeff).sum = 0 := by decide +kernel

theorem base : (cof.map start).sum = 48 := by decide +kernel

def events : List (ℕ × ℤ) := [(7660532,1),(7659916,1),(7661308,-1),(7660196,1),(7660268,-1),(7661355,1),(7660479,1),(7660419,-1),(7660060,-1),(7660401,1),(7660060,-1),(7660869,1),(7660268,-1),(7661199,-1),(7660311,-1),(7660995,-1),(7660196,1),(7661308,-1),(7660137,1),(7660569,-1),(7660785,1),(7660785,1),(7660569,-1),(7660137,1),(7659916,1),(7660995,-1),(7660311,-1),(7660532,1),(7661199,-1),(7660869,1),(7660401,1),(7660419,-1),(7660479,1),(7661355,1)]

theorem table : cof.flatMap changes = events := by decide +kernel

def J (t : ℕ) : ℤ := 48 + (events.map (fun (u,v) => if u ≤ t then v else 0)).sum

theorem bounds (t : ℕ) : 48 ≤ J t ∧ J t ≤ 54 := by
  let f (u : ℕ) : ℤ := if u ≤ t then 1 else 0
  have mono (u v : ℕ) (h : u ≤ v) : f v ≤ f u := by
    unfold f
    split_ifs <;> omega
  have lo : 0 ≤ f 7661355 := by unfold f; split <;> norm_num
  have hi : f 7659916 ≤ 1 := by unfold f; split <;> norm_num
  have neg (u : ℕ) : (if u ≤ t then (-1:ℤ) else 0) = -(f u) := by
    unfold f
    split <;> norm_num
  have pos (u : ℕ) : (if u ≤ t then (1:ℤ) else 0) = f u := rfl
  simp only [J,events,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,neg,pos]
  constructor <;> linarith only [hi,lo,mono 7659916 7660060 (by decide),mono 7660060 7660137 (by decide),mono 7660137 7660196 (by decide),mono 7660196 7660268 (by decide),mono 7660268 7660311 (by decide),mono 7660311 7660401 (by decide),mono 7660401 7660419 (by decide),mono 7660419 7660479 (by decide),mono 7660479 7660532 (by decide),mono 7660532 7660569 (by decide),mono 7660569 7660785 (by decide),mono 7660785 7660869 (by decide),mono 7660869 7660995 (by decide),mono 7660995 7661199 (by decide),mono 7661199 7661308 (by decide),mono 7661308 7661355 (by decide)]

theorem clock (n p q : ℕ) (h : 0 < p*q)
    (hp : n < 1130*p ∧ (1957*p)^2 ≤ 3*n^2)
    (hq : n < 1130*q ∧ (1957*q)^2 ≤ 3*n^2) :
    7659698 ≤ 6*n*n/(p*q) ∧ 6*n*n/(p*q) < 7661400 := by
  rw [Nat.le_div_iff_mul_le h,Nat.div_lt_iff_lt_mul h]
  constructor
  · have e := Nat.mul_le_mul hp.2 hq.2
    nlinarith [show (7659698*(p*q))^2 ≤ (6*n*n)^2 by nlinarith]
  · nlinarith [Nat.mul_lt_mul_of_lt_of_lt hp.1 hq.1]

theorem strip (n p q r s : ℕ) (h : 0 < p*q) :
    (3*n*n < 2*(r*p)*(s*q) ∧ 2*(r*p)*(s*q) ≤ 4*n*n) ↔
    3*(r*s) ≤ 6*n*n/(p*q) ∧ 6*n*n/(p*q) < 4*(r*s) := by
  rw [Nat.le_div_iff_mul_le h,Nat.div_lt_iff_lt_mul h]
  constructor <;> intro a <;> constructor <;> nlinarith

def pack (P : Finset ℕ) (n : ℕ) := ∑ p ∈ P, ∑ q ∈ P, J (6*n*n/(p*q))

theorem growth (P : Finset ℕ) (n : ℕ) :
    48*(P.card:ℤ)^2 ≤ pack P n ∧ pack P n ≤ 54*(P.card:ℤ)^2 := by
  have c (k : ℤ) : (∑ _p ∈ P, ∑ _q ∈ P, k) = k*(P.card:ℤ)^2 := by
    simp only [sum_const,nsmul_eq_mul]
    ring
  rw [← c 48,← c 54]
  exact ⟨sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => (bounds _).1)),
    sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => (bounds _).2))⟩

theorem offset (P : Finset ℕ) (n : ℕ) (rest cross B : ℤ)
    (h : |pack P n + rest + 2*cross| ≤ B) :
    rest + 2*cross ≤ B - 48*(P.card:ℤ)^2 := by
  linarith [(abs_le.mp h).2,(growth P n).1]

end PrimePack

#print axioms PrimePack.population
#print axioms PrimePack.base
#print axioms PrimePack.table
#print axioms PrimePack.bounds
#print axioms PrimePack.clock
#print axioms PrimePack.strip
#print axioms PrimePack.growth
#print axioms PrimePack.offset
