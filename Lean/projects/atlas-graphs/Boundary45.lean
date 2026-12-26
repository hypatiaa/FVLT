import PrimePairSwap
open PrimePairSwap
namespace Boundary45
def band (X n : ℕ) : Prop := X / 2 < n ∧ n ≤ X
def low (X r : ℕ) : Prop :=
  91*r ≤ X/2 ∧ band X (133*r) ∧ band X (143*r) ∧ band X (209*r)
def high (X r : ℕ) : Prop :=
  band X (91*r) ∧ band X (133*r) ∧ band X (143*r) ∧ X < 209*r

theorem low_iff (X r : ℕ) : low X r ↔ 209*r ≤ X ∧ X < 266*r := by
  unfold low band; omega
theorem high_iff (X r : ℕ) : high X r ↔ 143*r ≤ X ∧ X < 182*r := by
  unfold high band; omega
theorem never (X r : ℕ) : ¬ (band X (91*r) ∧ band X (209*r)) := by
  unfold band; omega
theorem adjacent (X r : ℕ) :
    (low X r → band (X/2) (91*r)) ∧ (high X r → band (2*X) (209*r)) := by
  rw [low_iff,high_iff]; unfold band; omega

def res (n : ℕ) : ℤ := if n = 1 ∨ n = 4 then 1 else if n = 0 then 0 else -1
def chi : QuadChar where
  val n := res (n%5)
  map_one := by decide
  map_mul m n := by
    rw [Nat.mul_mod]
    exact (show ∀ i j : Fin 5, res ((i.val*j.val)%5) = res i.val * res j.val by decide +kernel)
      ⟨m%5,Nat.mod_lt _ (by decide)⟩ ⟨n%5,Nat.mod_lt _ (by decide)⟩
  val_cases n := by unfold res; split_ifs <;> simp

abbrev Bits := Bool × Bool × Bool
def r (u : Bits) : ℕ :=
  (if u.1 then 43 else 41) * (if u.2.1 then 73 else 71) * (if u.2.2 then 103 else 101)
def site (u : Bits) := 91 * r u
def flip (u : Bits) : Bits := (!u.1,u.2)
theorem exactWindow (X : ℕ) :
    (∀ u, low X (r u)) ↔ 67573253 ≤ X ∧ X < 78206926 := by
  simp only [low_iff]
  constructor
  · intro h
    exact ⟨(h (true,true,true)).1,(h (false,false,false)).2⟩
  · intro h u
    have ext : ∀ v : Bits, 209*r v ≤ 67573253 ∧ 78206926 ≤ 266*r v := by decide +kernel
    exact ⟨(ext u).1.trans h.1, h.2.trans_le (ext u).2⟩

theorem distinct : ∀ x y, site x = site y → x = y := by decide +kernel
theorem admissible : ∀ u : Bits, Squarefree (r u) ∧ Nat.Coprime (r u) (30*91*209) := by
  decide +kernel
theorem live (u : Bits) (m : ℕ) (hm : m ∈ [91,133,143,209]) : isLive chi (m*r u) := by
  have h : ∀ v : Bits, ∀ i ∈ [91,133,143,209], Nat.Coprime i (r v) ∧ Squarefree i ∧
      Nat.Coprime (i*r v) 6 ∧ chi.val (i*r v) ≠ 0 := by decide +kernel
  obtain ⟨hc,hs,h6,hχ⟩ := h u m hm
  exact ⟨(Nat.squarefree_mul hc).mpr ⟨hs,(admissible u).1⟩,h6,hχ⟩

theorem moves : ∀ u : Bits,
    swapMap [(41,43)] 35000000 (site u) = some (site (flip u)) ∧
    swapMap [(71,73)] 35000000 (site u) = some (site (u.1,!u.2.1,u.2.2)) ∧
    swapMap [(101,103)] 35000000 (site u) = some (site (u.1,u.2.1,!u.2.2)) := by decide +kernel

theorem neg (u : Bits) : term chi (site (flip u)) = -term chi (site u) := by
  have hv : ValidPairs chi [(41,43)] := by constructor <;> decide +kernel
  have h : ∀ v, firstHit [(41,43)] (site v) = some (41,43) ∧
      site (flip v) = swapPair (41,43) (site v) := by decide +kernel
  rw [(h u).2]
  exact (firstHit_swap_props hv (live u 91 (by simp)) (h u).1).2.2.2.2

theorem cancelled : ∑ u : Bits, term chi (site u) = 0 := by
  let e : Equiv.Perm Bits := ⟨flip,flip,by intro x; simp [flip],by intro x; simp [flip]⟩
  have hh := Equiv.sum_comp e (fun u => term chi (site u))
  change ∑ u : Bits, term chi (site (flip u)) = ∑ u : Bits, term chi (site u) at hh
  simp only [neg,Finset.sum_neg_distrib] at hh
  linarith
#print axioms exactWindow
#print axioms moves
#print axioms cancelled
end Boundary45
