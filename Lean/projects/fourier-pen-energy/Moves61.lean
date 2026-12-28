import Budget61
import Change60
open Budget61 Change60 Finset Ledger61 WindCap
namespace Moves61
def K (w : ℕ → ℤ) (a b : ℕ) : ℤ :=
  if a ≠ b ∧ 1 < Nat.gcd a b then w a * w b else 0
def charge (w : ℕ → ℤ) (A : Finset ℕ) : ℤ :=
  fee (part A (K w)) (cross w A - part A (K w))
structure Move (x : ℕ) where
  d : ℕ
  n : ℕ
  a : ℕ
  b : ℕ
  s : Finset ℕ
  w : ℕ → ℤ
  mem : insert a (insert b s) ⊆ members x d n
  ha : a ∉ s
  hb : b ∉ s
  ne : a ≠ b
  unit : ∀ j, w j = 1 ∨ w j = -1
  opp : w a + w b = 0

variable {x : ℕ}
def changeFee (m : Move x) := (m.n:ℤ) *
  (charge m.w (insert m.a (insert m.b m.s)) - charge m.w m.s)

theorem one (m : Move x) : |changeFee m| ≤ 2 * (ht x : ℤ) := by
  rcases m with ⟨d,n,a,b,s,w,mem,ha,hb,ne,unit,opp⟩
  let A := insert a (insert b s)
  let r := fun j => K w a j + K w b j
  have hr : ∀ j ∈ s, |r j| ≤ 1 := by
    intro j _
    dsimp [r,K]
    rcases unit a with h|h <;> have u : w b = -w a := by omega
    all_goals
      rcases unit j with v|v <;> simp only [u,h,v] <;> split_ifs <;> norm_num
  have sym : ∀ i j, K w i j = K w j i := by
    intro i j
    simp only [K,Nat.gcd_comm i j,ne_comm (a:=i) (b:=j),mul_comm (w i)]
  have diag : ∀ i, K w i i = 0 := by simp [K]
  let g := - K w a b
  have hg : g = 0 ∨ g = 1 := by
    have u : w b = -w a := by omega
    dsimp [g,K]
    rcases unit a with h|h <;> simp only [u,h] <;> split_ifs <;> norm_num
  let D := 2 * ((∑ j ∈ s, r j) - g)
  have sh : part s (K w) = part A (K w) - D := by
    dsimp [A,D,g,r]
    rw [insert_one _ _ sym diag a (by simp [ha,ne]),insert_one _ _ sym diag b hb,
      sum_insert hb,sum_add_distrib]
    ring
  have cr : cross w s = cross w A + 2 := by
    dsimp [Ledger61.cross,A]
    rw [sum_insert (by simp [ha,ne]),sum_insert hb,← add_assoc,opp,zero_add,
      card_insert_of_notMem (by simp [ha,ne]),card_insert_of_notMem hb]
    push_cast
    ring
  have hc : cross w s - part s (K w) = cross w A - part A (K w) + D + 2 := by
    rw [sh,cr]; ring
  change |(n:ℤ) * (charge w A - charge w s)| ≤ _
  unfold charge
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg n),hc,sh]
  exact local_cost mem ha hb ne r hr g hg _ _

theorem no_reuse {ι : Type} [Fintype ι] (m : ι → Move x)
    (unique : Function.Injective (fun t : ι × Fin 2 =>
      if t.2 = 0 then (m t.1).a else (m t.1).b)) :
    ∑ i, |changeFee (m i)| ≤ 3 * (x:ℤ) := by
  have inside (t : ι × Fin 2) :
      (if t.2 = 0 then (m t.1).a else (m t.1).b) ∈ Icc 1 (ht x) := by
    have h := (m t.1).mem (show (if t.2 = 0 then (m t.1).a else (m t.1).b) ∈
        insert (m t.1).a (insert (m t.1).b (m t.1).s) by split <;> simp)
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  exact total _ ⟨fun t => ⟨_,inside t⟩,fun _ _ h => unique (congrArg Subtype.val h)⟩
    (fun i => one (m i))
#print axioms one
#print axioms no_reuse
end Moves61
