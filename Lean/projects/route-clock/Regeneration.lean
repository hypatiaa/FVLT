import RouteWeights
namespace Regeneration
open RouteWitness
set_option maxHeartbeats 4000000
def primeWord (r : List ℕ) := ∀ p ∈ r, Nat.Prime p

theorem scale (d : ℕ) (r : List ℕ) : clock d r = d * clock 1 r := by
  induction r generalizing d with
  | nil => simp [clock]
  | cons p r ih =>
    rw [clock,clock,ih (d*p),ih (1*p)]
    ring

theorem prepend (u r : List ℕ) (d : ℕ) :
    clock d (u++r) = clock d u + clock (d*u.prod) r := by
  induction u generalizing d with
  | nil => simp [clock]
  | cons p u ih => simp only [List.cons_append,clock,ih,List.prod_cons,mul_assoc,add_assoc]

def Opp (n : ℕ) (r s : List ℕ) :=
  primeWord r ∧ primeWord s ∧ r.prod = n ∧ s.prod = n ∧
    2*clock 1 s = 2*clock 1 r + n

theorem lift {n : ℕ} {r s : List ℕ} (h : Opp n r s) {u : List ℕ} (hu : primeWord u) :
    Opp (u.prod*n) (u++r) (u++s) := by
  obtain ⟨hr,hs,ar,as',e⟩ := h
  refine ⟨?_,?_,by simp [ar],by simp [as'],?_⟩
  · intro p hp; exact (List.mem_append.mp hp).elim (hu p) (hr p)
  · intro p hp; exact (List.mem_append.mp hp).elim (hu p) (hs p)
  rw [prepend,prepend,scale (1*u.prod) s,scale (1*u.prod) r]
  nlinarith [congrArg (fun x => u.prod*x) e]

theorem seed :
    Opp 60 [2,2,3,5] [3,5,2,2] ∧ Opp 60 [2,3,2,5] [5,3,2,2] := by
  simp [Opp,primeWord,clock,Nat.prime_two,Nat.prime_three]
  decide

def sides : Fin 4 → List ℕ := ![[2,2,3,5],[3,5,2,2],[2,3,2,5],[5,3,2,2]]
theorem disjoint : Function.Injective (fun a : List ℕ × Fin 4 => a.1 ++ sides a.2) := by
  rintro ⟨u,i⟩ ⟨v,j⟩ h
  change u ++ sides i = v ++ sides j at h
  have e : ∀ i, (sides i).length = 4 := by decide
  have hl := congrArg List.length h
  simp only [List.length_append,e,Nat.add_right_cancel_iff] at hl
  have he := congrArg (List.take u.length) h
  rw [List.take_left,hl,List.take_left] at he
  subst v
  have eq := List.append_cancel_left h
  have inj : ∀ i j, sides i = sides j → i = j := by decide
  rw [inj i j eq]

-- Multiplicities from disjoint first-prime classes.
theorem merge (a b c d : ℕ) :
    min (a+c) (b+d) = min a b + min c d +
      min (a-b) (d-c) + min (b-a) (c-d) := by omega

theorem from_parents (l : List (ℕ × ℕ)) :
    (l.map (fun x => min x.1 x.2)).sum ≤ min (l.map Prod.fst).sum (l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    omega

-- On balanced atoms 2^k 3^k 5^k this ratio counts four prescribed suffixes.
theorem balanced_ratio (k : ℝ) (hk : 2 ≤ k) :
    (3*k)*(3*k-1)*(3*k-2)*(3*k-3) ≤ 81*k*(k-1)*k*k := by
  nlinarith [show 0 ≤ k*(k-1)*(9*k-2) by
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)]

theorem weight_pair (m t : ℕ) (w : ℕ → ℂ) (z : ℂ) (hz : z^(30*m) = -1) :
    w t*z^t+w (t+30*m)*z^(t+30*m) = (w t-w (t+30*m))*z^t := by
  rw [pow_add,hz]
  ring

theorem prefix_four (r : List ℕ) : 4 ∣ clock 1 ([5,2,2]++r) := by
  rw [prepend,scale (1*([5,2,2] : List ℕ).prod)]
  exact ⟨4+5*clock 1 r, by simp [clock]; ring⟩


theorem prod_bound {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ (4*n).primeFactors, (p-1)) ≤ n := by
  have he : (4*n).primeFactors = insert 2 n.primeFactors := by
    rw [Nat.primeFactors_mul (by decide : 4 ≠ 0) hn]
    have h : (4:ℕ).primeFactors = {2} := by rw [show (4:ℕ) = 2*2 by decide, Nat.primeFactors_mul (by decide) (by decide), Nat.prime_two.primeFactors]; simp
    simp [h]
  rw [he]
  have h2 : (∏ p ∈ insert 2 n.primeFactors, (p-1)) =
      ∏ p ∈ n.primeFactors, (p-1) := by
    by_cases hh : 2 ∈ n.primeFactors
    · rw [Finset.insert_eq_of_mem hh]
    · rw [Finset.prod_insert hh]; simp
  rw [h2]
  apply le_trans _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))
  exact Finset.prod_le_prod (fun i _ => Nat.sub_le i 1)

noncomputable def arith (n : ℕ) : ℝ :=
  (∏ p ∈ n.primeFactors, (1-(p:ℝ))) / n

theorem four_bound (t : ℕ) (h : 4 ∣ t) (ht : 0 < t) : |arith t| ≤ 1/4 := by
  obtain ⟨n,rfl⟩ := h
  have hn : n ≠ 0 := by omega
  unfold arith
  rw [abs_div,abs_of_pos (by exact_mod_cast ht : (0:ℝ) < ↑(4*n)),Finset.abs_prod]
  have e : (∏ p ∈ (4*n).primeFactors, |1-(p:ℝ)|) =
      ((∏ p ∈ (4*n).primeFactors, (p-1) : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have h1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_sub h1,Nat.cast_one,abs_sub_comm,abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h1)
  rw [e,div_le_iff₀ (by exact_mod_cast ht : (0:ℝ) < ↑(4*n))]
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have hb : ((∏ p ∈ (4*n).primeFactors, (p-1) : ℕ) : ℝ) ≤ n := by exact_mod_cast prod_bound hn
  linarith

theorem controlled (r s : List ℕ) :
    |arith (clock 1 ([5,2,2]++r)) - arith (clock 1 ([5,2,2]++s))| ≤ 1/2 := by
  have h (v : List ℕ) := four_bound _ (prefix_four v) (by simp [clock])
  exact (abs_sub _ _).trans (by linarith [h r,h s])
end Regeneration

