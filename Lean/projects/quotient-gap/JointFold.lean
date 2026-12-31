import CrossFold

namespace JointFold
def same (m : ℕ) (i j : ℕ × ℕ) : Prop :=
  Nat.ModEq m i.1 j.1 ∧ Nat.ModEq m (i.1*i.2) (j.1*j.2)

instance (m : ℕ) (i j : ℕ × ℕ) : Decidable (same m i j) := by
  unfold same
  infer_instance

theorem decode (m : ℕ) (i j : ℕ × ℕ) (hc : Nat.Coprime m i.1) :
    same m i j ↔ Nat.ModEq m i.1 j.1 ∧ Nat.ModEq m i.2 j.2 := by
  constructor
  · rintro ⟨ha,hp⟩
    refine ⟨ha,?_⟩
    exact Nat.ModEq.cancel_left_of_coprime hc (hp.trans (ha.symm.mul_right j.2))
  · rintro ⟨ha,hb⟩
    exact ⟨ha,ha.mul hb⟩

def clock (k : ℕ) := 3*2^k

theorem nested (k : ℕ) (i j : ℕ × ℕ) (h : same (clock (k+1)) i j) :
    same (clock k) i j := by
  have d : clock k ∣ clock (k+1) := by unfold clock; rw [pow_succ,← mul_assoc]; exact dvd_mul_right _ _
  exact ⟨h.1.of_dvd d,h.2.of_dvd d⟩

theorem finalCell (m : ℕ) (i j : ℕ × ℕ) (hc : Nat.Coprime m i.1)
    (hi : i.1 < m ∧ i.2 < m) (hj : j.1 < m ∧ j.2 < m) :
    same m i j ↔ i=j := by
  rw [decode m i j hc]
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt hi.1,Nat.mod_eq_of_lt hi.2,Nat.mod_eq_of_lt hj.1,Nat.mod_eq_of_lt hj.2]
  exact Prod.ext_iff.symm

variable (s : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℤ)

def energy (m : ℕ) := ∑ i ∈ s, ∑ j ∈ s, if same m i j then w i*w j else 0

def lost (k : ℕ) := ∑ i ∈ s, ∑ j ∈ s,
  if same (clock k) i j ∧ ¬same (clock (k+1)) i j then w i*w j else 0

theorem change (k : ℕ) :
    lost s w k = energy s w (clock k) - energy s w (clock (k+1)) := by
  unfold lost energy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := nested k i j
  split_ifs <;> simp_all

theorem allDepths (k : ℕ) :
    (∑ l ∈ Finset.range k, lost s w l) = energy s w 3 - energy s w (clock k) := by
  simp only [change]
  exact Finset.sum_range_sub' (fun l => energy s w (clock l)) k

theorem terminal (m : ℕ)
    (site : ∀ i ∈ s, Nat.Coprime m i.1 ∧ i.1 < m ∧ i.2 < m) :
    energy s w m = ∑ i ∈ s, (w i)^2 := by
  unfold energy
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem i hi]
  · rw [ite_eq_left (show same m i i from ⟨rfl,rfl⟩),pow_two]
  · intro j hj ne
    rw [ite_eq_right]
    exact fun h => ne ((finalCell m i j (site i hi).1 (site i hi).2 (site j hj).2).mp h).symm

theorem budget (m n : ℕ)
    (site : ∀ i ∈ s, Nat.Coprime m i.1 ∧ i.1 < m ∧ i.2 < m)
    (size : s.card ≤ n^2) (bound : ∀ i ∈ s, |w i| ≤ 2) :
    energy s w m ≤ 4*(n:ℤ)^2 := by
  rw [terminal s w m site]
  calc
    _ ≤ ∑ _i ∈ s, (4:ℤ) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := abs_le.mp (bound i hi)
      nlinarith [h.1,h.2]
    _ = (s.card:ℤ)*4 := by simp
    _ ≤ _ := by
      have h : (s.card:ℤ) ≤ (n:ℤ)^2 := by exact_mod_cast size
      omega

def initial := ∑ i ∈ s, ∑ j ∈ s, if same 3 i j then 0 else w i*w j

theorem start : (∑ i ∈ s, w i)^2 = initial s w + energy s w 3 := by
  unfold initial energy
  rw [pow_two, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split <;> simp

theorem transfer (k n : ℕ) (C : ℤ)
    (site : ∀ i ∈ s, Nat.Coprime (clock k) i.1 ∧ i.1 < clock k ∧ i.2 < clock k)
    (size : s.card ≤ n^2) (bound : ∀ i ∈ s, |w i| ≤ 2)
    (cost : max 0 (initial s w) + (∑ l ∈ Finset.range k, max 0 (lost s w l)) ≤ C*(n:ℤ)^2) :
    (∑ i ∈ s, w i)^2 ≤ (4+C)*(n:ℤ)^2 := by
  have h : (∑ l ∈ Finset.range k, lost s w l) ≤ ∑ l ∈ Finset.range k, max 0 (lost s w l) :=
    Finset.sum_le_sum fun _ _ => le_max_right _ _
  rw [allDepths] at h
  rw [start]
  linarith [budget s w _ n site size bound,le_max_right (0:ℤ) (initial s w)]

theorem uniqueSplit (k l : ℕ) (i j : ℕ × ℕ)
    (h : same (clock k) i j ∧ ¬same (clock (k+1)) i j)
    (g : same (clock l) i j ∧ ¬same (clock (l+1)) i j) : k=l := by
  have back : ∀ a b : ℕ, a ≤ b → same (clock b) i j → same (clock a) i j := by
    intro a b hab t
    have dv : clock a ∣ clock b := mul_dvd_mul_left 3 (pow_dvd_pow 2 hab)
    exact ⟨t.1.of_dvd dv,t.2.of_dvd dv⟩
  rcases lt_trichotomy k l with e|e|e
  · exact False.elim (h.2 (back _ _ e g.1))
  · exact e
  · exact False.elim (g.2 (back _ _ e h.1))

end JointFold
#print axioms JointFold.uniqueSplit
#print axioms JointFold.start
#print axioms JointFold.transfer
#print axioms JointFold.decode
#print axioms JointFold.nested
#print axioms JointFold.finalCell
#print axioms JointFold.change
#print axioms JointFold.allDepths
#print axioms JointFold.terminal
#print axioms JointFold.budget
