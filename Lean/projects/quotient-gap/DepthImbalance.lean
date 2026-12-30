import Mathlib
namespace DepthImbalance
open Finset
abbrev Site := ℕ × Bool
def peel : List Site → List Site
  | [] => []
  | [a] => [a]
  | a::b::xs => if a.2 = b.2 then a :: peel (b::xs) else peel xs

def Near (a b : List Site) : Prop :=
  (∃ i, b = a ++ [i]) ∨ (∃ i, a = b ++ [i])

theorem suffix (a : List Site) (i : Site) : Near (peel a) (peel (a ++ [i])) := by
  induction a using peel.induct with
  | case1 => exact Or.inl ⟨i,rfl⟩
  | case2 b =>
    simp only [List.cons_append,List.nil_append,peel]
    split
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨b,rfl⟩
  | case3 b c xs h ih =>
    simp only [List.cons_append,peel,h, ↓reduceIte]
    rcases ih with ⟨j,e⟩|⟨j,e⟩
    · exact Or.inl ⟨j,congrArg (List.cons b) e⟩
    · exact Or.inr ⟨j,congrArg (List.cons b) e⟩
  | case4 b c xs h ih =>
    simpa only [List.cons_append,peel,h, ↓reduceIte] using ih

theorem allDepths {a b : List Site} (h : Near a b) (k : ℕ) :
    Near (peel^[k] a) (peel^[k] b) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    rcases ih with ⟨i,e⟩|⟨i,e⟩
    · rw [e]; exact suffix _ _
    · rw [e]; exact (suffix _ _).symm

theorem sameBlock {n x : ℕ} (lo : n*n ≤ x) (hi : x < (n+1)*(n+1)) :
    Nat.sqrt x = n ∧ Nat.sqrt (3*(n*n)) ≤ Nat.sqrt (3*x) ∧
    Nat.sqrt (3*x) ≤ Nat.sqrt (3*(n*n)) + 2 := by
  have h := Nat.lt_succ_sqrt (3*(n*n))
  have e : n ≤ Nat.sqrt (3*(n*n)) := Nat.le_sqrt.mpr (by nlinarith)
  refine ⟨le_antisymm (by have := Nat.sqrt_le x; nlinarith) (Nat.le_sqrt.mpr lo),
    Nat.sqrt_le_sqrt (by omega), ?_⟩
  have a : 3*n ≤ 2*Nat.sqrt (3*(n*n))+1 := by
    by_contra! q
    nlinarith [Nat.mul_le_mul q q]
  apply Nat.lt_succ_iff.mp
  rw [Nat.sqrt_lt]
  nlinarith

theorem oneNew {h H a b : ℕ} (gap : H ≤ h+2)
    (ha : a ∈ Ioc h H) (hb : b ∈ Ioc h H) (oa : a%2=1) (ob : b%2=1) : a=b := by
  simp only [mem_Ioc] at ha hb
  omega

def boundary (t n e : ℕ) (a : ℕ → ℤ) :=
  ∑ d ∈ Ioc n (e-1), if d*e ≤ t then a d*a e else 0

theorem movingCut {n e s t k : ℕ} (ne : n < e) (le : s ≤ t)
    (step : t ≤ s + k*n) (a : ℕ → ℤ) (unit : ∀ d, |a d| ≤ 1) :
    |boundary t n e a - boundary s n e a| ≤ k := by
  let S := (Ioc n (e-1)).filter fun d => s < d*e ∧ d*e ≤ t
  have sub : S ⊆ Ioc (s/e) (s/e+k) := by
    intro d hd
    obtain ⟨_,u,v⟩ := mem_filter.mp hd
    have p : 0 < e := by omega
    have w : s < (s/e+1)*e := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
    rw [mem_Ioc]
    refine ⟨(Nat.div_lt_iff_lt_mul p).mpr u, ?_⟩
    by_contra! h
    nlinarith [Nat.mul_le_mul_right e h, Nat.mul_le_mul_left k ne.le]
  have count : S.card ≤ k := by
    have q := card_le_card sub
    rw [Nat.card_Ioc] at q
    omega
  have eq : boundary t n e a - boundary s n e a = ∑ d ∈ S, a d*a e := by
    unfold boundary S
    rw [← sum_sub_distrib,sum_filter]
    exact sum_congr rfl fun d _ => by split_ifs <;> omega
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ S, (1:ℤ) := sum_le_sum fun d _ => by
      rw [abs_mul]
      simpa using mul_le_mul (unit d) (unit e) (abs_nonneg _) (by decide : (0:ℤ) ≤ 1)
    _ ≤ _ := by simpa using count

def row (x n e : ℕ) (a : ℕ → ℤ) :=
  boundary (2*x) n e a - boundary (3*x/2) n e a

theorem rowChange {n x e : ℕ} (ne : n < e) (lo : n*n ≤ x) (hi : x < (n+1)*(n+1))
    (a : ℕ → ℤ) (unit : ∀ d, |a d| ≤ 1) :
    |row x n e a - row (n*n) n e a| ≤ 7 := by
  have gap : x ≤ n*n+2*n := by nlinarith
  have u := movingCut (k:=4) (s:=2*(n*n)) (t:=2*x) ne (by omega) (by omega) a unit
  have v := movingCut (k:=3) (s:=3*(n*n)/2) (t:=3*x/2) ne (by omega) (by omega) a unit
  unfold row
  rw [abs_le] at *
  omega

def band (x n H : ℕ) (a : ℕ → ℤ) :=
  ∑ e ∈ Ioc n H, row x n e a

theorem motion {n x H : ℕ} (lo : n*n ≤ x) (hi : x < (n+1)*(n+1))
    (a : ℕ → ℤ) (unit : ∀ d, |a d| ≤ 1) :
    |band x n H a - band (n*n) n H a| ≤ 7*((H-n : ℕ):ℤ) := by
  unfold band
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ Ioc n H, (7:ℤ) := sum_le_sum fun e he =>
      rowChange (mem_Ioc.mp he).1 lo hi a unit
    _ = _ := by rw [sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_comm]

theorem rowSize (x n e : ℕ) (a : ℕ → ℤ) (unit : ∀ d, |a d| ≤ 1) :
    |row x n e a| ≤ ((e-1-n : ℕ):ℤ) := by
  unfold row boundary
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ Ioc n (e-1), (1:ℤ) := by
      refine sum_le_sum fun d _ => ?_
      have p : |a d*a e| ≤ 1 := by
        rw [abs_mul]
        simpa using mul_le_mul (unit d) (unit e) (abs_nonneg _) (by decide : (0:ℤ) ≤ 1)
      rw [abs_mul] at p
      split_ifs <;> simp [p]
    _ = _ := by simp [Nat.card_Ioc]

-- The two arrays agree before p, and have no later entries.
def LastChange (a b : ℕ → ℤ) (p : ℕ) : Prop :=
  (∀ i, i < p → a i = b i) ∧ (∀ i, p < i → a i = 0 ∧ b i = 0)

theorem lastBound {x n H p : ℕ} {a b : ℕ → ℤ}
    (ua : ∀ d, |a d| ≤ 1) (ub : ∀ d, |b d| ≤ 1) (change : LastChange a b p) :
    |band x n H a - band x n H b| ≤ 2*((H-n : ℕ):ℤ) := by
  have eq (e : ℕ) (ne : e ≠ p) : row x n e a = row x n e b := by
    rcases lt_or_gt_of_ne ne with h|h
    · have aux (T : ℕ) : boundary T n e a = boundary T n e b := by
        unfold boundary
        refine sum_congr rfl fun d hd => ?_
        obtain ⟨_,hu⟩ := mem_Ioc.mp hd
        rw [change.1 d (by omega),change.1 e h]
      unfold row
      rw [aux,aux]
    · obtain ⟨l,r⟩ := change.2 e h
      simp [row,boundary,l,r]
  unfold band
  rw [← sum_sub_distrib]
  by_cases hp : p ∈ Ioc n H
  · rw [sum_eq_single_of_mem p hp (fun e _ he => sub_eq_zero.mpr (eq e he))]
    have a1 := rowSize x n p a ua
    have b1 := rowSize x n p b ub
    have ph := (mem_Ioc.mp hp).2
    rw [abs_le] at a1 b1 ⊢
    omega
  · rw [sum_eq_zero (fun i hi => sub_eq_zero.mpr (eq i (by rintro rfl; contradiction)))]
    simp

theorem transport {n x H p : ℕ} (lo : n*n ≤ x) (hi : x < (n+1)*(n+1))
    {a b : ℕ → ℤ} (ua : ∀ d, |a d| ≤ 1) (ub : ∀ d, |b d| ≤ 1)
    (change : LastChange a b p) :
    |band x n H a - band (n*n) n H b| ≤ 9*((H-n : ℕ):ℤ) := by
  have h := motion (H:=H) lo hi a ua
  have k := lastBound (x:=n*n) (n:=n) (H:=H) ua ub change
  rw [abs_le] at h k ⊢
  omega

theorem drift {B B' T T' I I' M : ℤ} (data : |B-B'| ≤ 9*M)
    (tail : |T-T'| ≤ 9*M) (i : |I| ≤ 2*M) (j : |I'| ≤ 2*M) :
    |(B-T-I)-(B'-T'-I')| ≤ 22*M := by
  rw [abs_le] at *
  omega

theorem terminalDrift {m r M : ℤ} (h : 0 ≤ m) (k : 0 ≤ r) (a : m ≤ M) (b : r ≤ M)
    (near : |m-r| ≤ 1) :
    |m*(m-1)/2-r*(r-1)/2| ≤ M := by
  rw [abs_le] at near
  rcases (show m = r ∨ m = r+1 ∨ r = m+1 by omega) with e|e|e
  · rw [e]; simp; omega
  · have eq : m*(m-1)=r*(r-1)+2*r := by rw [e]; ring
    rw [eq,abs_le]; omega
  · have eq : r*(r-1)=m*(m-1)+2*m := by rw [e]; ring
    rw [eq,abs_le]; omega

-- Add the terminal band back before bounding. Only the constant triangle remains.
theorem jointDrift {B B' I I' C C' M : ℤ} (data : |B-B'| ≤ 9*M)
    (tail : |C-C'| ≤ M) (i : |I| ≤ 2*M) (j : |I'| ≤ 2*M) :
    |(B-I+C)-(B'-I'+C')| ≤ 14*M := by
  rw [abs_le] at *
  omega

theorem squareReduction (f : ℕ → ℤ) (K C : ℕ)
    (move : ∀ n x : ℕ, 1 ≤ n → n*n ≤ x → x < (n+1)*(n+1) →
      |f x - f (n*n)| ≤ (K:ℤ)*((Nat.sqrt (3*x)-n : ℕ):ℤ))
    (base : ∀ n : ℕ, 1 ≤ n → |f (n*n)| ≤ (C:ℤ)*n) (x : ℕ) (hx : 1 ≤ x) :
    |f x| ≤ ((C:ℤ)+2*K)*Nat.sqrt x := by
  let n := Nat.sqrt x
  have lo : n*n ≤ x := Nat.sqrt_le _
  have hi : x < (n+1)*(n+1) := Nat.lt_succ_sqrt _
  have pos : 1 ≤ n := Nat.le_sqrt.mpr (by omega)
  have size : Nat.sqrt (3*x) ≤ 3*n := by
    rw [← Nat.lt_succ_iff, Nat.sqrt_lt]
    nlinarith
  have cap : ((Nat.sqrt (3*x)-n : ℕ):ℤ) ≤ 2*(n:ℤ) := by omega
  have p := (move n x pos lo hi).trans (mul_le_mul_of_nonneg_left cap (by positivity : (0:ℤ) ≤ K))
  have q := base n pos
  change |f x| ≤ ((C:ℤ)+2*K)*n
  rw [abs_le] at p q ⊢
  constructor <;> linarith
-- Consecutive slices of a single signed balance, one per available owner.
theorem allocate (z : ℤ) (C n : ℕ) (h : |z| ≤ (C:ℤ)*n) :
    ∃ pay : ℕ → ℤ, (∀ i < n, |pay i| ≤ C) ∧ ∑ i ∈ range n, pay i = z := by
  induction n generalizing z with
  | zero =>
    simp only [Nat.cast_zero,mul_zero] at h
    refine ⟨fun _ => 0, ?_, ?_⟩
    · simp
    · rw [sum_range_zero]; rw [abs_le] at h; omega
  | succ n ih =>
    let u := min (C:ℤ) (max (-(C:ℤ)) z)
    have p : |u| ≤ C := by unfold u; rw [abs_le]; omega
    have q : |z-u| ≤ (C:ℤ)*n := by
      rw [Nat.cast_succ,mul_add,mul_one,abs_le] at h
      have e : (0:ℤ) ≤ C*(n:ℤ) := by positivity
      unfold u
      rw [abs_le]; omega
    obtain ⟨f,hf,eq⟩ := ih (z-u) q
    refine ⟨fun i => if i=n then u else f i, ?_, ?_⟩
    · intro i hi
      change |if i = n then u else f i| ≤ C
      split
      · exact p
      · exact hf i (by omega)
    · rw [sum_range_succ]
      have a : (∑ i ∈ range n, if i = n then u else f i) = ∑ i ∈ range n, f i :=
        sum_congr rfl fun i hi => ite_eq_right (Nat.ne_of_lt (mem_range.mp hi))
      rw [a,eq,ite_eq_left rfl]; ring

theorem ownerIff (z : ℤ) (C n : ℕ) :
    (∃ pay : ℕ → ℤ, (∀ i < n, |pay i| ≤ C) ∧ ∑ i ∈ range n, pay i = z) ↔
    |z| ≤ (C:ℤ)*n := by
  refine ⟨?_,allocate z C n⟩
  rintro ⟨f,h,rfl⟩
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range n, (C:ℤ) := sum_le_sum fun i hi => h i (mem_range.mp hi)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

#print axioms allocate
#print axioms ownerIff
#print axioms suffix
#print axioms allDepths
#print axioms sameBlock
#print axioms oneNew
#print axioms movingCut
#print axioms rowChange
#print axioms motion
#print axioms rowSize
#print axioms lastBound
#print axioms transport
#print axioms drift
#print axioms terminalDrift
#print axioms jointDrift
#print axioms squareReduction
end DepthImbalance
