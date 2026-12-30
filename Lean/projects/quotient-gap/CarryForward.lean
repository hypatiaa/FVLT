import Mathlib

namespace CarryForward
open Finset

structure Leg where
  bill : ℤ
  floor : ℕ

def fee (x : ℤ) : ℕ := (x.natAbs + 2) / 3

def peak : List Leg → ℕ
  | [] => 0
  | a::xs => fee a.bill + max a.floor (peak xs)

def spent (xs : List Leg) : ℕ := (xs.map (fun a => fee a.bill)).sum

def net (xs : List Leg) : ℤ := (xs.map Leg.bill).sum

theorem feeSpec (z : ℤ) (b : ℕ) : fee z ≤ b ↔ |z| ≤ 3*(b:ℤ) := by
  unfold fee
  rw [← Int.natCast_natAbs]
  omega

theorem appendSpent (u v : List Leg) : spent (u++v) = spent u + spent v := by
  simp [spent]

theorem headSpent (a : Leg) (xs : List Leg) :
    spent (a::xs) = fee a.bill + spent xs := by simp [spent]

theorem prefixIff (xs : List Leg) (B : ℕ) :
    peak xs ≤ B ↔ ∀ u a v, xs = u ++ a::v → spent u + fee a.bill + a.floor ≤ B := by
  induction xs generalizing B with
  | nil =>
    constructor
    · intro _ u a v he; cases u <;> simp at he
    · intro _; exact Nat.zero_le _
  | cons x xs ih =>
    rw [peak]
    constructor
    · intro h u a v he
      cases u with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at he
        rw [← he.1]
        have z : spent [] = 0 := rfl
        rw [z]; omega
      | cons y us =>
        simp only [List.cons_append,List.cons.injEq] at he
        rw [← he.1]
        have e := (ih (B-fee x.bill)).mp (by omega) us a v he.2
        rw [headSpent]; omega
    · intro h
      have f := h [] x xs rfl
      have z : spent [] = 0 := rfl
      rw [z] at f
      have p : peak xs ≤ B-fee x.bill := by
        apply (ih _).mpr
        intro u a v he
        have k := h (x::u) a v (by rw [he]; rfl)
        rw [headSpent] at k
        omega
      omega

theorem spentLe (xs : List Leg) : spent xs ≤ peak xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih => rw [headSpent,peak]; omega

theorem overhead (xs : List Leg) (R : ℕ) (h : ∀ a ∈ xs, a.floor ≤ R) :
    peak xs ≤ spent xs + R := by
  induction xs with
  | nil => simp [peak]
  | cons a xs ih =>
    have e := h a (by simp)
    have f := ih (fun b hb => h b (by simp [hb]))
    rw [peak,headSpent]
    omega

def block (u : List Leg) (a : Leg) := Ico (spent u) (spent u + fee a.bill)

theorem capacity (u : List Leg) (a : Leg) :
    |a.bill| ≤ 3*((block u a).card:ℤ) := by
  apply (feeSpec _ _).mp
  simp [block]

theorem validBlock {B : ℕ} (u v : List Leg) (a : Leg)
    (h : peak (u++a::v) ≤ B) : block u a ⊆ range (B-a.floor) := by
  have f := (prefixIff _ _).mp h u a v rfl
  intro i hi
  have k := (mem_Ico.mp hi).2
  exact mem_range.mpr (by omega)

theorem noReuse (u v : List Leg) (a b : Leg) :
    Disjoint (block u a) (block (u++a::v) b) := by
  apply disjoint_left.mpr
  intro i ha hb
  have j := (mem_Ico.mp ha).2
  have k := (mem_Ico.mp hb).1
  rw [appendSpent,headSpent] at k
  omega

theorem signed (xs : List Leg) : |net xs| ≤ 3*(spent xs:ℤ) := by
  induction xs with
  | nil => simp [net,spent]
  | cons a xs ih =>
    have f := (feeSpec a.bill _).mp le_rfl
    have e : net (a::xs) = a.bill + net xs := by simp [net]
    rw [e,headSpent]
    exact (abs_add_le _ _).trans (by omega)

def route (A : ℕ → ℤ) (H : ℕ → ℕ) (q : ℕ) : List ℕ → List Leg
  | [] => []
  | p::ps => ⟨A q - A (q*p),H (q*p)⟩ :: route A H (q*p) ps

theorem telescope (A : ℕ → ℤ) (H : ℕ → ℕ) (q : ℕ) (ps : List ℕ) :
    net (route A H q ps) = A q - A (q*ps.prod) := by
  induction ps generalizing q with
  | nil => simp [route,net]
  | cons p ps ih =>
    have f := ih (q*p)
    unfold net at *
    rw [route,List.map_cons,List.sum_cons,f,List.prod_cons,← mul_assoc]
    simp

theorem certificate (A : ℕ → ℤ) (H : ℕ → ℕ) (ps : List ℕ) (D W : ℤ) (B r n : ℕ)
    (endMass : A (2*ps.prod) = 0) (eq : W = D + 2*A 2)
    (fit : peak (route A H 2 ps) ≤ B)
    (room : |D|+6*(B:ℤ) ≤ 6*(r:ℤ)) (size : r ≤ n) :
    |W| ≤ 6*(n:ℤ) := by
  have h := signed (route A H 2 ps)
  rw [telescope,endMass,sub_zero,abs_le] at h
  have k := (spentLe _).trans fit
  have d := abs_le.mp (le_refl |D|)
  rw [eq,abs_le]
  omega

def charge (A : ℕ → ℤ) (H P : ℕ → ℕ) (q t : ℕ) :=
  fee (A q - A t) + max (H t) (P t)

theorem lowerBound (A : ℕ → ℤ) (H P : ℕ → ℕ)
    (barrier : ∀ q p, p ∈ ([2,3,6] : List ℕ) → P q ≤ charge A H P q (q*p))
    (q : ℕ) (ps : List ℕ) (legal : ∀ p ∈ ps, p ∈ ([2,3,6] : List ℕ))
    (finish : P (q*ps.prod) = 0) :
    P q ≤ peak (route A H q ps) := by
  induction ps generalizing q with
  | nil => simpa [route,peak] using finish.le
  | cons p ps ih =>
    rw [List.prod_cons,← mul_assoc] at finish
    have b := barrier q p (legal p (by simp))
    have e := ih (q*p) (fun i hi => legal i (by simp [hi])) finish
    rw [route,peak]
    unfold charge at b
    exact b.trans (Nat.add_le_add_left (max_le_max le_rfl e) _)

theorem attain (A : ℕ → ℤ) (H P : ℕ → ℕ) (w : ℕ)
    (zero : ∀ q, w ≤ q → P q = 0)
    (nextStep : ∀ q, 0 < q → q < w →
      ∃ p ∈ ([2,3,6] : List ℕ), charge A H P q (q*p) ≤ P q)
    (q : ℕ) (hq : 0 < q) :
    ∃ ps : List ℕ, (∀ p ∈ ps, p ∈ ([2,3,6] : List ℕ)) ∧
      w ≤ q*ps.prod ∧ peak (route A H q ps) ≤ P q := by
  by_cases hw : w ≤ q
  · exact ⟨[],by simp,by simpa using hw,by simp [route,peak]⟩
  obtain ⟨p,hp,h⟩ := nextStep q hq (by omega)
  have lt : q < q*p := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> omega
  obtain ⟨ps,ok,last,c⟩ := attain A H P w zero nextStep (q*p) (by omega)
  refine ⟨p::ps,?_,?_,?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hp
    · exact ok i hi
  · rw [List.prod_cons,← mul_assoc]; exact last
  · rw [route,peak]
    exact le_trans (Nat.add_le_add_left (max_le_max le_rfl c) _) h
termination_by w-q
decreasing_by omega

theorem optimum (A : ℕ → ℤ) (H P : ℕ → ℕ) (w : ℕ)
    (zero : ∀ q, w ≤ q → P q = 0)
    (bound : ∀ q p, p ∈ ([2,3,6] : List ℕ) → P q ≤ charge A H P q (q*p))
    (nextStep : ∀ q, 0 < q → q < w →
      ∃ p ∈ ([2,3,6] : List ℕ), charge A H P q (q*p) ≤ P q)
    (B : ℕ) :
    P 2 ≤ B ↔ ∃ ps : List ℕ, (∀ p ∈ ps, p ∈ ([2,3,6] : List ℕ)) ∧
      w ≤ 2*ps.prod ∧ peak (route A H 2 ps) ≤ B := by
  constructor
  · intro h
    obtain ⟨ps,l,t,c⟩ := attain A H P w zero nextStep 2 (by decide)
    exact ⟨ps,l,t,c.trans h⟩
  · rintro ⟨ps,l,t,c⟩
    exact (lowerBound A H P bound 2 ps l (zero _ t)).trans c

theorem scaleIff (routes : ℕ → List Leg → Prop)
    (h : ∀ n xs, routes n xs → ∀ a ∈ xs, a.floor ≤ n) :
    (∃ C : ℕ, ∀ n, ∃ xs, routes n xs ∧ peak xs ≤ C*n) ↔
    (∃ C : ℕ, ∀ n, ∃ xs, routes n xs ∧ spent xs ≤ C*n) := by
  constructor
  · rintro ⟨C,b⟩
    refine ⟨C,fun n => ?_⟩
    obtain ⟨xs,t,u⟩ := b n
    exact ⟨xs,t,(spentLe xs).trans u⟩
  · rintro ⟨C,b⟩
    refine ⟨C+1,fun n => ?_⟩
    obtain ⟨xs,t,u⟩ := b n
    refine ⟨xs,t,?_⟩
    rw [Nat.add_mul,one_mul]
    exact (overhead xs n (h n xs t)).trans (Nat.add_le_add_right u n)

theorem carryBound (A : ℕ → ℤ) (H P : ℕ → ℕ) (w : ℕ)
    (zero : ∀ q, w ≤ q → P q = 0)
    (move : ∀ q, 0 < q → q < w →
      ∃ p ∈ ([2,3,6] : List ℕ), charge A H P q (q*p) ≤ P q)
    (endMass : ∀ q, w ≤ q → A q = 0)
    (D W : ℤ) (r n : ℕ) (eq : W = D + 2*A 2)
    (room : |D| + 6*(P 2:ℤ) ≤ 6*(r:ℤ)) (size : r ≤ n) :
    |W| ≤ 6*(n:ℤ) := by
  obtain ⟨ps,_,t,c⟩ := attain A H P w zero move 2 (by decide)
  exact certificate A H ps D W (P 2) r n (endMass _ t) eq c room size

#print axioms feeSpec
#print axioms appendSpent
#print axioms headSpent
#print axioms prefixIff
#print axioms spentLe
#print axioms overhead
#print axioms capacity
#print axioms validBlock
#print axioms noReuse
#print axioms signed
#print axioms telescope
#print axioms certificate
#print axioms lowerBound
#print axioms attain
#print axioms optimum
#print axioms scaleIff
#print axioms carryBound
end CarryForward
