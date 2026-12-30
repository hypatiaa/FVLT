import Mathlib
namespace PhaseVariation
open Finset

def tv (xs : List ℤ) : ℤ := (xs.map (fun x => |x|)).sum
def pos (xs : List ℤ) : ℤ := (xs.map (fun x => max x 0)).sum
def neg (xs : List ℤ) : ℤ := (xs.map (fun x => max (-x) 0)).sum

theorem split (xs : List ℤ) :
    tv xs = pos xs + neg xs ∧ xs.sum = pos xs - neg xs := by
  induction xs with
  | nil => simp [tv,pos,neg]
  | cons x xs ih =>
    unfold tv pos neg at *
    simp only [List.map_cons,List.sum_cons,abs_eq_max_neg] at *
    omega

theorem variation (xs : List ℤ) :
    tv xs = |xs.sum| + 2*min (pos xs) (neg xs) := by
  obtain ⟨h,k⟩ := split xs
  rw [abs_eq_max_neg]
  omega

theorem unavoidable (xs : List ℤ) : |xs.sum| ≤ tv xs := by
  induction xs with
  | nil => simp [tv]
  | cons x xs ih =>
    unfold tv at *
    rw [List.sum_cons,List.map_cons,List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

theorem offset (xs : List ℤ) (D W : ℤ) (h : W = D + 2*xs.sum) :
    2*tv xs = |W-D| + 4*min (pos xs) (neg xs) := by
  rw [h,add_sub_cancel_left,abs_mul,variation]
  norm_num
  ring

def bills (A : ℕ → ℤ) (q : ℕ) : List ℕ → List ℤ
  | [] => []
  | p::ps => (A q - A (q*p)) :: bills A (q*p) ps

theorem total (A : ℕ → ℤ) (q : ℕ) (ps : List ℕ) :
    (bills A q ps).sum = A q - A (q*ps.prod) := by
  induction ps generalizing q with
  | nil => simp [bills]
  | cons p ps ih =>
    rw [bills,List.sum_cons,ih,List.prod_cons,← mul_assoc]
    ring

theorem compress (A : ℕ → ℤ) (q p t : ℕ) (ps : List ℕ) :
    tv (bills A q ((p*t)::ps)) ≤ tv (bills A q (p::t::ps)) := by
  have h := abs_add_le (A q - A (q*p)) (A (q*p) - A (q*p*t))
  rw [sub_add_sub_cancel] at h
  simp only [bills,tv,List.map_cons,List.sum_cons,← mul_assoc]
  omega

theorem lastSix (A : ℕ → ℤ) (q : ℕ) (ps : List ℕ)
    (h : A (q*6) = 0) (k : A (q*ps.prod) = 0) :
    tv (bills A q [6]) ≤ tv (bills A q ps) := by
  have b := unavoidable (bills A q ps)
  rw [total,k,sub_zero] at b
  simpa [tv,bills,h] using b

def fee (z : ℤ) : ℕ := (z.natAbs+2)/3
def used (xs : List ℤ) : ℕ := (xs.map fee).sum
theorem rounded (xs : List ℤ) :
    tv xs ≤ 3*(used xs:ℤ) ∧ 3*(used xs:ℤ) ≤ tv xs + 2*(xs.length:ℤ) := by
  induction xs with
  | nil => simp [tv,used]
  | cons x xs ih =>
    unfold tv used at *
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [← Int.natCast_natAbs]
    unfold fee at *
    omega

def slots (u : List ℤ) (x : ℤ) := Ico (used u) (used u + fee x)

theorem capacity (u : List ℤ) (x : ℤ) : |x| ≤ 3*((slots u x).card:ℤ) := by
  simp only [slots,Nat.card_Ico,Nat.add_sub_cancel_left]
  rw [← Int.natCast_natAbs]
  unfold fee
  omega

theorem noReuse (u v : List ℤ) (x y : ℤ) :
    Disjoint (slots u x) (slots (u++x::v) y) := by
  apply disjoint_left.mpr
  intro i a b
  have h := (mem_Ico.mp a).2
  have k := (mem_Ico.mp b).1
  simp only [used,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at h k
  omega

theorem available {u v : List ℤ} {x : ℤ} {r : ℕ}
    (h : used (u++x::v) ≤ r) : slots u x ⊆ range r := by
  intro i hi
  have k := (mem_Ico.mp hi).2
  simp only [used,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at h k
  exact mem_range.mpr (by omega)

def partners (s : Finset ℕ) (q d : ℕ) :=
  s.filter (fun e => d < e ∧ q ∣ e-d)

theorem five (s : Finset ℕ) (q d : ℕ)
    (width : ∀ e ∈ s, e-d < 6*q) : (partners s q d).card ≤ 5 := by
  have h : partners s q d ⊆ (Icc 1 5).image (fun k : ℕ => d + q*k) := by
    intro e he
    obtain ⟨a,b,k,hk⟩ := mem_filter.mp he
    have lt := width e a
    have l : 0 < k := by
      by_contra! u
      have z : k = 0 := by omega
      rw [z,mul_zero] at hk
      omega
    have r : k < 6 := by
      by_contra! u
      have p := Nat.mul_le_mul_right q u
      rw [mul_comm k q] at p
      omega
    exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨l,by omega⟩,by omega⟩
  exact (card_le_card h).trans (card_image_le.trans (by decide))

def live (s : Finset ℕ) (f : ℕ → ℕ → ℤ) (q : ℕ) :=
  ∑ d ∈ s, ∑ e ∈ partners s q d, f d e

theorem tailBound (s : Finset ℕ) (f : ℕ → ℕ → ℤ) (q : ℕ)
    (width : ∀ d ∈ s, ∀ e ∈ s, e-d < 6*q)
    (weight : ∀ d ∈ s, ∀ e ∈ s, |f d e| ≤ 2) :
    |live s f q| ≤ 10*(s.card:ℤ) := by
  have h : |live s f q| ≤ ∑ _d ∈ s, (10:ℤ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun d hd => ?_
    apply (abs_sum_le_sum_abs _ _).trans
    have k : (∑ e ∈ partners s q d, |f d e|) ≤ ∑ _e ∈ partners s q d, (2:ℤ) :=
      sum_le_sum fun e he => weight d hd e (mem_filter.mp he).1
    have r := five s q d (width d hd)
    rw [sum_const,nsmul_eq_mul] at k
    omega
  rw [sum_const,nsmul_eq_mul,mul_comm] at h
  exact h

theorem dropBound (s : Finset ℕ) (f : ℕ → ℕ → ℤ) (q p : ℕ) :
    |live s f q - live s f (q*p)| ≤
    live s (fun d e => |f d e|) q - live s (fun d e => |f d e|) (q*p) := by
  unfold live
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun d _ => ?_
  have sub : partners s (q*p) d ⊆ partners s q d := by
    intro e he
    obtain ⟨a,b,h⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨a,b,dvd_trans (dvd_mul_right q p) h⟩
  rw [← sum_sdiff_eq_sub sub,← sum_sdiff_eq_sub sub]
  exact abs_sum_le_sum_abs _ _

theorem suffix (s : Finset ℕ) (f : ℕ → ℕ → ℤ) (q : ℕ) (ps : List ℕ) :
    tv (bills (live s f) q ps) ≤ live s (fun d e => |f d e|) q := by
  induction ps generalizing q with
  | nil =>
    simp only [tv,bills,List.map_nil,List.sum_nil,live]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  | cons p ps ih =>
    simp only [tv,bills,List.map_cons,List.sum_cons]
    have h := ih (q*p)
    unfold tv at h
    have b := dropBound s f q p
    omega

theorem tailVariation (s : Finset ℕ) (f : ℕ → ℕ → ℤ) (q : ℕ) (ps : List ℕ)
    (width : ∀ d ∈ s, ∀ e ∈ s, e-d < 6*q)
    (weight : ∀ d ∈ s, ∀ e ∈ s, |f d e| ≤ 2) :
    tv (bills (live s f) q ps) ≤ 10*(s.card:ℤ) := by
  apply (suffix s f q ps).trans
  apply (le_abs_self _).trans
  exact tailBound s (fun d e => |f d e|) q width (by simpa using weight)

theorem bound (xs : List ℤ) (D W r n : ℤ) (eq : W = D + 2*xs.sum)
    (budget : |D| + 6*(used xs:ℤ) ≤ 6*r) (size : r ≤ n) : |W| ≤ 6*n := by
  have b := abs_le.mp (unavoidable xs)
  have d := abs_le.mp (le_refl |D|)
  have h := (rounded xs).1
  rw [abs_le]; omega

theorem via (A : ℕ → ℤ) (q p : ℕ) (ps : List ℕ)
    (z : A (q*p*ps.prod) = 0) :
    |A q - A (q*p)| + |A (q*p)| ≤ tv (bills A q (p::ps)) := by
  have h := unavoidable (bills A (q*p) ps)
  rw [total,z,sub_zero] at h
  rw [bills]
  exact add_le_add (le_refl _) h

theorem forced900 (A : ℕ → ℤ)
    (a : A 2 = 0) (b : A 4 = -55) (c : A 6 = -50) (d : A 12 = -75)
    (p : ℕ) (ps : List ℕ) (legal : p = 2 ∨ p = 3 ∨ p = 6)
    (z : A (2*p*ps.prod) = 0) :
    100 ≤ tv (bills A 2 (p::ps)) := by
  apply le_trans _ (via A 2 p ps z)
  rcases legal with rfl|rfl|rfl <;> norm_num [a,b,c,d]

theorem linearTail (s : Finset ℕ) (f : ℕ → ℕ → ℤ) (n q : ℕ) (ps : List ℕ)
    (support : s ⊆ Ioc n (Nat.sqrt (3*n^2)))
    (late : Nat.sqrt (3*n^2) - n ≤ 6*q)
    (weight : ∀ d ∈ s, ∀ e ∈ s, |f d e| ≤ 2) :
    tv (bills (live s f) q ps) ≤ 10*(n:ℤ) := by
  have width : ∀ d ∈ s, ∀ e ∈ s, e-d < 6*q := by
    intro d hd e he
    have l := (mem_Ioc.mp (support hd)).1
    have b := (mem_Ioc.mp (support hd)).2
    have u := (mem_Ioc.mp (support he)).2
    omega
  have count := card_le_card support
  rw [Nat.card_Ioc] at count
  have top : Nat.sqrt (3*n^2) ≤ 2*n := by
    have h := Nat.sqrt_le (3*n^2)
    nlinarith
  exact (tailVariation s f q ps width weight).trans (by omega)

#print axioms split
#print axioms variation
#print axioms unavoidable
#print axioms offset
#print axioms total
#print axioms compress
#print axioms lastSix
#print axioms rounded
#print axioms capacity
#print axioms noReuse
#print axioms available
#print axioms five
#print axioms tailBound
#print axioms dropBound
#print axioms suffix
#print axioms tailVariation
#print axioms bound
#print axioms via
#print axioms forced900
#print axioms linearTail
end PhaseVariation
