import SurvivorBand

namespace ReciprocalCuts
open Finset

-- Odd support is the only support restriction needed.
def Eligible (x : ℕ) (s : Finset ℕ) : Prop :=
  ∀ d ∈ s, d % 2 = 1 ∧ d*d ≤ 3*x

theorem drop {d e T : ℕ} (hd : 0 < d) (gap : d+2 ≤ e) (large : e*e ≤ 2*T+1) :
    T/e < T/d := by
  by_contra! h
  have l := (Nat.le_div_iff_mul_le (show 0 < e by omega)).mp h
  have u := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (T/d))
  have c := Nat.mul_le_mul_left (T/d) gap
  have a : 2*(T/d) < d := by nlinarith
  have b := Nat.mul_le_mul_right d a.le
  have f := Nat.mul_le_mul gap gap
  nlinarith

theorem inject {x T : ℕ} {s : Finset ℕ} (h : Eligible x s)
    (ht : 3*x ≤ 2*T+1) : Set.InjOn (fun d => T/d) (↑s) := by
  intro d hd e he eq
  obtain ⟨od,bd⟩ := h d hd
  obtain ⟨oe,be⟩ := h e he
  change T/d = T/e at eq
  rcases lt_trichotomy d e with lt|rfl|lt
  · exact False.elim ((drop (T:=T) (d:=d) (e:=e) (by omega) (by omega) (by omega)).ne eq.symm)
  · rfl
  · exact False.elim ((drop (T:=T) (d:=e) (e:=d) (by omega) (by omega) (by omega)).ne eq)

-- Charge a raw cut only once per boundary. No clipping at the endpoints.
theorem pull {x T : ℕ} {s : Finset ℕ} (h : Eligible x s) (ht : 3*x ≤ 2*T+1)
    (f : ℕ → ℝ) : ∑ d ∈ s, f (T/d) = ∑ k ∈ s.image (fun d => T/d), f k :=
  (sum_image (inject h ht)).symm

def cuts (x : ℕ) (s : Finset ℕ) :=
  (s.image fun d => 2*x/d) ∪ (s.image fun d => (3*x/2)/d)

theorem both {x : ℕ} {s : Finset ℕ} (h : Eligible x s) (f : ℕ → ℝ) :
    ∑ d ∈ s, (f (2*x/d) + f ((3*x/2)/d)) =
    (∑ k ∈ cuts x s, f k) + (∑ k ∈ (s.image fun d => 2*x/d) ∩ (s.image fun d => (3*x/2)/d), f k) := by
  rw [sum_add_distrib, pull (T:=2*x) h (by omega), pull (T:=3*x/2) h (by omega)]
  exact sum_union_inter.symm
theorem collision {x d e : ℕ} (hx : 128 ≤ x) (hd : d*d ≤ 3*x)
    (od : d%2 = 1) (pe : e%3 ≠ 0)
    (same : 2*x/d = (3*x/2)/e) : 3*d+1 = 4*e ∨ 3*d = 4*e+1 := by
  have dp : 0 < d := by omega
  have ep : 0 < e := by omega
  let k := 2*x/d
  have a : k*d ≤ 2*x := Nat.div_mul_le_self _ _
  have b : 2*x < (k+1)*d := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self _)
  have c : k*e ≤ 3*x/2 := (Nat.le_div_iff_mul_le ep).mp same.le
  have f : 3*x/2 < (k+1)*e := (Nat.div_lt_iff_lt_mul ep).mp (by change (3*x/2)/e < 2*x/d+1; omega)
  have w : 3*d ≤ 5*k := by
    by_cases q : 15 ≤ d
    · have aux : 2*d < 3*(k+1) := by
        by_contra! hh
        nlinarith [Nat.mul_le_mul_right d hh]
      omega
    · by_contra! hh
      nlinarith [Nat.mul_le_mul (show k+1 ≤ 10 by omega) (show d ≤ 14 by omega)]
  have p : 3*d < 4*e+5 := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul_right k hh, Nat.mod_lt (3*x) (by decide : 0 < 2),
      Nat.mod_add_div (3*x) 2]
  have q : 4*e < 3*d+5 := by
    by_contra! hh
    have ce : 2*(k*e) ≤ 3*x := by omega
    nlinarith [Nat.mul_le_mul_right k hh]
  omega

theorem energy {x : ℕ} {s : Finset ℕ} (h : Eligible x s)
    (a b p : ℕ → ℝ) (ha : ∀ d ∈ s, (a d)^2 ≤ p (2*x/d))
    (hb : ∀ d ∈ s, (b d)^2 ≤ p ((3*x/2)/d)) :
    ∑ d ∈ s, (a d-b d)^2 ≤ 2 * ((∑ k ∈ cuts x s, p k) +
      ∑ k ∈ (s.image fun d => 2*x/d) ∩ (s.image fun d => (3*x/2)/d), p k) := by
  rw [← both h, mul_sum]
  exact sum_le_sum fun d hd => by nlinarith [ha d hd,hb d hd,sq_nonneg (a d+b d)]
end ReciprocalCuts
namespace VernierFlat
open Finset
theorem orientedMix {x : ℕ} (hx : 3 ≤ x) (b r : ℕ → ℝ) (A : ℝ)
    (bal : ∑ e ∈ zone x, r e = 0)
    (window : ∀ k, (∑ e ∈ Ioc (Nat.sqrt x) (min (Nat.sqrt (3*x)) k), r e) ∈ Set.Icc A (A+1)) :
    |mix x b r| ≤ ∑ d ∈ zone x, |b d| := by
  unfold mix
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  have box (T : ℕ) : response x r d T ∈ Set.Icc A (A+1) := by
    have pos : 0 < d := (Nat.zero_le _).trans_lt (mem_Ioc.mp hd).1
    have rows : (zone x).filter (fun e => d*e ≤ T) =
        Ioc (Nat.sqrt x) (min (Nat.sqrt (3*x)) (T/d)) := by
      ext e; simp only [zone, mem_filter, mem_Ioc, le_min_iff, Nat.le_div_iff_mul_le pos, Nat.mul_comm e d]
      tauto
    unfold response cut
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter, rows]
    exact window _
  have eq : (∑ e ∈ zone x, r e*cell x d e) = 0 + response x r d (2*x) - response x r d (3*x/2) := by
    rw [← bal]
    unfold response
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun e he => by rw [(top x d e hx hd he).2]; ring
  rw [eq,zero_add,abs_le]
  obtain ⟨a,c⟩ := box (2*x)
  obtain ⟨p,q⟩ := box (3*x/2)
  constructor <;> linarith

theorem orientedUpper {x : ℕ} (hx : 3 ≤ x) (r : ℕ → ℝ) (A : ℝ)
    (unit : ∀ d ∈ zone x, r d*r d = |r d|)
    (bal : ∑ e ∈ zone x, r e = 0)
    (window : ∀ k, (∑ e ∈ Ioc (Nat.sqrt x) (min (Nat.sqrt (3*x)) k), r e) ∈ Set.Icc A (A+1)) :
    2*upperX x r ≤ -(∑ d ∈ zone x, |r d| *(cell x d d-1)) := by
  have h := (abs_le.mp (orientedMix hx r r A bal window)).2
  rw [selfMix] at h
  have e : (∑ d ∈ zone x, |r d| *(cell x d d-1)) =
      (∑ d ∈ zone x, r d*r d*cell x d d) - ∑ d ∈ zone x, |r d| := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by rw [unit i hi]; ring
  linarith
end VernierFlat
namespace ReciprocalCuts
theorem noChain {x d e f : ℕ} (hx : 289 ≤ x) (hd : d*d ≤ 3*x) (he : e*e ≤ 3*x)
    (hf : x < f*f) (od : d%2 = 1) (oe : e%2 = 1) (pe : e%3 ≠ 0) (pf : f%3 ≠ 0)
    (one : 2*x/d = (3*x/2)/e) (two : 2*x/e = (3*x/2)/f) : False := by
  have a := collision (by omega : 128 ≤ x) hd od pe one
  have b := collision (by omega : 128 ≤ x) he oe pf two
  have lo : 18 ≤ f := by
    by_contra! q
    have m := Nat.mul_le_mul (show f ≤ 17 by omega) (show f ≤ 17 by omega)
    omega
  have m := Nat.mul_le_mul (show 281*f ≤ 162*d by omega) (show 281*f ≤ 162*d by omega)
  nlinarith

theorem pathEnergy (u v w : ℝ) :
    (u-v)^2 + (v-w)^2 ≤ 3*(u^2+v^2+w^2) := by
  nlinarith [sq_nonneg (u+v+w),sq_nonneg (u-w)]
end ReciprocalCuts

namespace ReciprocalCuts
open Finset
theorem sharp {x : ℕ} {s : Finset ℕ} (hx : 289 ≤ x) (h : Eligible x s)
    (hs : ∀ d ∈ s, x < d*d ∧ d%3 ≠ 0)
    (a b p : ℕ → ℝ) (ha : ∀ d ∈ s, (a d)^2 ≤ p (2*x/d))
    (hb : ∀ d ∈ s, (b d)^2 ≤ p ((3*x/2)/d)) :
    ∑ d ∈ s, (a d-b d)^2 ≤ 3 * ∑ k ∈ cuts x s, p k := by
  let H := s.image fun d => 2*x/d
  let L := s.image fun d => (3*x/2)/d
  let w := fun k => if k ∈ H ∩ L then 3*p k/2 else 3*p k
  have row (d : ℕ) (hd : d ∈ s) :
      (a d-b d)^2 ≤ w (2*x/d) + w ((3*x/2)/d) := by
    have i := ha d hd
    have j := hb d hd
    unfold w
    split_ifs with u v v
    · obtain ⟨e,he,eq⟩ := mem_image.mp (mem_inter.mp u).2
      obtain ⟨f,hf,ef⟩ := mem_image.mp (mem_inter.mp v).1
      exact (noChain hx (h f hf).2 (h d hd).2 (hs e he).1 (h f hf).1 (h d hd).1
        (hs d hd).2 (hs e he).2 ef eq.symm).elim
    · nlinarith [sq_nonneg (a d+2*b d)]
    · nlinarith [sq_nonneg (2*a d+b d)]
    · nlinarith [sq_nonneg (a d+b d)]
  refine (sum_le_sum row).trans ?_
  rw [both h]
  change (∑ k ∈ H ∪ L, w k) + (∑ k ∈ H ∩ L, w k) ≤ 3 * ∑ k ∈ H ∪ L, p k
  have sub : H ∩ L ⊆ H ∪ L := fun k hk => mem_union_left _ (mem_inter.mp hk).1
  rw [← sum_sdiff (f:=w) sub, ← sum_sdiff (f:=p) sub, mul_add, add_assoc, ← sum_add_distrib,
    mul_sum, mul_sum]
  apply le_of_eq
  congr 1
  · exact sum_congr rfl fun k hk => ite_eq_right (mem_sdiff.mp hk).2
  · exact sum_congr rfl fun k hk => by simp only [w, ite_eq_left hk]; ring
end ReciprocalCuts

#print axioms ReciprocalCuts.drop
#print axioms ReciprocalCuts.inject
#print axioms ReciprocalCuts.pull
#print axioms ReciprocalCuts.both
#print axioms ReciprocalCuts.collision
#print axioms ReciprocalCuts.energy
#print axioms VernierFlat.orientedMix
#print axioms VernierFlat.orientedUpper
#print axioms ReciprocalCuts.noChain
#print axioms ReciprocalCuts.pathEnergy
#print axioms ReciprocalCuts.sharp
