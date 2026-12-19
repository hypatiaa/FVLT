import AdaptiveCore
import Depth720720

/- Candidate. Compile against the published RouteWitness/Four/Upper (Lean 4.36.0). -/
namespace RouteClockAdaptive
open RouteWitness

/-- First-prime division enumeration, bounded by route length. -/
def words : Nat → Nat → List Route
  | 0, n => if n = 1 then [[]] else []
  | k+1, n => ps.flatMap (fun p =>
      if n % p = 0 then (words k (n/p)).map (List.cons p) else [])

theorem mem_words_iff (k n : Nat) (r : Route) :
    r ∈ words k n ↔ r.length = k ∧ r.prod = n ∧ good r := by
  induction k generalizing n r with
  | zero =>
    cases r <;> by_cases h : n = 1 <;> simp_all [words,good] <;> omega
  | succ k ih =>
    constructor
    · intro h
      simp only [words,List.mem_flatMap] at h
      obtain ⟨p,hp,h⟩ := h
      split at h
      next hd =>
        obtain ⟨tail,ht,he⟩ := List.mem_map.mp h
        subst r
        obtain ⟨hlen,hprod,hgood⟩ := (ih (n/p) tail).mp ht
        refine ⟨by simp [hlen], ?_, ?_⟩
        · change p * tail.prod = n
          rw [hprod]
          simpa [hd] using Nat.mod_add_div n p
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact hp
          · exact hgood q hq
      next => simp at h
    · rintro ⟨hlen,hprod,hgood⟩
      cases r with
      | nil => simp at hlen
      | cons p tail =>
        have hp : p ∈ ps := hgood p (by simp)
        have ht : good tail := fun q hq => hgood q (by simp [hq])
        change p * tail.prod = n at hprod
        have hd : n % p = 0 := Nat.mod_eq_zero_of_dvd ⟨tail.prod,hprod.symm⟩
        have he : tail.prod = n/p := by
          rw [← hprod, Nat.mul_div_cancel_left _ (pos p hp)]
        have hm := (ih (n/p) tail).mpr ⟨by simpa using hlen,he,ht⟩
        simp only [words,List.mem_flatMap]
        refine ⟨p,hp,?_⟩
        rw [ite_eq_left hd]
        exact List.mem_map.mpr ⟨tail,hm,rfl⟩

def allRoutes : List Route := words 10 720720
def final (r : Route) : Nat := clock 1 r
def fibre (f : Nat) : List Route := allRoutes.filter (fun r => final r == f)

theorem valid_iff_mem (r : Route) : valid 720720 r = true ↔ r ∈ allRoutes := by
  constructor
  · intro h
    obtain ⟨ep,g⟩ := unpack h
    have len := depth_ok r g 10 (by rw [ep]; exact depth720720)
    exact (mem_words_iff 10 720720 r).mpr ⟨len,ep,g⟩
  · intro h
    obtain ⟨_,ep,g⟩ := (mem_words_iff 10 720720 r).mp h
    simpa [valid,good,ps,List.all_eq_true] using And.intro ep g

/-- A finite radix partition. On keys in [lo,lo+2^k), terminal nonempty
    buckets are precisely the final-time fibres. No huge association-list scan. -/
def buckets (key : Route → Nat) : Nat → Nat → List Route → List (List Route)
  | 0, _, C => if C = [] then [] else [C]
  | k+1, lo, C =>
      if C = [] then [] else
        let mid := lo + 2^k
        buckets key k lo (C.filter (fun r => decide (key r < mid))) ++
        buckets key k mid (C.filter (fun r => decide (¬ key r < mid)))

/-- Coverage does not even need the key range: all equal keys remain together.
    This is sufficient for the universal upper-bound bridge. -/
theorem covered (key : Route → Nat) (k lo : Nat) (C : List Route)
    (r : Route) (hr : r ∈ C) :
    ∃ B ∈ buckets key k lo C, ∀ s ∈ C, key s = key r → s ∈ B := by
  induction k generalizing lo C with
  | zero =>
    have hn : C ≠ [] := by intro he; simp [he] at hr
    exact ⟨C,by simp [buckets,hn],fun s hs _ => hs⟩
  | succ k ih =>
    let mid := lo + 2^k
    have hne : C ≠ [] := by intro he; simp [he] at hr
    simp only [buckets,ite_eq_right hne]
    by_cases h : key r < mid
    · let D := C.filter (fun s => decide (key s < mid))
      have hd : r ∈ D := by simp [D,hr,h]
      obtain ⟨B,hB,hCov⟩ := ih lo D hd
      refine ⟨B,List.mem_append.mpr (Or.inl hB),?_⟩
      intro s hs he
      exact hCov s (by simp [D,hs,he,h]) he
    · let D := C.filter (fun s => decide (¬ key s < mid))
      have hd : r ∈ D := by simp [D,hr,Nat.le_of_not_gt h]
      obtain ⟨B,hB,hCov⟩ := ih mid D hd
      refine ⟨B,List.mem_append.mpr (Or.inr hB),?_⟩
      intro s hs he
      exact hCov s (by simp [D,hs,he,Nat.le_of_not_gt h]) he

def groups : List (List Route) := buckets final 20 0 allRoutes

def upperCheck : Bool := groups.all (can 3)

theorem upper_of_check (h : upperCheck = true) (f : Nat) : Can 3 (fibre f) := by
  by_cases he : fibre f = []
  · exact Can.done (by simp [Identified,he])
  · obtain ⟨r,hr⟩ : ∃ r, r ∈ fibre f := by
      cases hlist : fibre f with
      | nil => exact False.elim (he hlist)
      | cons a as => exact ⟨a,by simp⟩
    have hrf := List.mem_filter.mp hr
    obtain ⟨B,hB,hCov⟩ := covered final 20 0 allRoutes r hrf.1
    have hAll : ∀ C ∈ groups, can 3 C = true := by
      simpa [upperCheck,List.all_eq_true] using h
    apply can_mono ((can_iff 3 B).mp (hAll B hB))
    intro s hs
    have hsf := List.mem_filter.mp hs
    have er : final r = f := by simpa using hrf.2
    have es : final s = f := by simpa using hsf.2
    exact hCov s hsf.1 (es.trans er.symm)

/-- Worst-fibre certificate: actual routes, not just an abstract table. -/
def hard : List Route := [
  [2,3,2,5,3,7,2,13,2,11],
  [2,3,7,5,2,2,3,13,2,11],
  [2,3,7,5,2,11,3,2,2,13],
  [5,3,2,7,2,2,3,13,2,11],
  [5,3,2,7,2,11,3,2,2,13]]

theorem hard_valid : hard.all (fun r => valid 720720 r && (final r == 102321)) = true := by
  decide +kernel

theorem hard_no_two_bool : can 2 hard = false := by decide +kernel
theorem hard_no_two : ¬ Can 2 hard := by
  intro h
  have hh := (can_iff 2 hard).mpr h
  simp [hard_no_two_bool] at hh

theorem hard_yes_three : Can 3 hard := (can_iff 3 hard).mp (by decide +kernel)
theorem hard_fixed_three : separatesB [2,4,7] hard = true := by decide +kernel

theorem hard_subset (r : Route) (hr : r ∈ hard) : r ∈ fibre 102321 := by
  have hv := (List.all_eq_true.mp hard_valid) r hr
  simp only [Bool.and_eq_true] at hv
  have hh := hv
  exact List.mem_filter.mpr ⟨(valid_iff_mem r).mp hh.1,hh.2⟩

theorem lower720720 : ¬ Can 2 (fibre 102321) := by
  intro h
  exact hard_no_two (can_mono h hard_subset)

/-- Main mathematical adapter, with the finite check isolated. -/
theorem optimal_of_check (h : upperCheck = true) :
    (∀ f : Nat, Can 3 (fibre f)) ∧ ¬ Can 2 (fibre 102321) :=
  ⟨upper_of_check h,lower720720⟩

def exactAt (test : Nat → List Route → Bool) (k : Nat) (C : List Route) : Bool :=
  test k C && (k == 0 || !(test (k-1) C))
def histogram (test : Nat → List Route → Bool) : List Nat :=
  [0,1,2,3].map (fun k => (groups.filter (exactAt test k)).length)
def sameDepthCheck : Bool := groups.all (fun C =>
  [0,1,2,3].all (fun k => can k C == fixedCan k C))

#print axioms can_iff
#print axioms mem_words_iff
#print axioms valid_iff_mem
#print axioms optimal_of_check

end RouteClockAdaptive
