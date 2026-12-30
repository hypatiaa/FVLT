import Mathlib

namespace CrossingPhase
open Finset

def live (s : Finset ℕ) (q : ℕ) := s.filter (fun g => q ∣ g)
def dropSet (s : Finset ℕ) (q p : ℕ) := live s q \ live s (q*p)
def mass (s : Finset ℕ) (a : ℕ → ℤ) (q : ℕ) := ∑ g ∈ live s q, a g
def bill (s : Finset ℕ) (a : ℕ → ℤ) (q p : ℕ) := ∑ g ∈ dropSet s q p, a g
def phase (s : Finset ℕ) (a : ℕ → ℤ) (q p : ℕ) :=
  ∑ g ∈ live s q, (if q*p ∣ g then (p:ℤ)-1 else -1) * a g

theorem nested (s : Finset ℕ) (q p : ℕ) : live s (q*p) ⊆ live s q := by
  intro g hg
  simp only [live,mem_filter] at *
  exact ⟨hg.1,dvd_trans (dvd_mul_right q p) hg.2⟩

theorem noReturn (s : Finset ℕ) (q p t : ℕ) :
    Disjoint (dropSet s q p) (live s (q*p*t)) := by
  refine disjoint_left.mpr fun _ h k => ?_
  exact (mem_sdiff.mp h).2 (nested s (q*p) t k)

theorem step (s : Finset ℕ) (a : ℕ → ℤ) (q p : ℕ) :
    bill s a q p + mass s a (q*p) = mass s a q := by
  exact sum_sdiff (nested s q p)

theorem response (s : Finset ℕ) (a : ℕ → ℤ) (q p : ℕ) :
    phase s a q p = (p:ℤ)*mass s a (q*p) - mass s a q := by
  have same : (live s q).filter (fun g => q*p ∣ g) = live s (q*p) := by
    ext g
    simp only [live,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,dvd_trans (dvd_mul_right q p) h.2⟩,h.2⟩⟩
  unfold mass phase
  rw [← same,sum_filter,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  split <;> ring

theorem readBill (s : Finset ℕ) (a : ℕ → ℤ) (q p : ℕ) :
    (p:ℤ)*bill s a q p = ((p:ℤ)-1)*mass s a q - phase s a q p := by
  rw [response,← step s a q p]
  ring

def costs (s : Finset ℕ) (a : ℕ → ℤ) (q : ℕ) : List ℕ → List ℤ
  | [] => []
  | p::ps => bill s a q p :: costs s a (q*p) ps

theorem telescope (s : Finset ℕ) (a : ℕ → ℤ) (q : ℕ) (ps : List ℕ) :
    (costs s a q ps).sum + mass s a (q*ps.prod) = mass s a q := by
  induction ps generalizing q with
  | nil => simp [costs]
  | cons p ps ih =>
    rw [costs,List.sum_cons,List.prod_cons,← mul_assoc,add_assoc,ih,step]

theorem complete (s : Finset ℕ) (a : ℕ → ℤ) (ps : List ℕ)
    (h : ∀ g ∈ s, 0 < g ∧ g < ps.prod) :
    (costs s a 1 ps).sum = ∑ g ∈ s, a g := by
  have z : live s ps.prod = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro g hg
    obtain ⟨hs,hd⟩ := mem_filter.mp hg
    exact (not_le.mpr (h g hs).2) (Nat.le_of_dvd (h g hs).1 hd)
  have v := telescope s a 1 ps
  rw [one_mul] at v
  have one : live s 1 = s := by simp [live]
  simpa only [mass,z,one,sum_empty,add_zero] using v

def slots (b : ℤ) : ℕ := (b.natAbs+5)/6

theorem slotsSpec (b : ℤ) (n : ℕ) : slots b ≤ n ↔ |b| ≤ 6*(n:ℤ) := by
  unfold slots
  rw [← Int.natCast_natAbs]
  omega

def need (bs : List ℤ) : ℕ := (bs.map slots).sum

theorem totalBound (bs : List ℤ) : |bs.sum| ≤ 6*(need bs:ℤ) := by
  induction bs with
  | nil => simp [need]
  | cons b bs ih =>
    have h := (slotsSpec b (slots b)).mp le_rfl
    have r : need (b::bs) = slots b + need bs := by simp [need]
    rw [r,List.sum_cons]
    exact (abs_add_le _ _).trans (by omega)

def owners (bs : List ℤ) (j : ℕ) : Finset ℕ :=
  Ico (need (bs.take j)) (need (bs.take j)+slots bs[j]!)

theorem ownerCount (bs : List ℤ) (j : ℕ) : (owners bs j).card = slots bs[j]! := by
  simp [owners]

theorem monotoneNeed (bs : List ℤ) {i j : ℕ} (h : i ≤ j) :
    need (bs.take i) ≤ need (bs.take j) := by
  have a := List.take_append_drop i (bs.take j)
  rw [List.take_take,min_eq_left h] at a
  have e := congrArg need a
  simp only [need,List.map_append,List.sum_append] at e
  unfold need
  omega

theorem rightEnd (bs : List ℤ) (i : ℕ) (h : i < bs.length) :
    need (bs.take i)+slots bs[i]! = need (bs.take (i+1)) := by
  rw [List.take_succ_eq_append_getElem h,getElem!_pos bs i h]
  unfold need
  rw [List.map_append,List.sum_append]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

theorem distinct (bs : List ℤ) {i j : ℕ} (h : i < j) (hj : j < bs.length) :
    Disjoint (owners bs i) (owners bs j) := by
  apply disjoint_left.mpr
  intro d hi hd
  have k := (mem_Ico.mp hi).2
  rw [rightEnd bs i (lt_trans h hj)] at k
  exact (not_lt_of_ge (mem_Ico.mp hd).1) (lt_of_lt_of_le k (monotoneNeed bs h))

theorem available (bs : List ℤ) {r i : ℕ} (h : need bs ≤ r) (hi : i < bs.length) :
    owners bs i ⊆ range r := by
  intro d hd
  have k := (mem_Ico.mp hd).2
  rw [rightEnd bs i hi] at k
  have e := monotoneNeed bs (show i+1 ≤ bs.length from hi)
  rw [List.take_length] at e
  exact mem_range.mpr (lt_of_lt_of_le k (le_trans e h))

theorem certificate (s : Finset ℕ) (a : ℕ → ℤ) (ps : List ℕ) (diag : ℤ)
    (r : ℕ) (h : ∀ g ∈ s, 0 < g ∧ g < ps.prod)
    (cap : need (diag :: costs s (fun g => 2*a g) 1 ps) ≤ r) :
    |diag + 2*(∑ g ∈ s, a g)| ≤ 6*(r:ℤ) := by
  have b := totalBound (diag :: costs s (fun g => 2*a g) 1 ps)
  rw [List.sum_cons,complete s _ ps h,← mul_sum] at b
  exact b.trans (by omega)

def byGap (pairs : Finset (ℕ × ℕ)) (v : ℕ × ℕ → ℤ) (g : ℕ) : ℤ :=
  ∑ i ∈ pairs with i.2 - i.1 = g, v i

theorem pairCertificate (pairs : Finset (ℕ × ℕ)) (gaps : Finset ℕ)
    (v : ℕ × ℕ → ℤ) (ps : List ℕ) (diag : ℤ) (r : ℕ)
    (valid : ∀ i ∈ pairs, i.2 - i.1 ∈ gaps)
    (h : ∀ g ∈ gaps, 0 < g ∧ g < ps.prod)
    (cap : need (diag :: costs gaps (fun g => 2 * byGap pairs v g) 1 ps) ≤ r) :
    |diag + 2*(∑ i ∈ pairs, v i)| ≤ 6*(r:ℤ) := by
  have eq : ∑ g ∈ gaps, byGap pairs v g = ∑ i ∈ pairs, v i :=
    sum_fiberwise_of_maps_to (g := fun i : ℕ × ℕ => i.2 - i.1) valid v
  rw [← eq]
  exact certificate gaps (byGap pairs v) ps diag r h cap

theorem target (diag X m u B : ℤ) (h : diag + 2*B = 2*X+m^2+u^2)
    (n r : ℕ) (size : r ≤ n) (cap : |diag + 2*B| ≤ 6*(r:ℤ)) :
    |2*X+m^2+u^2| ≤ 6*(n:ℤ) := by
  rw [← h]
  omega

theorem rounding66 :
    (20:ℤ) + 52 + 12 + 12 = 6*16 ∧ need [20,52,12,12] = 17 := by decide

theorem obstruction36 : (49:ℤ) > 6*8 := by decide

#print axioms nested
#print axioms noReturn
#print axioms step
#print axioms response
#print axioms readBill
#print axioms telescope
#print axioms complete
#print axioms slotsSpec
#print axioms totalBound
#print axioms ownerCount
#print axioms monotoneNeed
#print axioms rightEnd
#print axioms distinct
#print axioms available
#print axioms certificate
#print axioms pairCertificate
#print axioms target
#print axioms rounding66
#print axioms obstruction36
end CrossingPhase
