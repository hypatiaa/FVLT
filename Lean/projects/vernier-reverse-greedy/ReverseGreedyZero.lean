import VernierHall

namespace FVLT.VernierPhoton.ReverseGreedy
open Finset
noncomputable section

local notation "μ" => ArithmeticFunction.moebius

/-- Each used positive endpoint owns a different negative endpoint in the band. -/
structure Matching (X : ℕ) where
  used : Finset ℕ
  partner : ℕ → ℕ
  inj : Set.InjOn partner used
  posBand : used ⊆ activeDenoms X
  negBand : used.image partner ⊆ activeDenoms X
  pos : ∀ p ∈ used, μ p = 1
  neg : ∀ p ∈ used, μ (partner p) = -1

def empty (X : ℕ) : Matching X where
  used := ∅
  partner := id
  inj := by simp
  posBand := by simp
  negBand := by simp
  pos := by simp
  neg := by simp

def reserve {X} (m : Matching X) (p d : ℕ) : Option (Matching X) :=
  if H : p ∉ m.used ∧ d ∉ m.used.image m.partner ∧ p ∈ activeDenoms X ∧
      d ∈ activeDenoms X ∧ μ p = 1 ∧ μ d = -1 then
    let f := fun i => if i = p then d else m.partner i
    some {
      used := insert p m.used
      partner := f
      inj := by
        intro i hi j hj he
        simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hi hj
        rcases hi with rfl | hi <;> rcases hj with rfl | hj
        · rfl
        · by_contra hne
          have he' : d = m.partner j := by simpa [f, Ne.symm hne] using he
          exact H.2.1 (mem_image.mpr ⟨j,hj,he'.symm⟩)
        · by_contra hne
          have he' : m.partner i = d := by simpa [f,hne] using he
          exact H.2.1 (mem_image.mpr ⟨i,hi,he'⟩)
        · apply m.inj hi hj
          simpa [f, ne_of_mem_of_not_mem hi H.1, ne_of_mem_of_not_mem hj H.1] using he
      posBand := insert_subset H.2.2.1 m.posBand
      negBand := by
        intro y hy
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
        rcases mem_insert.mp hi with rfl | hi
        · simpa [f] using H.2.2.2.1
        · simpa [f, ne_of_mem_of_not_mem hi H.1] using m.negBand (mem_image_of_mem m.partner hi)
      pos := by
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact H.2.2.2.2.1
        · exact m.pos i hi
      neg := by
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · simpa [f] using H.2.2.2.2.2
        · simpa [f, ne_of_mem_of_not_mem hi H.1] using m.neg i hi }
  else none

abbrev Shell := ℕ × ℕ
abbrev Edge := Shell × Shell

def consecutivePairs : List ℕ → List Shell
  | a :: b :: rest => (a,b) :: consecutivePairs rest
  | _ => []

def shells (X : ℕ) : List Shell :=
  let skip := ((Icc 1 (X/2)).filter (fun d => d.Coprime 6 ∧ μ d ≠ 0)).card % 2
  consecutivePairs (((activeDenoms X).sort (· ≤ ·)).drop skip)

def halfRank (s : Shell) : ℕ :=
  (s.1.primeFactorsList.length + s.2.primeFactorsList.length)/2 -
    (s.1.gcd s.2).primeFactorsList.length

def cell (X : ℕ) (s : Shell) : ℕ :=
  let scale := 65536
  let width := Nat.sqrt (X * 1151^2 * scale^2 / 1000000) / 2
  Nat.sqrt (s.1 * s.2 * scale^2) / width

/-- Positive supply ranks available to a negative demand (half ranks). -/
def supplyRanks (d : ℕ) : List ℕ :=
  match d with
  | 1 => [1,2] | 3 => [2,3,4] | 4 => [4,5] | 5 => [4,5]
  | k => [k]

def supplyDegree (s : ℕ) : ℕ :=
  match s with
  | 2 | 4 => 3 | 5 => 2 | _ => 1

/-- Order by supply cell, previous demand before local demand, then native
rank priorities. Endpoint order resolves ties inside a rank bucket. -/
def priority (X : ℕ) (e : Edge) : List ℕ :=
  let d := halfRank e.2
  let s := halfRank e.1
  [cell X e.1, if cell X e.1 = cell X e.2 then 1 else 0,
   (supplyRanks d).length, d, supplyDegree s, s, e.2.1, e.1.1]

def proposals (X : ℕ) : List Edge :=
  let rows := shells X
  let ps := rows.filter fun s => decide (μ s.1 = 1 ∧ μ s.2 = 1)
  let ns := rows.filter fun s => decide (μ s.1 = -1 ∧ μ s.2 = -1)
  let edges := ps.flatMap fun p => (ns.filter fun d => decide
    (halfRank p ∈ supplyRanks (halfRank d) ∧
    (cell X p = cell X d ∨ cell X p = cell X d + 1))).map (p, ·)
  edges.mergeSort (fun a b => decide (priority X a ≤ priority X b))

def accept {X} (m : Matching X) (e : Edge) : Matching X :=
  ((reserve m e.1.1 e.2.1).bind fun m' => reserve m' e.1.2 e.2.2).getD m

def reverseMatching (X : ℕ) : Matching X := (proposals X).foldl accept (empty X)

def unused {X} (m : Matching X) := activeDenoms X \ (m.used ∪ m.used.image m.partner)

theorem zero_signed_remainder {X} (m : Matching X) :
    (∑ q ∈ unused m, μ q) = ∑ q ∈ activeDenoms X, μ q := by
  have h := signed_band_decomposition X (fun _ => 1) m.used m.partner
    m.inj m.posBand m.negBand m.pos m.neg
  simp only [sub_self, sum_const_zero, zero_add, signedWeight, mul_one] at h
  unfold unused
  exact_mod_cast h.symm

def UniformSigned (v : ℕ → ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
    |(v X : ℝ)| ≤ C * (X : ℝ)^((1:ℝ)/2 + ε)

/-- The full dyadic band including squareful denominators of weight zero. -/
def bandValue (X : ℕ) : ℤ :=
  ∑ q ∈ (Ioc (X/2) X).filter (fun d => d.Coprime 6), μ q

theorem zero_remainder_eq_bandValue (X : ℕ) :
    ∑ q ∈ unused (reverseMatching X), μ q = bandValue X := by
  rw [zero_signed_remainder]
  unfold activeDenoms bandValue
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro q _
  by_cases hc : q.Coprime 6 <;> by_cases hm : μ q = 0 <;> simp [hc, hm]

/-- Discarding the signs pays for every active endpoint and yields only a
linear envelope. This suffices for losses ε ≥ 1/2. -/
theorem unconditional_envelope (X : ℕ) :
    |∑ q ∈ unused (reverseMatching X), μ q| ≤ (X - X/2 : ℕ) := by
  rw [zero_signed_remainder]
  calc
    _ ≤ ∑ q ∈ activeDenoms X, |μ q| := Finset.abs_sum_le_sum_abs _ _
    _ = ((activeDenoms X).card : ℤ) := by
      calc
        _ = ∑ _q ∈ activeDenoms X, (1 : ℤ) := by
          apply sum_congr rfl
          intro q hq
          rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
            (mem_filter.mp hq).2.2 with h | h <;> simp [h]
        _ = _ := by simp
    _ ≤ _ := by
      have h := card_le_card (filter_subset
        (fun q : ℕ => q.Coprime 6 ∧ μ q ≠ 0) (Ioc (X/2) X))
      simpa only [activeDenoms, Nat.card_Ioc, Int.ofNat_le] using h

theorem reverse_uniform_iff :
    UniformSigned (fun X => ∑ q ∈ unused (reverseMatching X), μ q) ↔
    UniformSigned bandValue := by
  simp only [zero_remainder_eq_bandValue]

#print axioms zero_signed_remainder
#print axioms reverse_uniform_iff
#print axioms unconditional_envelope
end
end FVLT.VernierPhoton.ReverseGreedy
