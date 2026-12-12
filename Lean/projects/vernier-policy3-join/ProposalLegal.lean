import ReverseGreedyZero
import CellTransport

namespace FVLT.VernierPhoton.ReverseGreedy

open Finset
local notation "μ" => ArithmeticFunction.moebius

private theorem pair_defs (qs : List ℕ) :
    consecutivePairs qs = Policy3BandHall.pairs qs := by
  match qs with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: tail => simp [consecutivePairs, Policy3BandHall.pairs, pair_defs tail]

theorem shells_eq_policy3_pairs (X : ℕ) :
    shells X = Policy3BandHall.pairs
      ((Policy3BandHall.band X).drop (Policy3BandHall.prefixOffset X)) := by
  exact pair_defs _

private theorem rank_double {s : Shell} {z : ℤ} (hz : z ≠ 0)
    (h : μ s.1 = z) (h' : μ s.2 = z) :
    Policy3BandHall.rank s = 2 * halfRank s := by
  have hm (n : ℕ) (hn : μ n = z) : (-1 : ℤ) ^ n.primeFactorsList.length = z := by
    rw [← hn, ArithmeticFunction.moebius_apply_of_squarefree]
    · rfl
    · by_contra hsf
      exact hz (hn.symm.trans (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf))
  have ht : z = 1 ∨ z = -1 :=
    h ▸ ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp (h.trans_ne hz)
  let k := s.1.primeFactorsList.length + s.2.primeFactorsList.length
  have hpow : (-1 : ℤ)^k = 1 := by
    dsimp [k]
    rw [pow_add, hm _ h, hm _ h']
    rcases ht with hz | hz <;> simp [hz]
  have heven : k % 2 = 0 := by
    by_contra hd
    have hk : k = 2 * (k / 2) + 1 := by omega
    rw [hk, pow_add, pow_mul] at hpow
    norm_num at hpow
  unfold Policy3BandHall.rank halfRank
  change k - _ = _
  omega

private theorem allowed_rank {p n : ℕ} (h : p ∈ supplyRanks n) :
    2*p = 2*n ∨ (2*p = 4 ∧ (2*n = 2 ∨ 2*n = 6)) ∨
      (2*p = 8 ∧ (2*n = 6 ∨ 2*n = 10)) ∨ (2*p = 10 ∧ 2*n = 8) := by
  unfold supplyRanks at h
  split at h <;> simp_all <;> omega

private theorem sqrt_interval (n : ℕ) :
    (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) ∧
      Real.sqrt (n : ℝ) < (Nat.sqrt n : ℝ) + 1 := by
  have h₁ : ((Nat.sqrt n : ℕ) : ℝ)^2 ≤ (n : ℝ) := by
    exact_mod_cast (Nat.sqrt_le' n)
  have h₂ : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1)^2 := by
    have hs : n < (n.sqrt + 1)^2 := by
      simpa only [Nat.succ_eq_add_one, pow_two] using Nat.lt_succ_sqrt n
    exact_mod_cast hs
  constructor
  · exact (Real.le_sqrt (by positivity) (by positivity)).2 h₁
  · exact (Real.sqrt_lt (by positivity) (by positivity)).2 h₂

private abbrev width (X : ℕ) := Nat.sqrt (X * 1151^2 * 65536^2 / 1000000) / 2

private theorem width_pos {X : ℕ} (hX : 0 < X) : 0 < width X := by
  have hm : width 1 ≤ width X := by
    unfold width
    gcongr
    omega
  have hs : 2 ≤ Nat.sqrt (1 * 1151^2 * 65536^2 / 1000000) :=
    Nat.le_sqrt.mpr (by decide)
  have h1 : 0 < width 1 := by
    change 0 < Nat.sqrt (1 * 1151^2 * 65536^2 / 1000000) / 2
    omega
  exact h1.trans_le hm

private theorem scaled_cell_interval {X : ℕ} (hX : 0 < X) (s : Shell) :
    (width X : ℝ) * (cell X s : ℝ) ≤ Real.sqrt (s.1*s.2*65536^2 : ℕ) ∧
      Real.sqrt (s.1*s.2*65536^2 : ℕ) ≤ (width X : ℝ) * ((cell X s : ℝ)+1) := by
  let m := s.1*s.2*65536^2
  have hl : width X * cell X s ≤ Nat.sqrt m := by
    change width X * (Nat.sqrt m / width X) ≤ Nat.sqrt m
    simpa [Nat.mul_comm] using Nat.div_mul_le_self (Nat.sqrt m) (width X)
  have hu : Nat.sqrt m < width X * (cell X s + 1) := by
    change Nat.sqrt m < width X * (Nat.sqrt m / width X + 1)
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ (Nat.sqrt m) (width_pos hX)
  have hl' : (width X : ℝ) * (cell X s : ℝ) ≤ (Nat.sqrt m : ℝ) := by exact_mod_cast hl
  have hu' : (Nat.sqrt m : ℝ) + 1 ≤ (width X : ℝ) * ((cell X s : ℝ)+1) := by
    exact_mod_cast (Nat.succ_le_of_lt hu)
  exact ⟨hl'.trans (sqrt_interval m).1, (sqrt_interval m).2.le.trans hu'⟩

private theorem scaled_radius (X : ℕ) :
    2 * (width X : ℝ) ≤ 65536 * Real.sqrt ((X : ℝ) * 1151^2 / 1000000) := by
  let n := X * 1151^2 * 65536^2
  have hw : 2 * width X ≤ Nat.sqrt (n / 1000000) := by
    change 2 * (Nat.sqrt (n/1000000) / 2) ≤ _
    omega
  have hn : (n / 1000000 : ℕ) * 1000000 ≤ n := Nat.div_mul_le_self _ _
  have hn' : ((n / 1000000 : ℕ) : ℝ) ≤ (65536:ℝ)^2 * ((X : ℝ) * 1151^2 / 1000000) := by
    have hn'' : ((n / 1000000 : ℕ) : ℝ) * 1000000 ≤ (n : ℝ) := by exact_mod_cast hn
    calc
      _ ≤ (n : ℝ) / 1000000 := (le_div_iff₀ (by norm_num)).mpr hn''
      _ = _ := by
        dsimp [n]
        push_cast
        ring
  have hw' : 2 * (width X : ℝ) ≤ (Nat.sqrt (n / 1000000) : ℝ) := by exact_mod_cast hw
  refine hw'.trans ((sqrt_interval _).1.trans ?_)
  exact (Real.sqrt_le_sqrt hn').trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)])

private theorem centers_near {X a b : ℕ}
    (h : |Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)| ≤
      Real.sqrt ((X : ℝ) * 1151^2 / 1000000)) :
    Policy3BandHall.near X a b := by
  wlog hab : a ≤ b generalizing a b
  · have ht := this (a := b) (b := a) (by simpa [abs_sub_comm] using h) (by omega)
    simpa [Policy3BandHall.near, max_comm, min_comm] using ht
  unfold Policy3BandHall.near
  dsimp only
  rw [max_eq_right hab, min_eq_left hab]
  let n := X * 1151^2
  let d := (b-a) * 1000000
  change (d - n)^2 ≤ 4 * a * 1000000 * n
  by_cases hn : d ≤ n
  · simp [Nat.sub_eq_zero_of_le hn]
  have hs : Real.sqrt (b : ℝ) ≤ Real.sqrt (a : ℝ) + Real.sqrt ((n : ℝ)/1000000) := by
    have h' := (abs_le.mp h).1
    dsimp [n]
    push_cast
    linarith
  have hs' := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).2 hs
  have ha := Real.sq_sqrt (by positivity : 0 ≤ (a : ℝ))
  have hb := Real.sq_sqrt (by positivity : 0 ≤ (b : ℝ))
  have hr := Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ)/1000000)
  have hd' : ((d - n : ℕ) : ℝ) ≤ 2000000 * Real.sqrt (a : ℝ) * Real.sqrt ((n : ℝ)/1000000) := by
    rw [Nat.cast_sub (by omega : n ≤ d)]
    dsimp [d]
    push_cast [Nat.cast_sub hab]
    nlinarith only [hs', ha, hb, hr]
  have hsq := (sq_le_sq₀ (by positivity) (by positivity)).2 hd'
  have hsq' : ((d-n : ℕ) : ℝ)^2 ≤ (4 * a * 1000000 * n : ℕ) := by
    rw [mul_pow, mul_pow, ha, hr] at hsq
    push_cast
    linarith only [hsq]
  exact_mod_cast hsq'

private theorem cells_near {X : ℕ} (hX : 0 < X) {p n : Shell}
    (hc : cell X p = cell X n ∨ cell X p = cell X n + 1) :
    Policy3BandHall.near X (p.1*p.2) (n.1*n.2) := by
  have hi : |(cell X p : ℝ) - (cell X n : ℝ)| ≤ 1 := by
    rcases hc with h | h <;> simp [h, Nat.cast_add]
  obtain ⟨hp₁,hp₂⟩ := scaled_cell_interval hX p
  obtain ⟨hn₁,hn₂⟩ := scaled_cell_interval hX n
  have hg := CellTransport.adjacent_cells_within (by positivity) hi hp₁ hp₂ hn₁ hn₂
  have hs (s : Shell) : Real.sqrt (s.1*s.2*65536^2 : ℕ) =
      65536 * Real.sqrt (s.1*s.2 : ℕ) := by
    push_cast only [Nat.cast_mul, Nat.cast_pow]
    change Real.sqrt ((s.1 : ℝ) * (s.2 : ℝ) * (65536 : ℝ)^2) =
      65536 * Real.sqrt ((s.1 : ℝ) * (s.2 : ℝ))
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  rw [hs p, hs n, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 65536)] at hg
  have hr := hg.trans (scaled_radius X)
  apply centers_near
  linarith

private theorem proposal_data {X : ℕ} {e : Edge} (he : e ∈ proposals X) :
    e.1 ∈ Policy3BandHall.positives X ∧ e.2 ∈ Policy3BandHall.negatives X ∧
      halfRank e.1 ∈ supplyRanks (halfRank e.2) ∧
      (cell X e.1 = cell X e.2 ∨ cell X e.1 = cell X e.2 + 1) := by
  rcases e with ⟨p,n⟩
  unfold proposals at he
  rw [List.mem_mergeSort] at he
  obtain ⟨p', hp', hn'⟩ := List.mem_flatMap.mp he
  obtain ⟨n', hn', hpn⟩ := List.mem_map.mp hn'
  cases hpn
  have hn := (List.mem_filter.mp hn').2
  simp only [decide_eq_true_eq] at hn
  exact ⟨by simpa only [shells_eq_policy3_pairs, Policy3BandHall.positives,
      Policy3BandHall.ofSign] using hp',
    by simpa only [shells_eq_policy3_pairs, Policy3BandHall.negatives,
      Policy3BandHall.ofSign] using (List.mem_filter.mp hn').1, hn⟩

/-- Every proposal of the deterministic reverse-greedy sweep is a legal
policy-3 shell edge at its actual cutoff. -/
theorem proposal_legal {X : ℕ} {e : Edge} (he : e ∈ proposals X) :
    Policy3BandHall.policy3 X e.1 e.2 := by
  have hX : 0 < X := by
    by_contra h
    have he' : X = 0 := by omega
    subst X
    have hn : proposals 0 = [] := by
      simp [proposals, shells, activeDenoms, consecutivePairs]
    simp [hn] at he
  obtain ⟨hp, hn, hr, hc⟩ := proposal_data he
  have hpSigns := (List.mem_filter.mp hp).2
  have hnSigns := (List.mem_filter.mp hn).2
  simp only [decide_eq_true_eq] at hpSigns hnSigns
  exact ⟨by
    rw [rank_double (by decide : (1 : ℤ) ≠ 0) hpSigns.1 hpSigns.2,
      rank_double (by decide : (-1 : ℤ) ≠ 0) hnSigns.1 hnSigns.2]
    exact allowed_rank hr,
    cells_near hX hc⟩

/-- The proposed shell values occur on the two sides of the indexed Hall
graph, and the corresponding negative shell is an actual neighbor. -/
theorem proposal_in_positiveNeighbors {X : ℕ} {e : Edge} (he : e ∈ proposals X) :
    ∃ (p : Fin (Policy3BandHall.positives X).length)
      (n : Fin (Policy3BandHall.negatives X).length),
      (Policy3BandHall.positives X).get p = e.1 ∧
      (Policy3BandHall.negatives X).get n = e.2 ∧ n ∈ Policy3BandHall.positiveNeighbors X p := by
  obtain ⟨hp, hn, _, _⟩ := proposal_data he
  obtain ⟨p, hp⟩ := List.get_of_mem hp
  obtain ⟨n, hn⟩ := List.get_of_mem hn
  exact ⟨p, n, hp, hn, by
    simp only [Policy3BandHall.positiveNeighbors, mem_filter, mem_univ, true_and]
    rw [hp, hn]
    exact proposal_legal he⟩

#print axioms shells_eq_policy3_pairs
#print axioms proposal_legal
#print axioms proposal_in_positiveNeighbors

end FVLT.VernierPhoton.ReverseGreedy
