import FVLT.FiniteObservation

/-! The limits here are in the product topology on bits, not in the integers. -/
open Set Filter Topology
open scoped Cardinal
namespace FVLT.PrimeBoundary

/-- Multiply the selected primes below n. -/
def stage (x : Cube) (n : ℕ) : Sq := approximate x (window n)

theorem stage_bit (x : Cube) (n : ℕ) (p : Nat.Primes) :
    bits (stage x n) p = true ↔ p.val < n ∧ x p = true := by
  simp only [stage, approximate, bits_encode, Finset.mem_filter, window_mem]

theorem stage_dvd (x : Cube) {m n : ℕ} (h : m ≤ n) :
    (stage x m).val ∣ (stage x n).val := by
  have hs : (stage x m).val.primeFactors ⊆ (stage x n).val.primeFactors := by
    intro k hk
    let p : Nat.Primes := ⟨k, (Nat.mem_primeFactors.mp hk).1⟩
    have H := (stage_bit x m p).mp ((bit_iff (stage x m) p).mpr hk)
    exact (bit_iff (stage x n) p).mp ((stage_bit x n p).mpr
      ⟨lt_of_lt_of_le H.1 h, H.2⟩)
  have hd := (Nat.prod_primeFactors_dvd_iff (stage x n).property.ne_zero).mpr hs
  rwa [Nat.prod_primeFactors_of_squarefree (stage x m).property] at hd

theorem stage_limit (x : Cube) :
    Tendsto (fun n => bits (stage x n)) atTop (𝓝 x) := by
  apply window_tendsto
  intro n
  funext p
  exact matches_window x (window n) p.val p.property

/-- Closure only under limits of divisibility chains of squarefree integers in X. -/
def KeepsChainLimits (X : Set Cube) : Prop :=
  ∀ (a : ℕ → Sq) (x : Cube), (∀ n, bits (a n) ∈ X) →
    (∀ n, (a n).val ∣ (a (n+1)).val) →
    Tendsto (fun n => bits (a n)) atTop (𝓝 x) → x ∈ X

variable {X : Set Cube}

theorem chain_limits_iff_full (h : range bits ⊆ X) :
    KeepsChainLimits X ↔ X = univ := by
  constructor
  · intro hc
    exact eq_univ_of_forall fun x => hc (stage x) x (fun n => h (mem_range_self _))
      (fun n => stage_dvd x (Nat.le_succ n)) (stage_limit x)
  · rintro rfl _ _ _ _ _
    exact mem_univ _

/-- Every point is already reached in one round of ordinary sequence limits. -/
theorem seqClosure_full (h : range bits ⊆ X) : seqClosure X = univ :=
  eq_univ_of_forall fun x =>
    ⟨fun n => bits (stage x n), fun _ => h (mem_range_self _), stage_limit x⟩

theorem seqClosed_iff_full (h : range bits ⊆ X) : IsSeqClosed X ↔ X = univ := by
  rw [isSeqClosed_iff, seqClosure_full h, eq_comm]

theorem closed_iff_full (h : range bits ⊆ X) : IsClosed X ↔ X = univ := by
  exact ⟨fun hc => (seqClosed_iff_full h).mp hc.isSeqClosed,
    fun e => e.symm ▸ isClosed_univ⟩

theorem cardinal_of_chain_limits (h : range bits ⊆ X) (hc : KeepsChainLimits X) :
    #X = 𝔠 := by
  rw [(chain_limits_iff_full h).mp hc, Cardinal.mk_univ, cube_card]

/-- A proper intermediate set always misses a specific limit of points it contains. -/
theorem escaping_chain (h : range bits ⊆ X) (hp : X ≠ univ) :
    ∃ x ∉ X, (∀ n, bits (stage x n) ∈ X) ∧
      (∀ n, (stage x n).val ∣ (stage x (n+1)).val) ∧
      Tendsto (fun n => bits (stage x n)) atTop (𝓝 x) := by
  obtain ⟨x,hx⟩ := not_forall.mp (fun hX => hp (Set.eq_univ_of_forall hX))
  exact ⟨x,hx,fun _ => h (mem_range_self _),fun n => stage_dvd x (Nat.le_succ n),
    stage_limit x⟩

end FVLT.PrimeBoundary
#print axioms FVLT.PrimeBoundary.stage_dvd
#print axioms FVLT.PrimeBoundary.stage_limit
#print axioms FVLT.PrimeBoundary.chain_limits_iff_full
#print axioms FVLT.PrimeBoundary.seqClosure_full
#print axioms FVLT.PrimeBoundary.seqClosed_iff_full
#print axioms FVLT.PrimeBoundary.closed_iff_full
#print axioms FVLT.PrimeBoundary.cardinal_of_chain_limits
#print axioms FVLT.PrimeBoundary.escaping_chain
