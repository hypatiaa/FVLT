import FVLT.PrimeCardinality
import Mathlib.Topology.Constructions

/-! Squarefree positive integers inside the prime-indexed Boolean cube. -/
open Filter Set Topology Cardinal
namespace FVLT.PrimeBoundary

abbrev Sq := {n : ℕ // Squarefree n}

theorem positive (n : Sq) : 0 < n.val := Nat.pos_of_ne_zero n.property.ne_zero

/-- The p-bit records divisibility by p. -/
def bits (n : Sq) : Cube := fun p => decide (p.val ∣ n.val)

theorem bit_iff (n : Sq) (p : Nat.Primes) :
    bits n p = true ↔ p.val ∈ n.val.primeFactors := by
  simp [bits, Nat.mem_primeFactors, p.property, n.property.ne_zero]

theorem bits_injective : Function.Injective bits := by
  intro n m h
  have e : n.val.primeFactors = m.val.primeFactors := by
    ext k
    by_cases hk : k.Prime
    · rw [← bit_iff n ⟨k, hk⟩, ← bit_iff m ⟨k, hk⟩, h]
    · simp [Nat.mem_primeFactors, hk]
  apply Subtype.ext
  calc
    n.val = ∏ p ∈ n.val.primeFactors, p := (Nat.prod_primeFactors_of_squarefree n.property).symm
    _ = ∏ p ∈ m.val.primeFactors, p := by rw [e]
    _ = m.val := Nat.prod_primeFactors_of_squarefree m.property

def values (s : Finset Nat.Primes) : Finset ℕ := s.image Subtype.val

lemma values_prime (s : Finset Nat.Primes) (k : ℕ) (hk : k ∈ values s) : k.Prime := by
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hk
  exact p.property

/-- Empty selection gives 1. -/
def encode (s : Finset Nat.Primes) : Sq :=
  ⟨∏ p ∈ values s, p, by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hne
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (values_prime s p hp) (values_prime s q hq)).mpr hne)
    · exact fun p hp => (Nat.prime_iff.mp (values_prime s p hp)).squarefree⟩

theorem bits_encode (s : Finset Nat.Primes) (p : Nat.Primes) :
    bits (encode s) p = true ↔ p ∈ s := by
  rw [bit_iff, show (encode s).val.primeFactors = values s from
    Nat.primeFactors_prod (values_prime s)]
  exact ⟨fun h => by
    obtain ⟨q, hq, e⟩ := Finset.mem_image.mp h
    exact (show q = p from Subtype.ext e) ▸ hq,
    fun h => Finset.mem_image.mpr ⟨p,h,rfl⟩⟩

theorem bits_range : range bits = {x : Cube | {p | x p = true}.Finite} := by
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    exact (n.val.primeFactors.finite_toSet.preimage Subtype.val_injective.injOn).subset
      (fun p hp => (bit_iff n p).mp hp)
  · intro h
    change {p | x p = true}.Finite at h
    refine ⟨encode h.toFinset, ?_⟩
    funext p
    apply Bool.eq_iff_iff.mpr
    rw [bits_encode, Set.Finite.mem_toFinset]
    rfl

theorem bits_countable : (range bits).Countable := Set.countable_range bits

/-- Match any target on the entire observed window, including all zero bits. -/
def approximate (x : Cube) (s : Finset Nat.Primes) : Sq :=
  encode (s.filter fun p => x p = true)

theorem matches_window (x : Cube) (s : Finset Nat.Primes) (p : Nat.Primes) (hp : p ∈ s) :
    bits (approximate x s) p = x p := by
  apply Bool.eq_iff_iff.mpr
  simp [approximate, bits_encode, hp]

theorem approximants_tendsto (x : Cube) :
    Tendsto (fun s => bits (approximate x s)) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro p
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({p} : Finset Nat.Primes)] with s hs
  exact (matches_window x s p (hs (Finset.mem_singleton_self p))).symm

theorem squarefree_dense : Dense (range bits) := by
  intro x
  exact mem_closure_of_tendsto (approximants_tendsto x)
    (Eventually.of_forall fun s => mem_range_self (approximate x s))

end FVLT.PrimeBoundary
#print axioms FVLT.PrimeBoundary.bits_injective
#print axioms FVLT.PrimeBoundary.bits_range
#print axioms FVLT.PrimeBoundary.bits_countable
#print axioms FVLT.PrimeBoundary.squarefree_dense
