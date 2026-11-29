import FVLTCoordinateDistanceV1

/-! Actual Hasse graph distance equals prime-coordinate Manhattan distance. -/
namespace FVLT.PairwiseHasseDistanceV1
open DivisorAtlasV1 FinitePrimeProductV1 ArithmeticMovesV1 HasseGraphV1 HasseDistanceV1
noncomputable section

def values {N : ℕ} (d : Divisor N) : PrimeIndex N → ℕ := fun p => d.val.factorization p.val
def separation {N : ℕ} (d e : Divisor N) : ℕ := CoordinateDistanceV1.distance (values d) (values e)

theorem values_injective {N : ℕ} [NeZero N] : Function.Injective (@values N) := by
  intro d e h
  apply (divisorBoxIso (NeZero.ne N)).injective
  funext p
  apply Fin.ext
  exact congrFun h p

theorem values_prime_step {N : ℕ} [NeZero N] (p : PrimeIndex N)
    (d e : Divisor N) (he : e.val=d.val*p.val) :
    values e = ColoredMovesV1.rawRaise (values d) p := by
  funext r
  have hr := congrFun (factorization_prime_step (NeZero.ne N) (index_prime p) d e he) r.val
  simpa only [values,coordinates,ColoredMovesV1.rawRaise,Subtype.ext_iff] using hr

theorem values_lower {N : ℕ} [NeZero N] (p : PrimeIndex N)
    (d : Divisor N) (h : p.val ∣ d.val) :
    values (ArithmeticMovesV1.lower d h) = ColoredMovesV1.rawLower (values d) p := by
  funext r
  have hr := congrFun (coordinates_lower (NeZero.ne N) (index_prime p) d h) r.val
  simpa only [values,coordinates,ColoredMovesV1.rawLower,Subtype.ext_iff] using hr

theorem primeMove_separation {N : ℕ} [NeZero N] (d e : Divisor N)
    (h : OmegaV1.PrimeMove d e) : separation d e = 1 := by
  obtain ⟨p,hp,he⟩ := h
  have ha := (canRaise_iff_mul_dvd (NeZero.ne N) hp d).mpr (by rw [← he]; exact e.dvd_atom)
  have hs : p ∈ N.factorization.support := by
    apply Finsupp.mem_support_iff.mpr
    change d.val.factorization p < N.factorization p at ha
    omega
  let i : PrimeIndex N := ⟨p,hs⟩
  unfold separation
  rw [values_prime_step i d e he]
  exact CoordinateDistanceV1.distance_raise _ _

theorem adjacent_separation {N : ℕ} [NeZero N] {d e : Divisor N}
    (h : (graph N).Adj d e) : separation d e = 1 := by
  rcases h with h | h
  · exact primeMove_separation d e h
  · unfold separation
    rw [CoordinateDistanceV1.distance_comm]
    exact primeMove_separation e d h

theorem walk_lower_bound {N : ℕ} [NeZero N] {d e : Divisor N}
    (w : (graph N).Walk d e) : separation d e ≤ w.length := by
  induction w with
  | nil => simp [separation]
  | @cons a b c h w ih =>
    have ht := CoordinateDistanceV1.distance_triangle (values a) (values b) (values c)
    have he := adjacent_separation h
    change separation a c ≤ separation a b + separation b c at ht
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem exists_short_walk {N : ℕ} [NeZero N] (d e : Divisor N) :
    ∃ w : (graph N).Walk d e, w.length=separation d e := by
  classical
  have aux : ∀ k, ∀ d e : Divisor N, separation d e=k →
      ∃ w : (graph N).Walk d e, w.length=k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro d e hk
      by_cases hd : d=e
      · subst e
        have hz : k=0 := by simpa [separation] using hk.symm
        exact ⟨.nil,hz.symm⟩
      · have hx : values d ≠ values e := fun h => hd (values_injective h)
        have hex : ∃ p, values d p≠values e p := by
          by_contra hn
          push Not at hn
          exact hx (funext hn)
        obtain ⟨p,hp⟩ := hex
        by_cases hl : values d p < values e p
        · have hr : ColoredMovesV1.CanRaise (coordinates (NeZero.ne N) d) p.val := by
            change values d p < N.factorization p.val
            exact lt_of_lt_of_le hl ((encode (NeZero.ne N) e).property p.val)
          let a := ArithmeticMovesV1.raise (NeZero.ne N) (index_prime p) d hr
          have ha : values a = ColoredMovesV1.rawRaise (values d) p := values_prime_step p d a rfl
          have hs : separation a e+1=separation d e := by
            unfold separation
            rw [ha]
            exact CoordinateDistanceV1.raise_toward _ _ _ hl
          obtain ⟨w,hw⟩ := ih (separation a e) (by omega) a e rfl
          have hadj : (graph N).Adj d a := Or.inl (raise_is_primeMove (NeZero.ne N) (index_prime p) d hr)
          refine ⟨.cons hadj w,?_⟩
          change w.length+1=k
          omega
        · have hg : values e p < values d p := by omega
          have hpd : p.val ∣ d.val := Nat.dvd_of_factorization_pos (by change values d p≠0; omega)
          let a := ArithmeticMovesV1.lower d hpd
          have hs : separation a e+1=separation d e := by
            unfold separation
            rw [values_lower p d hpd]
            exact CoordinateDistanceV1.lower_toward _ _ _ hg
          obtain ⟨w,hw⟩ := ih (separation a e) (by omega) a e rfl
          have hadj : (graph N).Adj d a := Or.inr (lower_is_primeMove (index_prime p) d hpd)
          refine ⟨.cons hadj w,?_⟩
          change w.length+1=k
          omega
  exact aux (separation d e) d e rfl

theorem distance_eq_separation {N : ℕ} [NeZero N] (d e : Divisor N) :
    (graph N).dist d e = separation d e := by
  apply le_antisymm
  · obtain ⟨w,hw⟩ := exists_short_walk d e
    simpa only [hw] using (graph N).dist_le w
  · obtain ⟨w,hw⟩ := (all_reachable d e).exists_walk_length_eq_dist
    simpa only [hw] using walk_lower_bound w

theorem exists_pair_geodesic {N : ℕ} [NeZero N] (d e : Divisor N) :
    ∃ w : (graph N).Walk d e, w.IsPath ∧ w.length=separation d e := by
  obtain ⟨w,hw⟩ := exists_short_walk d e
  refine ⟨w,?_,hw⟩
  apply w.isPath_of_length_eq_dist
  rw [distance_eq_separation]
  exact hw

theorem sum_values_eq_omega {N : ℕ} [NeZero N] (d : Divisor N) :
    (∑ p : PrimeIndex N, values d p) = OmegaV1.omega d.val := by
  change (∑ p : PrimeIndex N, d.val.factorization p.val) = d.val.factorization.sum (fun _ e => e)
  rw [Finset.sum_coe_sort]
  symm
  exact Finsupp.sum_of_support_subset _ (Finsupp.support_mono (encode (NeZero.ne N) d).property) _ (by intros; rfl)

theorem separation_add_twice_gcd {N : ℕ} [NeZero N] (d e : Divisor N) :
    separation d e + 2*OmegaV1.omega (Nat.gcd d.val e.val) =
      OmegaV1.omega d.val + OmegaV1.omega e.val := by
  let g := gcdDivisor d e
  have he : ∀ p : PrimeIndex N,
      CoordinateDistanceV1.gap (values d p) (values e p) + 2*values g p = values d p+values e p := by
    intro p
    have hg : values g p = min (values d p) (values e p) := by
      exact coordinate_gcd (NeZero.ne N) d e p.val
    rw [hg]
    unfold CoordinateDistanceV1.gap
    omega
  have hs := congrArg (fun f : PrimeIndex N → ℕ => ∑ p, f p) (funext he)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_values_eq_omega] at hs
  exact hs

theorem distance_eq_omega_gcd {N : ℕ} [NeZero N] (d e : Divisor N) :
    (graph N).dist d e = OmegaV1.omega d.val + OmegaV1.omega e.val -
      2*OmegaV1.omega (Nat.gcd d.val e.val) := by
  rw [distance_eq_separation]
  have h := separation_add_twice_gcd d e
  omega

end
end FVLT.PairwiseHasseDistanceV1
