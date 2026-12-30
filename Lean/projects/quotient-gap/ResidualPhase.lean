import Mathlib

namespace ResidualPhase
open Finset ArithmeticFunction

theorem decomposition {d e s u : ℕ} (hd : Squarefree d) (he : Squarefree e)
    (fac : d*e = s*u) : moebius d * moebius e = liouville s * liouville u := by
  have h {a : ℕ} (ha : Squarefree a) : moebius a = liouville a := by
    rw [moebius_apply_of_squarefree ha, liouville_apply ha.ne_zero]
  rw [h hd,h he,← liouville_apply_mul,← liouville_apply_mul,fac]

theorem retained {a b r t s h u : ℕ} (sa : 0 < s) (shell : a*b = s*h)
    (prodEq : (a*r)*(b*t) = s*u) : u = h*r*t := by
  apply Nat.eq_of_mul_eq_mul_left sa
  calc
    s*u = (a*r)*(b*t) := prodEq.symm
    _ = (a*b)*(r*t) := by ring
    _ = s*(h*r*t) := by rw [shell]; ring

theorem correction {h r t u : ℕ} (fac : u = h*r*t) :
    liouville u = liouville h * (liouville r * liouville t) := by
  rw [fac,liouville_apply_mul,liouville_apply_mul,mul_assoc]

theorem flipPrime {p s u : ℕ} (hp : Nat.Prime p) :
    liouville (p*s)*liouville u = -(liouville s*liouville u) := by
  have h : liouville p = -1 := by
    rw [liouville_apply hp.ne_zero,cardFactors_apply_prime hp,pow_one]
  rw [liouville_apply_mul,h]; ring

theorem flipResidual (s : ℕ) (z : ℤ) :
    liouville s * z + liouville s * (-z) = 0 := by ring

-- All copies in a class have the same available set of individual partners.
theorem classHall {ι κ α : Type} [Fintype ι] [DecidableEq κ] [DecidableEq α]
    (bin : ι → κ) (targets : κ → Finset α) :
    (∀ B : Finset κ, (univ.filter fun i => bin i ∈ B).card ≤ (B.biUnion targets).card) ↔
      ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ targets (bin i) := by
  rw [← Finset.all_card_le_biUnion_card_iff_existsInjective' (fun i => targets (bin i))]
  constructor
  · intro h S
    have p : S ⊆ univ.filter (fun i => bin i ∈ S.image bin) := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,mem_image_of_mem bin hi⟩
    refine (card_le_card p).trans ((h _).trans (card_le_card ?_))
    intro a ha
    obtain ⟨c,hc,ht⟩ := mem_biUnion.mp ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    exact mem_biUnion.mpr ⟨i,hi,ht⟩
  · intro h B
    refine (h _).trans (card_le_card ?_)
    intro a ha
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨bin i,(mem_filter.mp hi).2,ht⟩

theorem deficit {ι κ α : Type} [Fintype ι] [DecidableEq κ] [DecidableEq α]
    (bin : ι → κ) (targets : κ → Finset α) (k : ℕ) :
    (∀ B : Finset κ, (univ.filter fun i => bin i ∈ B).card ≤ (B.biUnion targets).card + k) ↔
      ∃ f : ι → α ⊕ Fin k, Function.Injective f ∧ ∀ i,
        f i ∈ (targets (bin i)).disjSum (univ : Finset (Fin k)) := by
  rw [← classHall bin (fun c => (targets c).disjSum (univ : Finset (Fin k)))]
  apply forall_congr'
  intro B
  by_cases hb : B.Nonempty
  · have eq : B.biUnion (fun c => (targets c).disjSum (univ : Finset (Fin k))) =
        (B.biUnion targets).disjSum (univ : Finset (Fin k)) := by
      ext a
      cases a with
      | inl a => simp
      | inr a => simp; exact hb
    rw [eq,card_disjSum,card_univ,Fintype.card_fin]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hb]

theorem residualCount (small large missed : ℕ) (le : small ≤ large) (h : missed ≤ small) :
    (small - (small-missed)) + (large - (small-missed)) = large-small+2*missed := by omega

#print axioms decomposition
#print axioms retained
#print axioms correction
#print axioms flipPrime
#print axioms flipResidual
#print axioms classHall
#print axioms deficit
#print axioms residualCount
end ResidualPhase
