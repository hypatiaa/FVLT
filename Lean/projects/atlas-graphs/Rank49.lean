import MicaPacking48
open Finset MicaPacking48 Boundary45 PrimePairSwap
namespace Rank49
noncomputable section
open scoped Classical

def good (p : ℕ) := Nat.Prime p ∧ Nat.Coprime p (30*91*209)
def ps (x : ℕ) := (Icc 1 x).filter good
def iso (X : ℕ) := (okSet X).filter fun n => ¬ ∃ y, legalEdge X n y
def RankAt (p : ℕ) : Prop := (ps p).card ≤ 2 ∨
    ∃ q ∈ ps p, chi.val p = -chi.val q ∧ (ps p).card ≤ 2*((ps q).card+1)

lemma sign {p : ℕ} (h : good p) : chi.val p = 1 ∨ chi.val p = -1 := by
  rcases chi.val_cases p with z|e|e
  · exact False.elim (chi_ne_zero_of_cop5 (h.2.coprime_dvd_right (by decide)) z)
  · exact Or.inl e
  · exact Or.inr e

lemma goodFactor {X n p : ℕ} (h : n ∈ iso X) (hp : p ∈ n.primeFactors) : good p :=
  ⟨(Nat.mem_primeFactors.mp hp).1, (mem_filter.mp (mem_filter.mp h).1).2.2.coprime_dvd_left
    (Nat.mem_primeFactors.mp hp).2.1⟩

theorem downward {X n p q : ℕ} (h : n ∈ iso X) (hp : p ∈ n.primeFactors)
    (hq : q ∈ ps p) (opp : chi.val p = -chi.val q) : q ∈ n.primeFactors := by
  have H := (mem_filter.mp (mem_filter.mp h).1)
  have hn := mem_Icc.mp H.1
  have hd := (Nat.mem_primeFactors.mp hp).2.1
  have hg := (mem_filter.mp hq).2
  rw [Nat.mem_primeFactors]
  refine ⟨hg.1, ?_, by omega⟩
  by_contra no
  apply (mem_filter.mp h).2
  have eq := Nat.div_mul_cancel hd
  have le := Nat.mul_le_mul_left (n/p) (mem_Icc.mp (mem_filter.mp hq).1).2
  have nz := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hn.1 hd) (goodFactor h hp).1.pos) hg.1.pos
  refine ⟨n/p*q, (mem_filter.mp h).1, ?_, n/p,p,q,(goodFactor h hp).1,hg.1,eq.symm,rfl,opp⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨nz,by omega⟩,prime_swap_squarefree hg.1 H.2.1 hd no,
    (H.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hd)).mul_left hg.2⟩

theorem rankLimit {X n p : ℕ} (h : n ∈ iso X) (hp : p ∈ n.primeFactors)
    (rank : RankAt p) : (ps p).card ≤ 2*n.primeFactors.card := by
  rcases rank with small|⟨q,hq,opp,le⟩
  · have := card_pos.mpr (show n.primeFactors.Nonempty from ⟨p,hp⟩)
    omega
  have hqp := (mem_Icc.mp (mem_filter.mp hq).1).2
  have hlt : q < p := by
    rcases sign (goodFactor h hp) with e|e <;> by_contra! he <;>
      have same : p=q := by omega
    all_goals rw [same] at opp e; omega
  have allp : ps q ⊆ n.primeFactors := by
    intro r hr
    have a := sign (mem_filter.mp hr).2
    have b := sign (goodFactor h hp)
    by_cases o : chi.val p = -chi.val r
    · apply downward h hp _ o
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_filter.mp hr).2.1.pos,
        (mem_Icc.mp (mem_filter.mp hr).1).2.trans hqp⟩,(mem_filter.mp hr).2⟩
    exact downward h (downward h hp hq opp) hr (by omega)
  have miss : p ∉ ps q := fun e => hlt.not_ge (mem_Icc.mp (mem_filter.mp e).1).2
  have ct := card_le_card (insert_subset hp allp)
  rw [card_insert_of_notMem miss] at ct
  omega

theorem countStrict (X : ℕ) (hx : 1 < X) (hr : ∀ p, good p → RankAt p) :
    (iso X).card ^ 2 < X := by
  let U := (iso X).biUnion fun n => n.primeFactors
  have cap : (iso X).card ≤ 2^U.card := by
    rw [← card_powerset]
    apply card_le_card_of_injOn Nat.primeFactors
    · intro n hn
      exact mem_powerset.mpr (fun _ e => mem_biUnion.mpr ⟨n,hn,e⟩)
    · intro a ha b hb eq
      have ea := Nat.prod_primeFactors_of_squarefree (mem_filter.mp (mem_filter.mp ha).1).2.1
      have eb := Nat.prod_primeFactors_of_squarefree (mem_filter.mp (mem_filter.mp hb).1).2.1
      rw [eq] at ea
      exact ea.symm.trans eb
  by_cases hu : U.Nonempty
  · let p := U.max' hu
    obtain ⟨n,hn,hp⟩ := mem_biUnion.mp (U.max'_mem hu)
    have sub : U ⊆ ps p := by
      intro r e
      obtain ⟨m,hm,he⟩ := mem_biUnion.mp e
      have hg := goodFactor hm he
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hg.1.pos, le_max' U r e⟩, hg⟩
    have lim := (card_le_card sub).trans (rankLimit hn hp (hr p (goodFactor hn hp)))
    have H := mem_filter.mp (mem_filter.mp hn).1
    calc
      _ ≤ (2^(2*n.primeFactors.card))^2 := Nat.pow_le_pow_left (cap.trans (Nat.pow_le_pow_right (by decide) lim)) _
      _ = 16 ^ n.primeFactors.card := by rw [← pow_mul, mul_right_comm, pow_mul]; norm_num
      _ < 17 ^ n.primeFactors.card := by
        apply Nat.pow_lt_pow_left (by decide)
        exact ne_of_gt (card_pos.mpr ⟨p,hp⟩)
      _ = ∏ _r ∈ n.primeFactors, (17 : ℕ) := by simp
      _ ≤ ∏ r ∈ n.primeFactors, r := by
        apply prod_le_prod
        intro r er
        have g := goodFactor hn er
        by_contra! small
        exact (show ∀ i : Fin 17, ¬(Nat.Prime i.val ∧ Nat.Coprime i.val (30*91*209)) by decide +kernel) ⟨r,small⟩ g
      _ = n := Nat.prod_primeFactors_of_squarefree H.2.1
      _ ≤ X := (mem_Icc.mp H.1).2
  · rw [not_nonempty_iff_eq_empty.mp hu] at cap
    simp at cap
    exact lt_of_le_of_lt (Nat.pow_le_pow_left cap 2) (by simpa using hx)

theorem count (X : ℕ) (hx : 1 ≤ X) (hr : ∀ p, good p → RankAt p) :
    (iso X).card ^ 2 ≤ X := by
  rcases hx.eq_or_lt with rfl|gt
  · have sub : iso 1 ⊆ Icc 1 1 := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
    have le := card_le_card sub
    simp at le
    exact Nat.pow_le_pow_left le 2
  exact (countStrict X gt hr).le
#print axioms countStrict

#print axioms downward
#print axioms rankLimit
#print axioms count
end
end Rank49
