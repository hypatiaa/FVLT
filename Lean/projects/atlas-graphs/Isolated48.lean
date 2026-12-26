import Rewire48
open PrimePairSwap Boundary45 Dilation46 Rewire48
namespace Isolated48
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
def base : List ℕ := [17,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151]
def X : ℕ := 69489593039138203588312936371151999812428408730062192953
def u := 173 * base.prod

def cert : List ℕ → Bool
  | [] => true
  | p::l => decide (Nat.Prime p ∧ Nat.Coprime p l.prod) && cert l

theorem sound (l : List ℕ) (h : cert l = true) : Squarefree l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [cert, Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.prod_cons]
    exact (Nat.squarefree_mul h.1.2).mpr ⟨h.1.1.squarefree,ih h.2⟩

theorem eligible : ok u ∧ u ≤ X := by
  exact ⟨⟨sound (173::base) (by decide +kernel),by decide +kernel⟩,by decide +kernel⟩

theorem bounded {p : ℕ} (hp : Nat.Prime p) (l : List ℕ)
    (small : ∀ t ∈ l, 0 < t ∧ t ≤ 151) (hd : p ∣ l.prod) : p ≤ 151 := by
  induction l with
  | nil => exact False.elim (hp.not_dvd_one hd)
  | cons x xs ih =>
    rw [List.prod_cons] at hd
    have hx := small x (by simp)
    rcases hp.dvd_mul.mp hd with h|h
    · exact (Nat.le_of_dvd hx.1 h).trans hx.2
    · exact ih (fun t ht => small t (by simp [ht])) h

theorem isolated (a p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hu : u = a*p) (hv : ok (a*q)) (lim : a*q ≤ X) :
    weight (a*q) = weight u := by
  by_cases he : p=q
  · rw [← he,← hu]
  have hnd : ¬q ∣ u := by
    rw [hu]
    intro h
    rcases hq.dvd_mul.mp h with h|h
    · exact hq.not_isUnit (hv.1 q (Nat.mul_dvd_mul h (dvd_refl q)))
    · exact he ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  have hc : Nat.Coprime q (30*91*209) := hv.2.coprime_dvd_left (dvd_mul_left q a)
  have lo : 157 ≤ q := by
    by_contra! h
    have t : ∀ i : Fin 157, Nat.Prime i.val → Nat.Coprime i.val (30*91*209) → i.val ∣ u := by decide +kernel
    exact hnd (t ⟨q,h⟩ hq hc)
  have bound : u*q ≤ X*p := by
    rw [hu,mul_right_comm]
    exact Nat.mul_le_mul_right _ lim
  have hd : p ∣ u := hu.symm ▸ dvd_mul_left p a
  have h173 : p=173 := by
    rcases (hp.dvd_mul (m := 173) (n := base.prod)).mp hd with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 173)).mp h
    · have le := bounded hp base (by decide +kernel) h
      exact False.elim ((by decide +kernel : X*151 < u*157).not_ge
        ((Nat.mul_le_mul_left u lo).trans (bound.trans (Nat.mul_le_mul_left X le))))
  have hi : q < 177 := by
    by_contra! hn
    rw [h173] at bound
    exact (by decide +kernel : X*173 < u*177).not_ge ((Nat.mul_le_mul_left u hn).trans bound)
  have heq : chi.val q = chi.val p := by
    rw [h173]
    exact (show ∀ i : Fin 177, 157 ≤ i.val → Nat.Prime i.val → chi.val i.val = chi.val 173 by decide +kernel) ⟨q,hi⟩ lo hq
  have hm := prime_swap_moebius hp hq eligible.1.1 hd hnd
  have div : u / p = a := by rw [hu,Nat.mul_div_cancel _ hp.pos]
  rw [div] at hm
  unfold weight
  rw [hm,chi.map_mul,heq,show chi.val u = chi.val a * chi.val p by rw [hu,chi.map_mul]]
theorem forced (P : Packing X) : u ∈ P.rest := by
  have wu : weight u ≠ 0 := by
    unfold weight
    rw [ArithmeticFunction.moebius_apply_of_squarefree eligible.1.1]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) (by decide +kernel)
  have mem : u ∈ FilteredPrefixInvolution.okSet X :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide +kernel,eligible.2⟩,eligible.1⟩
  have edge (x : ℕ) (hx : x ∈ P.left) : x ≠ u ∧ P.mate x ≠ u := by
    have hm : P.mate x ∈ FilteredPrefixInvolution.okSet X := by
      rw [← P.partition]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem P.mate hx))
    have hl : x ∈ FilteredPrefixInvolution.okSet X := by
      rw [← P.partition]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    obtain ⟨a,p,q,hp,hq,ha,hb⟩ := P.swap x hx
    have opp := P.opposite x hx
    constructor
    · intro he
      have r := isolated a p q hp hq (he.symm.trans ha)
        (Finset.mem_filter.mp (hb ▸ hm : a*q ∈ FilteredPrefixInvolution.okSet X)).2
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (hb ▸ hm : a*q ∈ FilteredPrefixInvolution.okSet X)).1).2
      rw [← hb] at r
      rw [r,he] at opp
      exact wu (by omega)
    · intro he
      have r := isolated a q p hq hp (he.symm.trans hb)
        (Finset.mem_filter.mp (ha ▸ hl : a*p ∈ FilteredPrefixInvolution.okSet X)).2
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (ha ▸ hl : a*p ∈ FilteredPrefixInvolution.okSet X)).1).2
      rw [← ha] at r
      rw [he,r] at opp
      exact wu (by omega)
  rw [← P.partition] at mem
  rcases Finset.mem_union.mp mem with h|h
  · rcases Finset.mem_union.mp h with l|r
    · exact False.elim ((edge u l).1 rfl)
    · obtain ⟨x,hx,e⟩ := Finset.mem_image.mp r
      exact False.elim ((edge x hx).2 e)
  · exact h
#print axioms forced
#print axioms eligible
#print axioms isolated
end Isolated48
