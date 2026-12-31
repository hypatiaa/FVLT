import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

open Finset
namespace OmegaLocal

def Block (Q x : ℕ) : Prop := ∃ p : ℕ, 1 < p ∧ p*p ∣ Q ∧ p*p ∣ x

def Guard (Q r R : ℕ) : Prop :=
  R ≤ r ∧ ∀ i : ℕ, 0 < i → i ≤ R → Block Q (r-i) ∧ Block Q (r+i)

theorem blocked {Q x : ℕ} (h : Block Q x) (k : ℕ) :
    ¬ Squarefree (x + Q*k) := by
  obtain ⟨p,hp,hQ,hx⟩ := h
  intro hs
  have t := hs p (dvd_add hx (dvd_mul_of_dvd_left hQ k))
  have : p = 1 := Nat.isUnit_iff.mp t
  omega

theorem isolated {Q r R : ℕ} (h : Guard Q r R) (k b : ℕ)
    (hb : Squarefree b) (hl : b ≤ r+Q*k+R) (hr : r+Q*k ≤ b+R) :
    b = r+Q*k := by
  obtain ⟨hR,hs⟩ := h
  rcases lt_trichotomy b (r+Q*k) with hlt|he|hgt
  · have t := blocked (hs (r+Q*k-b) (by omega) (by omega)).1 k
    rw [show r-(r+Q*k-b)+Q*k = b by omega] at t
    contradiction
  · exact he
  · have t := blocked (hs (b-(r+Q*k)) (by omega) (by omega)).2 k
    rw [show r+(b-(r+Q*k))+Q*k = b by omega] at t
    contradiction

def Near (R a b : ℕ) : Prop := a ≠ b ∧ a ≤ b+R ∧ b ≤ a+R

theorem noPartner {Q r R : ℕ} (h : Guard Q r R) (k b : ℕ)
    (hb : Squarefree b) : ¬ Near R (r+Q*k) b := by
  intro t
  exact t.1 (isolated h k b hb t.2.2 t.2.1).symm

theorem residual {Q r R : ℕ} (h : Guard Q r R) (V A P : Finset ℕ)
    (ha : A ⊆ V) (hc : ∀ a ∈ A, ∃ k, a = r+Q*k)
    (hp : ∀ a ∈ P, ∃ b, Squarefree b ∧ Near R a b) :
    A.card ≤ (V \ P).card := by
  apply card_le_card
  intro a hx
  refine mem_sdiff.mpr ⟨ha hx, ?_⟩
  intro hu
  obtain ⟨k,hk⟩ := hc a hx
  obtain ⟨b,hb,ht⟩ := hp a hu
  rw [hk] at ht
  exact noPartner h k b hb ht

theorem cost {Q r R : ℕ} (h : Guard Q r R) (V A P : Finset ℕ)
    (ha : A ⊆ V) (hc : ∀ a ∈ A, ∃ k, a = r+Q*k)
    (hp : ∀ a ∈ P, ∃ b, Squarefree b ∧ Near R a b)
    (n c : ℕ) (hd : n ≤ c*A.card) :
    n^2 ≤ c^2 * (V \ P).card^2 := by
  have t := hd.trans (Nat.mul_le_mul_left c (residual h V A P ha hc hp))
  rw [← mul_pow]
  exact Nat.pow_le_pow_left t 2

theorem inherited (u v w : ℤ) :
    (-u)*(-v)*w = u*v*w := by
  ring

theorem alternating (j : ℕ) (u : ℤ) :
    (-1 : ℤ)^j * u + (-1 : ℤ)^(j+1)*u = 0 := by
  rw [pow_succ]
  ring

def hits (A : Finset ℕ) (mate : ℕ → ℕ) (t : ℕ) :=
  A.filter fun a => a ≤ t ∧ t < mate a

theorem crossing (A : Finset ℕ) (mate : ℕ → ℕ) (R t : ℕ)
    (h : ∀ a ∈ A, mate a ≤ a+R) :
    (hits A mate t).card ≤ R := by
  suffices (hits A mate t).card ≤ (range R).card by simpa using this
  apply card_le_card_of_injOn (fun a => t-a)
  · intro a ha
    have p := mem_filter.mp (show a ∈ hits A mate t from ha)
    have := h a p.1
    apply mem_range.mpr
    change t-a < R
    omega
  · intro a ha b hb e
    have pa := (mem_filter.mp (show a ∈ hits A mate t from ha)).2
    have pb := (mem_filter.mp (show b ∈ hits A mate t from hb)).2
    change t-a = t-b at e
    omega

theorem edge (A : Finset ℕ) (mate : ℕ → ℕ) (R t : ℕ) (s : ℕ → ℤ)
    (h : ∀ a ∈ A, mate a ≤ a+R) (hs : ∀ a, |s a| ≤ 1) :
    |∑ a ∈ hits A mate t, s a| ≤ (R : ℤ) := by
  calc
    _ ≤ ∑ a ∈ hits A mate t, |s a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ hits A mate t, (1 : ℤ) := sum_le_sum fun i _ => hs i
    _ = ((hits A mate t).card : ℤ) := by simp
    _ ≤ _ := by exact_mod_cast crossing A mate R t h

theorem strip (A : Finset ℕ) (mate : ℕ → ℕ) (R t u : ℕ) (s : ℕ → ℤ)
    (h : ∀ a ∈ A, mate a ≤ a+R) (hs : ∀ a, |s a| ≤ 1) :
    |(∑ a ∈ hits A mate u, s a) - (∑ a ∈ hits A mate t, s a)| ≤ 2*(R : ℤ) := by
  have ht := abs_le.mp (edge A mate R t s h hs)
  have hu := abs_le.mp (edge A mate R u s h hs)
  rw [abs_le]
  omega

theorem rows (A B : Finset ℕ) (mate : ℕ → ℕ) (R : ℕ)
    (l u : ℕ → ℕ) (s : ℕ → ℕ → ℤ)
    (h : ∀ a ∈ A, mate a ≤ a+R) (hs : ∀ b a, |s b a| ≤ 1) :
    |∑ b ∈ B, ((∑ a ∈ hits A mate (u b), s b a) -
      (∑ a ∈ hits A mate (l b), s b a))| ≤ 2*(R : ℤ)*B.card := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have t := sum_le_sum (s := B) fun b _ => strip A mate R (l b) (u b) (s b) h (hs b)
  simpa [mul_comm] using t

theorem transfer (W U M L R v u : ℤ) (hw : W-U = M+L)
    (hm : |M| ≤ 2*R*v) (hl : |L| ≤ 2*R*u) :
    |W-U| ≤ 2*R*(v+u) := by
  rw [hw, mul_add]
  exact (abs_add_le M L).trans (add_le_add hm hl)

end OmegaLocal
#print axioms OmegaLocal.blocked
#print axioms OmegaLocal.isolated
#print axioms OmegaLocal.noPartner
#print axioms OmegaLocal.residual
#print axioms OmegaLocal.cost
#print axioms OmegaLocal.inherited
#print axioms OmegaLocal.alternating
#print axioms OmegaLocal.crossing
#print axioms OmegaLocal.edge
#print axioms OmegaLocal.strip
#print axioms OmegaLocal.rows
#print axioms OmegaLocal.transfer
