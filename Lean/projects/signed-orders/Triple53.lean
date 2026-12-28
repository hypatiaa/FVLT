import D52Combined
open Finset CommonFibre50 WheelRefine51 D52Combined
namespace Triple53

def core (W n : ℕ) := n / n.gcd W

/-- Allow even more than prime-semiprime edges: arbitrary deletion of
all endpoints with at most two distinct primes. All other removals
must have some distinct endpoint with the same core. -/
def Covered (X W : ℕ) (left : Finset ℕ) : Prop :=
  ∀ n ∈ band X, n ∉ left → n.primeFactors.card ≤ 2 ∨
    ∃ b ∈ band X, b ≠ n ∧ core W b = core W n

theorem locked {X W n : ℕ} {left : Finset ℕ} (hc : Covered X W left)
    (hb : n ∈ band X) (hw : n.Coprime W) (h3 : 2 < n.primeFactors.card) :
    n ∈ left := by
  by_contra h
  rcases hc n hb h with h2|⟨b,hb',hne,he⟩
  · omega
  obtain ⟨hi,hs,h6⟩ := mem_filter.mp hb
  obtain ⟨lo,up⟩ := mem_Ioc.mp hi
  have ht : n ∈ roughCores X W := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,up⟩,hs,h6.mul_right hw⟩,lo⟩
  have hbm : b ∈ fibreW X W n := mem_filter.mpr ⟨hb',by
    unfold core at he
    simpa [hw.gcd_eq_one] using he⟩
  rw [roughCore_fibre_eq_singleton ht] at hbm
  exact hne (mem_singleton.mp hbm)

theorem triple {X W p q r : ℕ} {left : Finset ℕ} (hc : Covered X W left)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p < q) (qr : q < r) (hw : (p*q*r).Coprime (6*W))
    (hband : X / 2 < p*q*r ∧ p*q*r ≤ X) : p*q*r ∈ left := by
  have h1 := (Nat.coprime_primes hp hq).mpr pq.ne
  have h2 := (Nat.coprime_primes hp hr).mpr (pq.trans qr).ne
  have h3 := (Nat.coprime_primes hq hr).mpr qr.ne
  have hs := (Nat.squarefree_mul (h2.mul_left h3)).mpr
    ⟨(Nat.squarefree_mul h1).mpr ⟨hp.squarefree,hq.squarefree⟩,hr.squarefree⟩
  apply locked hc (mem_filter.mpr ⟨mem_Ioc.mpr hband,hs,
    hw.coprime_dvd_right (dvd_mul_right 6 W)⟩) (hw.coprime_dvd_right (dvd_mul_left W 6))
  rw [Nat.primeFactors_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
    Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hp.primeFactors,hq.primeFactors,hr.primeFactors]
  simp [pq.ne, qr.ne, (pq.trans qr).ne]
#print axioms triple
end Triple53
