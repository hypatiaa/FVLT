import FVLTAtomLatticeV1

/-! Kernel I.6: total prime multiplicity, distinguished from weighted spatial
height. Positivity hypotheses protect the finite positive-atom reading. -/
namespace FVLT.OmegaV1
open DivisorAtlasV1

def omega (n : ℕ) : ℕ := n.factorization.sum (fun _ e => e)

@[simp] theorem omega_one : omega 1 = 0 := by simp [omega]

theorem omega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    omega (a*b) = omega a + omega b := by
  unfold omega
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index (by intros; rfl) (by intros; rfl)

theorem omega_prime {p : ℕ} (hp : p.Prime) : omega p = 1 := by
  simp [omega, hp.factorization]

theorem omega_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : omega (p^k) = k := by
  simp [omega, hp.factorization_pow]

theorem omega_le_of_dvd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ∣ b) :
    omega a ≤ omega b := by
  obtain ⟨k,hk⟩ := h
  have hk0 : k ≠ 0 := by intro hz; simp [hz] at hk; exact hb hk
  rw [hk,omega_mul ha hk0]
  omega

theorem omega_pos {n : ℕ} (hn : n ≠ 0) (h1 : n ≠ 1) : 0 < omega n := by
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd h1
  have h := omega_le_of_dvd hp.ne_zero hn hpn
  rw [omega_prime hp] at h
  exact h

theorem omega_eq_zero_iff {n : ℕ} (hn : n ≠ 0) : omega n = 0 ↔ n=1 := by
  constructor
  · intro h
    by_contra h1
    have hp := omega_pos hn h1
    omega
  · rintro rfl
    exact omega_one

theorem omega_strict_of_dvd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ∣ b) (hne : a ≠ b) : omega a < omega b := by
  obtain ⟨k,hk⟩ := hab
  have hk0 : k ≠ 0 := by intro hz; simp [hz] at hk; exact hb hk
  have hk1 : k ≠ 1 := by intro h; apply hne; simpa [h] using hk.symm
  have hp := omega_pos hk0 hk1
  rw [hk,omega_mul ha hk0]
  omega

def rank {N : ℕ} (d : Divisor N) : ℕ := omega d.val

theorem rank_strictMono {N : ℕ} (hN : N ≠ 0) : StrictMono (rank (N:=N)) := by
  intro d e h
  apply omega_strict_of_dvd (divisor_ne_zero hN d) (divisor_ne_zero hN e)
    (show d.val ∣ e.val from le_of_lt h)
  intro hv
  exact (ne_of_lt h) (Divisor.ext hv)

theorem rank_le_atom {N : ℕ} (hN : N ≠ 0) (d : Divisor N) : rank d ≤ omega N :=
  omega_le_of_dvd (divisor_ne_zero hN d) hN d.dvd_atom

@[simp] theorem rank_bottom (N : ℕ) : rank (⊥ : Divisor N) = 0 := omega_one
@[simp] theorem rank_top (N : ℕ) : rank (⊤ : Divisor N) = omega N := rfl

theorem omega_gcd_add_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    omega (Nat.gcd a b) + omega (Nat.lcm a b) = omega a + omega b := by
  have hg : Nat.gcd a b ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha))
  have hl := Nat.lcm_ne_zero ha hb
  rw [← omega_mul hg hl,Nat.gcd_mul_lcm,omega_mul ha hb]

def PrimeMove {N : ℕ} (d e : Divisor N) : Prop :=
  ∃ p : ℕ, p.Prime ∧ e.val=d.val*p

theorem primeMove_rank_succ {N : ℕ} (hN : N ≠ 0) (d e : Divisor N)
    (h : PrimeMove d e) : rank e = rank d + 1 := by
  obtain ⟨p,hp,he⟩ := h
  unfold rank
  rw [he,omega_mul (divisor_ne_zero hN d) hp.ne_zero,omega_prime hp]

theorem primeMove_le {N : ℕ} (d e : Divisor N) (h : PrimeMove d e) : d ≤ e := by
  obtain ⟨p,_,he⟩ := h
  exact ⟨p,he⟩

theorem primeMove_lt {N : ℕ} (hN : N ≠ 0) (d e : Divisor N)
    (h : PrimeMove d e) : d < e := by
  apply lt_of_le_of_ne (primeMove_le d e h)
  intro he
  have hr := primeMove_rank_succ hN d e h
  rw [he] at hr
  omega

/-- A single-prime multiplication has no intermediate divisor: the cover property. -/
theorem primeMove_no_intermediate {N : ℕ} (hN : N ≠ 0) (d e : Divisor N)
    (h : PrimeMove d e) : ¬ ∃ x : Divisor N, d < x ∧ x < e := by
  rintro ⟨x,hdx,hxe⟩
  have h1 := rank_strictMono hN hdx
  have h2 := rank_strictMono hN hxe
  have h3 := primeMove_rank_succ hN d e h
  omega

end FVLT.OmegaV1
