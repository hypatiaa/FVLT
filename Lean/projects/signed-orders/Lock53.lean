import Count53
open Finset CommonFibre50 ArithmeticFunction Count53
open SurvivorBridge
namespace Lock53
set_option maxHeartbeats 1200000

def large (X p : ℕ) : Prop :=
  p.Prime ∧ 2654 < p ∧ 2654*p ≤ X ∧ X < 2655*p

def core (W n : ℕ) := n / n.gcd W

/-- Relaxed matching. Only negative composites have constraints.
The prime-semiprime rule cannot remove a negative composite. -/
structure Schedule (X y : ℕ) (left : Finset ℕ) (f : ℕ → ℕ) : Prop where
  inj : Set.InjOn f {n | n ∈ band X ∧ n ∉ left ∧ moebius n = -1 ∧ ¬ n.Prime}
  edge : ∀ n ∈ band X, n ∉ left → moebius n = -1 → ¬ n.Prime →
    f n ∈ band X ∧ moebius (f n) = 1 ∧ ∃ z ≤ y, core (wheel z) n = core (wheel z) (f n)

theorem inside {X p a : ℕ} (hp : large X p) :
    (X/2 < p*a ∧ p*a ≤ X) ↔ 1327 < a ∧ a ≤ 2654 := by
  obtain ⟨h,_,hl,hu⟩ := hp
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · by_contra! hh
      have := Nat.mul_le_mul_left p hh
      omega
    · by_contra! hh
      have := Nat.mul_le_mul_left p (show 2655 ≤ a by omega)
      omega
  · rintro ⟨h1,h2⟩
    have := Nat.mul_le_mul_left p (show 1328 ≤ a by omega)
    have ht := Nat.mul_le_mul_left p h2
    omega

theorem lift_sign {X p a : ℕ} (hp : large X p) (ha : 1327 < a ∧ a ≤ 2654) :
    moebius (p*a) = -moebius a := by
  have cp : p.Coprime a := hp.1.coprime_iff_not_dvd.mpr (fun hd =>
    (not_le_of_gt (ha.2.trans_lt hp.2.1)) (Nat.le_of_dvd (by omega) hd))
  rw [isMultiplicative_moebius.map_mul_of_coprime cp,moebius_apply_prime hp.1,neg_one_mul]

theorem preserves {W p n : ℕ} (hp : p.Prime) (hw : ¬p ∣ W) :
    p ∣ core W n ↔ p ∣ n := by
  have he := Nat.div_mul_cancel (Nat.gcd_dvd_left n W)
  change p ∣ n / n.gcd W ↔ _
  constructor
  · intro hd
    exact he ▸ dvd_mul_of_dvd_left hd (n.gcd W)
  · intro hd
    have hd' : p ∣ n / n.gcd W * n.gcd W := by rw [he]; exact hd
    exact (hp.dvd_mul.mp hd').resolve_right (fun hh => hw (dvd_trans hh (Nat.gcd_dvd_right n W)))

theorem survivor {X W p : ℕ} {left : Finset ℕ} {f : ℕ → ℕ}
    (sched : Schedule X W left f) (hp : large X p) (hw : W < p) :
    ∃ a ∈ pool 1, p*a ∈ left := by
  by_contra! h
  have aux (a : ℕ) (ha : a ∈ pool 1) :
      p*a ∈ band X ∧ p*a ∉ left ∧ moebius (p*a) = -1 ∧ ¬ (p*a).Prime := by
    obtain ⟨hi,hc,hm⟩ := mem_filter.mp ha
    have hab := mem_Ioc.mp hi
    have hs := lift_sign hp hab
    rw [hm] at hs
    have cp : p.Coprime 6 := hp.1.coprime_iff_not_dvd.mpr (fun hd =>
      (not_le_of_gt (show 6 < p from lt_trans (by decide) hp.2.1)) (Nat.le_of_dvd (by decide) hd))
    have sq := moebius_ne_zero_iff_squarefree.mp (show moebius (p*a) ≠ 0 by omega)
    refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ((inside hp).mpr hab),sq,cp.mul_left hc⟩,
      h a (mem_filter.mpr ⟨hi,hc,hm⟩),hs,?_⟩
    intro hpr
    have he := (Nat.prime_dvd_prime_iff_eq hp.1 hpr).mp (dvd_mul_right p a)
    have := Nat.eq_of_mul_eq_mul_left hp.1.pos (show p*1 = p*a by simpa using he)
    omega
  have step (a : ℕ) (ha : a ∈ pool 1) :
      f (p*a) = p*(f (p*a)/p) ∧ f (p*a)/p ∈ pool (-1) := by
    obtain ⟨hb,hl,hm,hn⟩ := aux a ha
    obtain ⟨hf,hs,z,hz,he⟩ := sched.edge _ hb hl hm hn
    have hzw : ¬ p ∣ wheel z := by
      intro hdz
      have hfac : wheel z ∣ z.factorial := Nat.prod_primeFactors_dvd _
      exact (not_le_of_gt (hz.trans_lt hw)) (hp.1.dvd_factorial.mp (dvd_trans hdz hfac))
    have hd := (preserves hp.1 hzw).mpr (dvd_mul_right p a)
    rw [he] at hd
    have heq := (Nat.mul_div_cancel' ((preserves hp.1 hzw).mp hd)).symm
    refine ⟨heq,?_⟩
    obtain ⟨hi,_,hc⟩ := mem_filter.mp hf
    rw [heq] at hi hc hs
    have hh := (inside hp).mp (mem_Ioc.mp hi)
    rw [lift_sign hp hh] at hs
    exact mem_filter.mpr ⟨mem_Ioc.mpr hh,hc.coprime_dvd_left (dvd_mul_left _ _),by omega⟩
  have hc : (pool 1).card ≤ (pool (-1)).card := by
    apply card_le_card_of_injOn (fun a => f (p*a)/p) (fun a ha => (step a ha).2)
    intro a ha b hb he
    change f (p*a)/p = f (p*b)/p at he
    apply Nat.eq_of_mul_eq_mul_left hp.1.pos
    apply sched.inj (aux a ha) (aux b hb)
    exact (step a ha).1.trans ((congrArg (p * ·) he).trans (step b hb).1.symm)
  rw [plus,minus] at hc
  omega
theorem floor_bound {X W : ℕ} {left : Finset ℕ} {f : ℕ → ℕ}
    (sched : Schedule X W left f) (P : Finset ℕ)
    (hP : ∀ p ∈ P, large X p ∧ W < p) : P.card ≤ left.card := by
  classical
  have hex (p : ℕ) : ∃ a, p ∈ P → a ∈ pool 1 ∧ p*a ∈ left := by
    by_cases h : p ∈ P
    · obtain ⟨a,ha,hb⟩ := survivor sched (hP p h).1 (hP p h).2
      exact ⟨a,fun _ => ⟨ha,hb⟩⟩
    · exact ⟨0,fun h' => False.elim (h h')⟩
  choose a ha using hex
  apply card_le_card_of_injOn (fun p => p * a p) (fun p h => (ha p h).2)
  intro p hp q hq he
  have hpr := (hP p hp).1
  have hqr := (hP q hq).1
  have hab := mem_Ioc.mp (mem_filter.mp (ha q hq).1).1
  change p * a p = q * a q at he
  have hd : p ∣ q * a q := he ▸ dvd_mul_right p (a p)
  have hn : ¬ p ∣ a q := fun h => (not_le_of_gt (hab.2.trans_lt hpr.2.1))
    (Nat.le_of_dvd (by omega) h)
  exact (Nat.prime_dvd_prime_iff_eq hpr.1 hqr.1).mp ((hpr.1.dvd_mul.mp hd).resolve_right hn)

theorem growing_wheel {X y : ℕ} {left : Finset ℕ} {f : ℕ → ℕ}
    (hx : 2655 * 2655 ≤ X) (hy : y ≤ X.sqrt)
    (sched : Schedule X y left f) :
    ((Ioc (X/2655) (X/2654)).filter Nat.Prime).card ≤ left.card := by
  apply floor_bound sched
  intro p h
  obtain ⟨hi,hp⟩ := mem_filter.mp h
  obtain ⟨lo,up⟩ := mem_Ioc.mp hi
  have hl : 2655 ≤ p := by omega
  have hpy : y < p := by
    have hlt : X < p * 2655 := by omega
    exact hy.trans_lt (Nat.sqrt_lt.mpr (hlt.trans_le (Nat.mul_le_mul_left p hl)))
  exact ⟨⟨hp,by omega,by omega,by omega⟩,hpy⟩
#print axioms survivor
#print axioms growing_wheel
end Lock53
