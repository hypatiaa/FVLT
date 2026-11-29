import FVLTRule30WindowBridgeV1

/-!
# Eventual Rule 30 periods imply conductor support on aligned tail windows

Uses FVLT-H1's actual Q/P operators and canonical Rule 30 cell windows.
N>0 and period | N are essential: arbitrary truncation lengths may leak.
No nonlinear regeneration, seed-cone transfer or period exclusion is assumed.
-/
namespace Ruliology.CellularAutomata.FVLTPeriodicTailBridgeV1

open FVLTPeriodProjectorsV1 FVLTConductorProjectorsV1 FVLTRule30WindowBridgeV1
open scoped BigOperators

theorem P_comm_Q {K : Type} [Field K] (N q p : ℕ) (x : ℕ → K) (t : ℕ) :
    P N q (Q N p x) t = Q N p (P N q x) t := by
  unfold P
  rw [Q_sum]
  simp_rw [Q_smul]
  apply Finset.sum_congr rfl
  intro d _
  rw [Q_comm]

theorem P_comp_Q {K : Type} [Field K] [CharZero K] {N q p : ℕ}
    (hN : 0<N) (hq : q ∣ N) (hp : p ∣ N) (x : ℕ → K) (t : ℕ) :
    P N q (Q N p x) t = if q ∣ p then P N q x t else 0 := by
  rw [P_comm_Q,Q_comp_P hN hp hq]

theorem P_zero_of_periodic {K : Type} [Field K] [CharZero K] {N q p : ℕ}
    (hN : 0<N) (hq : q ∣ N) (hp : p ∣ N) (hqp : ¬ q ∣ p)
    {x : ℕ → K} (hx : IsPeriodic p x) (t : ℕ) : P N q x t = 0 := by
  have hfix : Q N p x = x := funext (Q_eq_self_of_periodic hN hp hx)
  have h := P_comp_Q hN hq hp x t
  rw [hfix,ite_eq_right hqp] at h
  exact h

theorem E_zero_of_periodic {K : Type} [Field K] [CharZero K] {N q p : ℕ}
    (hN : 0<N) (hq : q ∣ N) (hp : p ∣ N) (hqp : ¬ q ∣ p)
    {x : ℕ → K} (hx : IsPeriodic p x) : E_full N q x = 0 := by
  unfold E_full sumInner
  simp_rw [P_zero_of_periodic hN hq hp hqp hx]
  simp

theorem E_sesq_zero_of_periodic {K : Type} [Field K] [CharZero K] (cnj : K →+* K)
    {N q p : ℕ} (hN : 0<N) (hq : q ∣ N) (hp : p ∣ N) (hqp : ¬ q ∣ p)
    {x : ℕ → K} (hx : IsPeriodic p x) : E_full_sesq cnj N q x = 0 := by
  unfold E_full_sesq sumSesqInner
  simp_rw [P_zero_of_periodic hN hq hp hqp hx]
  simp

def offEnergy {K : Type} [Field K] (N p : ℕ) (x : ℕ → K) : K :=
  ∑ q ∈ N.divisors.filter (fun q => ¬ q ∣ p), E_full N q x

theorem offEnergy_zero_of_periodic {K : Type} [Field K] [CharZero K] {N p : ℕ}
    (hN : 0<N) (hp : p ∣ N) {x : ℕ → K} (hx : IsPeriodic p x) :
    offEnergy N p x = 0 := by
  apply Finset.sum_eq_zero
  intro q hq
  obtain ⟨hqN,hqp⟩ := Finset.mem_filter.mp hq
  exact E_zero_of_periodic hN (Nat.dvd_of_mem_divisors hqN) hp hqp hx

theorem tailSignal_periodic {K : Type} [Field K] {f : ℕ → Bool} {T p t0 : ℕ}
    (hf : ∀ t, T ≤ t → f (t+p)=f t) (ht0 : T ≤ t0) :
    IsPeriodic p (boolWindowSignal (K:=K) f t0) := by
  intro t
  unfold boolWindowSignal
  rw [show t0+(t+p)=t0+t+p by omega,hf (t0+t) (by omega)]

theorem tail_projector_zero {K : Type} [Field K] [CharZero K] {f : ℕ → Bool}
    {T p t0 N q : ℕ} (hf : ∀ t, T ≤ t → f (t+p)=f t) (ht0 : T ≤ t0)
    (hN : 0<N) (hp : p ∣ N) (hq : q ∣ N) (hqp : ¬ q ∣ p) (t : ℕ) :
    P N q (boolWindowSignal (K:=K) f t0) t = 0 :=
  P_zero_of_periodic hN hq hp hqp (tailSignal_periodic hf ht0) t

theorem tail_energy_zero {K : Type} [Field K] [CharZero K] {f : ℕ → Bool}
    {T p t0 N q : ℕ} (hf : ∀ t, T ≤ t → f (t+p)=f t) (ht0 : T ≤ t0)
    (hN : 0<N) (hp : p ∣ N) (hq : q ∣ N) (hqp : ¬ q ∣ p) :
    E_full N q (boolWindowSignal (K:=K) f t0) = 0 :=
  E_zero_of_periodic hN hq hp hqp (tailSignal_periodic hf ht0)

theorem center_tail_energy_zero {K : Type} [Field K] [CharZero K]
    {T p t0 N q : ℕ}
    (hf : ∀ t, T ≤ t → Rule30Prize.center (t+p)=Rule30Prize.center t)
    (ht0 : T ≤ t0) (hN : 0<N) (hp : p ∣ N) (hq : q ∣ N) (hqp : ¬ q ∣ p) :
    E_full N q (cellWindowSignal (K:=K) 0 t0) = 0 := by
  change E_full N q (boolWindowSignal (K:=K) Rule30Prize.center t0) = 0
  exact tail_energy_zero hf ht0 hN hp hq hqp

theorem center_tail_offEnergy_zero {K : Type} [Field K] [CharZero K]
    {T p t0 N : ℕ}
    (hf : ∀ t, T ≤ t → Rule30Prize.center (t+p)=Rule30Prize.center t)
    (ht0 : T ≤ t0) (hN : 0<N) (hp : p ∣ N) :
    offEnergy N p (cellWindowSignal (K:=K) 0 t0) = 0 := by
  change offEnergy N p (boolWindowSignal (K:=K) Rule30Prize.center t0) = 0
  exact offEnergy_zero_of_periodic hN hp (tailSignal_periodic (K:=K) hf ht0)

/-- Fixed-period P=4 test interface, every positive multiple window length. -/
theorem center_period4_tail_energy_zero {K : Type} [Field K] [CharZero K]
    {T t0 k q : ℕ} (hk : 0<k)
    (hf : ∀ t, T ≤ t → Rule30Prize.center (t+4)=Rule30Prize.center t)
    (ht0 : T ≤ t0) (hq : q ∣ 4*k) (hq4 : ¬ q ∣ 4) :
    E_full (4*k) q (cellWindowSignal (K:=K) 0 t0) = 0 :=
  center_tail_energy_zero hf ht0 (by omega) (dvd_mul_right 4 k) hq hq4

/-- Exact boundary-leakage witness: a periodic signal in a misaligned window. -/
def alternating (t : ℕ) : ℚ := if t%2=0 then -1 else 1

theorem alternating_period2 : IsPeriodic 2 alternating := by
  intro t
  simp [alternating]

theorem alternating_length3_leakage : E_full 3 3 alternating = (8/3:ℚ) := by
  have hc : ∀ t<3, alternating t = conePrefix (K:=ℚ) 3 1 t := by
    intro t ht
    have hcases : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hcases with rfl | rfl | rfl <;> norm_num [alternating,conePrefix,deltaMod]
  rw [E_full_congr_on_range (by decide : 0<3) 3 hc,
    E_full_conePrefix_of_gt_one (by decide : 0<3) (dvd_refl 3) (by decide : 1<3) 1]
  have ht : Nat.totient 3 = 2 := by decide
  rw [ht]
  norm_num

end Ruliology.CellularAutomata.FVLTPeriodicTailBridgeV1
