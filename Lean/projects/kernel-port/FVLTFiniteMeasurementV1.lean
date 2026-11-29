import FVLTPeriodicTailBridgeV1
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Finite exact-conductor measurement and Born probabilities

State N is the complex N-sample space with explicitly declared Euclidean SUM
inner product, not the default function-space sup norm. H1 projectors are
restricted to this space. Nonnegative real squared norms supply Born weights.
-/
namespace Ruliology.CellularAutomata.FVLTFiniteMeasurementV1

open FVLTPeriodProjectorsV1 FVLTConductorProjectorsV1 FVLTRule30WindowBridgeV1
open FVLTPeriodicTailBridgeV1
open scoped BigOperators
noncomputable section

abbrev State (N : ℕ) := Fin N → ℂ
abbrev Label (N : ℕ) := ↥N.divisors

def extend {N : ℕ} (x : State N) (t : ℕ) : ℂ :=
  if h : t<N then x ⟨t,h⟩ else 0

theorem extend_add {N : ℕ} (x y : State N) :
    extend (x+y) = fun t => extend x t+extend y t := by
  funext t
  by_cases h : t<N <;> simp [extend,h]

theorem extend_smul {N : ℕ} (c : ℂ) (x : State N) :
    extend (c • x) = fun t => c*extend x t := by
  funext t
  by_cases h : t<N <;> simp [extend,h,smul_eq_mul]

def op (N q : ℕ) : State N →ₗ[ℂ] State N where
  toFun x i := P N q (extend x) i.val
  map_add' x y := by funext i; rw [extend_add,P_add]; rfl
  map_smul' c x := by funext i; rw [extend_smul,P_smul]; rfl

def inner {N : ℕ} (x y : State N) : ℂ := ∑ i : Fin N, star (x i)*y i
def normSq {N : ℕ} (x : State N) : ℝ := ∑ i : Fin N, Complex.normSq (x i)

theorem inner_self {N : ℕ} (x : State N) : inner x x = (normSq x : ℂ) := by
  simp only [inner,normSq,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]
  rfl

theorem normSq_nonneg {N : ℕ} (x : State N) : 0 ≤ normSq x :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (x i))

theorem normSq_pos {N : ℕ} (x : State N) (hx : x ≠ 0) : 0 < normSq x := by
  classical
  have he : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i,hi⟩ := he
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (x j))
    ⟨i,Finset.mem_univ i,Complex.normSq_pos.mpr hi⟩

theorem extend_op_on_range {N q : ℕ} (x : State N) {t : ℕ} (ht : t<N) :
    extend (op N q x) t = P N q (extend x) t := by simp [extend,op,ht]

theorem op_idempotent {N q : ℕ} (hN : 0<N) (hq : q ∣ N) :
    (op N q).comp (op N q) = op N q := by
  apply LinearMap.ext
  intro x
  funext i
  change P N q (extend (op N q x)) i.val = P N q (extend x) i.val
  rw [P_congr_on_range hN q (fun t ht => extend_op_on_range x ht),P_idem hN hq]

theorem op_orthogonal {N q r : ℕ} (hN : 0<N) (hq : q ∣ N) (hr : r ∣ N) (hne : q≠r) :
    (op N q).comp (op N r) = 0 := by
  apply LinearMap.ext
  intro x
  funext i
  change P N q (extend (op N r x)) i.val = 0
  rw [P_congr_on_range hN q (fun t ht => extend_op_on_range x ht),
    P_orthogonal_of_ne hN hq hr hne]

theorem inner_as_sumSesq {N : ℕ} (x y : State N) :
    inner x y = sumSesqInner (starRingEnd ℂ) N (extend x) (extend y) := by
  unfold inner sumSesqInner
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [extend,i.isLt]

theorem op_selfAdjoint {N q : ℕ} (hN : 0<N) (hq : q ∣ N) (x y : State N) :
    inner (op N q x) y = inner x (op N q y) := by
  rw [inner_as_sumSesq,inner_as_sumSesq]
  calc
    _ = sumSesqInner (starRingEnd ℂ) N (P N q (extend x)) (extend y) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [extend_op_on_range x (Finset.mem_range.mp ht)]
    _ = sumSesqInner (starRingEnd ℂ) N (extend x) (P N q (extend y)) :=
      P_selfAdjoint_sesqInner (starRingEnd ℂ) hN hq (extend x) (extend y)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [extend_op_on_range y (Finset.mem_range.mp ht)]

/-- The nonnegative real projected norm is exactly H1's conjugate energy. -/
theorem projected_normSq_eq_H1 {N q : ℕ} (x : State N) :
    (normSq (op N q x) : ℂ) = E_full_sesq (starRingEnd ℂ) N q (extend x) := by
  rw [← inner_self,inner_as_sumSesq]
  unfold E_full_sesq sumSesqInner
  apply Finset.sum_congr rfl
  intro t ht
  simp only [extend_op_on_range x (Finset.mem_range.mp ht)]

theorem op_complete {N : ℕ} (hN : 0<N) (x : State N) :
    (∑ q : Label N, op N q.val x) = x := by
  funext i
  simp only [Finset.sum_apply]
  change (∑ q : Label N, P N q.val (extend x) i.val) = x i
  calc
    _ = ∑ q ∈ N.divisors, P N q (extend x) i.val :=
      Finset.sum_coe_sort N.divisors (fun q => P N q (extend x) i.val)
    _ = x i := by
      rw [sum_P_divisors_eq_self_on_range hN (extend x) i.isLt]
      simp [extend,i.isLt]

/-- Finite projection-valued resolution, in explicitly declared sum-inner coordinates. -/
structure FinitePVM (N : ℕ) where
  projector : Label N → State N →ₗ[ℂ] State N
  idempotent : ∀ q, (projector q).comp (projector q) = projector q
  orthogonal : ∀ q r, q≠r → (projector q).comp (projector r) = 0
  selfAdjoint : ∀ q x y, inner (projector q x) y = inner x (projector q y)
  complete : ∀ x, (∑ q : Label N, projector q x) = x

def conductorPVM {N : ℕ} (hN : 0<N) : FinitePVM N where
  projector q := op N q.val
  idempotent q := op_idempotent hN (Nat.dvd_of_mem_divisors q.property)
  orthogonal q r h := op_orthogonal hN (Nat.dvd_of_mem_divisors q.property)
    (Nat.dvd_of_mem_divisors r.property) (fun hv => h (Subtype.ext hv))
  selfAdjoint q := op_selfAdjoint hN (Nat.dvd_of_mem_divisors q.property)
  complete := op_complete hN

theorem inner_sum_right {N : ℕ} {I : Type*} [Fintype I] (x : State N) (y : I → State N) :
    inner x (∑ i : I, y i) = ∑ i : I, inner x (y i) := by
  simp only [inner,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

theorem sum_projected_normSq {N : ℕ} (hN : 0<N) (x : State N) :
    (∑ q : Label N, normSq (op N q.val x)) = normSq x := by
  have henergy : ∀ q : Label N, (normSq (op N q.val x) : ℂ) = inner x (op N q.val x) := by
    intro q
    rw [← inner_self,op_selfAdjoint hN (Nat.dvd_of_mem_divisors q.property)]
    have hid := congrArg (fun L : State N →ₗ[ℂ] State N => L x)
      (op_idempotent hN (Nat.dvd_of_mem_divisors q.property))
    change op N q.val (op N q.val x) = op N q.val x at hid
    rw [hid]
  apply Complex.ofReal_injective
  push_cast
  simp_rw [henergy]
  rw [← inner_sum_right,op_complete hN,inner_self]

def born {N : ℕ} (x : State N) (q : Label N) : ℝ := normSq (op N q.val x)/normSq x

theorem born_eq_H1 {N : ℕ} (x : State N) (q : Label N) :
    born x q = (E_full_sesq (starRingEnd ℂ) N q.val (extend x)).re /
      (sumSesqInner (starRingEnd ℂ) N (extend x) (extend x)).re := by
  rw [← projected_normSq_eq_H1,← inner_as_sumSesq,inner_self]
  rfl

theorem born_nonneg {N : ℕ} (x : State N) (q : Label N) : 0 ≤ born x q :=
  div_nonneg (normSq_nonneg _) (normSq_nonneg _)

theorem born_sum_one {N : ℕ} (hN : 0<N) (x : State N) (hx : x ≠ 0) :
    (∑ q : Label N, born x q) = 1 := by
  simp only [born,div_eq_mul_inv,← Finset.sum_mul]
  rw [sum_projected_normSq hN]
  exact mul_inv_cancel₀ (ne_of_gt (normSq_pos x hx))

def sample {K : Type} (N : ℕ) (x : ℕ → K) : Fin N → K := fun i => x i.val

theorem sample_projector {N q : ℕ} (hN : 0<N) (x : ℕ → ℂ) (i : Fin N) :
    op N q (sample N x) i = P N q x i.val := by
  apply P_congr_on_range hN q
  intro t ht
  simp [extend,sample,ht]

theorem sampled_periodic_born_zero {N p : ℕ} (hN : 0<N) (hp : p ∣ N)
    {x : ℕ → ℂ} (hx : IsPeriodic p x) (q : Label N) (hqp : ¬ q.val ∣ p) :
    born (sample N x) q = 0 := by
  have hz : op N q.val (sample N x) = 0 := by
    funext i
    rw [sample_projector hN,P_zero_of_periodic hN (Nat.dvd_of_mem_divisors q.property) hp hqp hx]
    rfl
  simp [born,hz,normSq]

theorem center_tail_born_zero {T p t0 N : ℕ}
    (hf : ∀ t, T≤t → Rule30Prize.center (t+p)=Rule30Prize.center t)
    (ht0 : T≤t0) (hN : 0<N) (hp : p ∣ N) (q : Label N) (hqp : ¬ q.val ∣ p) :
    born (sample N (cellWindowSignal (K:=ℂ) 0 t0)) q = 0 := by
  change born (sample N (boolWindowSignal (K:=ℂ) Rule30Prize.center t0)) q = 0
  exact sampled_periodic_born_zero hN hp (tailSignal_periodic hf ht0) q hqp

theorem sample_bool_normSq (N : ℕ) (f : ℕ → Bool) (t0 : ℕ) :
    normSq (sample N (boolWindowSignal (K:=ℂ) f t0)) = (N:ℝ) := by
  have h : ∀ b : Bool, Complex.normSq (spinPM (K:=ℂ) b) = 1 := by
    intro b
    cases b <;> norm_num [spinPM,Complex.normSq]
  simp only [normSq,sample,boolWindowSignal]
  simp_rw [h]
  simp

theorem sample_bool_ne_zero {N : ℕ} (hN : 0<N) (f : ℕ → Bool) (t0 : ℕ) :
    sample N (boolWindowSignal (K:=ℂ) f t0) ≠ 0 := by
  intro hz
  have h := sample_bool_normSq N f t0
  rw [hz] at h
  simp [normSq] at h
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  linarith

def inPeriodProbability {N : ℕ} (x : State N) (p : ℕ) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q : Label N => q.val ∣ p), born x q

theorem center_tail_inPeriodProbability_one {T p t0 N : ℕ}
    (hf : ∀ t, T≤t → Rule30Prize.center (t+p)=Rule30Prize.center t)
    (ht0 : T≤t0) (hN : 0<N) (hp : p ∣ N) :
    inPeriodProbability (sample N (cellWindowSignal (K:=ℂ) 0 t0)) p = 1 := by
  let x := sample N (cellWindowSignal (K:=ℂ) 0 t0)
  have hx : x ≠ 0 := sample_bool_ne_zero hN Rule30Prize.center t0
  have hs : inPeriodProbability x p = ∑ q : Label N, born x q := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q _ hnot
    have hqp : ¬ q.val ∣ p := by simpa using hnot
    exact center_tail_born_zero hf ht0 hN hp q hqp
  rw [hs]
  exact born_sum_one hN x hx

/-- Nonvacuous fixed-P=4 probe: conductor8 in an eight-sample tail window. -/
theorem center_period4_born8_zero {T t0 : ℕ}
    (hf : ∀ t, T≤t → Rule30Prize.center (t+4)=Rule30Prize.center t) (ht0 : T≤t0) :
    born (sample 8 (cellWindowSignal (K:=ℂ) 0 t0))
      ⟨8,Nat.mem_divisors.mpr ⟨dvd_refl 8,by decide⟩⟩ = 0 :=
  center_tail_born_zero hf ht0 (by decide : 0<8) (by decide : 4 ∣ 8) _ (by decide)

end
end Ruliology.CellularAutomata.FVLTFiniteMeasurementV1
