import Bridge
open WeierstrassCurve WeierstrassCurve.Affine Polynomial Module FVLT.Poles
open scoped nonZeroDivisors
noncomputable section
namespace FVLT.Geometry

def poleSet : Set ℕ := {n | ∃ u : Kˣ, regular u ∧ orderO u = -(n:ℤ)}

theorem addOrder (u v : Kˣ) : orderO (u*v) = orderO u + orderO v := by
  rw [orderO,div_mul];rfl

theorem fractionOrder (f g : R⁰) : orderO (frac f g) = (wt g:ℤ) - wt f := by
  have e : divOf (frac f g) = chart f / chart g := (unique_div _).unique (spec _)
    ⟨principals.div_mem (chart_mem f) (chart_mem g),finite_chart f g⟩
  rw [orderO,e]
  change -(wt f:ℤ) - -(wt g:ℤ) = _
  omega

theorem uniformizer : orderO (frac X0 Y0) = 1 := by
  rw [fractionOrder,xwt,ywt];decide

theorem actual_gap : 1 ∉ poleSet := by
  rintro ⟨u,hu,he⟩
  obtain ⟨f,_,e⟩ := integral_chart u hu
  rw [orderO,e] at he
  change -(wt f:ℤ) = -(↑(1:ℕ):ℤ) at he
  exact gap_one ⟨f,by omega⟩

theorem witness (n : ℕ) (h : 1 ≤ n) : n+1 ∈ poleSet := by
  obtain ⟨f,hf,hn⟩ := IsConcreteLE.exists_of_lt (strict n h)
  rw [membership] at hf hn
  have nz : f ≠ 0 := by
    intro e
    apply hn
    rw [← membership,e];exact (L n).zero_mem
  let t : R⁰ := ⟨f,mem_nonZeroDivisors_of_ne_zero nz⟩
  let u := frac t 1
  have he : algebraMap R K f = (u:K) := by
    change _ = algebraMap R K f / algebraMap R K (1:R)
    simp
  obtain ⟨g,hg,eg⟩ := integral_chart u ((regular_iff u).mpr ⟨f,he⟩)
  refine ⟨u,(regular_iff u).mpr ⟨f,he⟩,?_⟩
  rw [orderO,eg]
  change -(wt g:ℤ) = _
  rw [show (g:R) = f from IsFractionRing.injective R K (hg.trans he.symm)]
  omega

theorem allGaps : {n : ℕ | 0 < n ∧ n ∉ poleSet} = {1} := by
  ext n
  change 0 < n ∧ n ∉ poleSet ↔ n = 1
  constructor
  · rintro ⟨hn,ng⟩
    by_contra h
    apply ng
    convert witness (n-1) (by omega) using 1
    omega
  · rintro rfl
    exact ⟨by decide,actual_gap⟩

theorem actual_inc (n : ℕ) (h : Supported markedRelations n) : n ∈ poleSet := by
  by_cases e : n = 0
  · subst n
    have t := addOrder 1 1
    rw [one_mul] at t
    exact ⟨1,(regular_iff _).mpr ⟨1,by simp⟩,by omega⟩
  by_contra ne
  have hh : n ∈ {k : ℕ | 0 < k ∧ k ∉ poleSet} := ⟨by omega,ne⟩
  rw [allGaps,← markedGaps] at hh
  exact hh.2 h

theorem gapCount : {n : ℕ | 0 < n ∧ n ∉ poleSet}.ncard = 1 := by
  rw [allGaps,Set.ncard_singleton]

theorem jump (n : ℕ) (h : Supported markedRelations (n+1)) :
    finrank F (rr n) < finrank F (rr (n+1)) := by
  have ne : n ≠ 0 := by
    rintro rfl
    exact actual_gap (actual_inc _ h)
  rw [rrDim,rrDim]
  omega

theorem applyGenus (g N : ℕ) (pos : 1 ≤ N) (rrEval : finrank F (rr N)+g = N+1) : g ≤ 1 :=
  genusBound markedRelations firstPrincipal secondPrincipal (fun n => finrank F (rr n))
    (by rw [rrDim]) jump g N pos rrEval

theorem genus_unique (g N : ℕ) (pos : 1 ≤ N) : finrank F (rr N)+g = N+1 ↔ g = 1 := by
  have h := onePointRR N pos
  omega
end FVLT.Geometry

namespace FVLT.Geometry

theorem wt_add (f g : R) : wt (f+g) ≤ max (wt f) (wt g) := by
  rw [← membership]
  exact (L _).add_mem ((membership _ _).mpr (le_max_left _ _))
    ((membership _ _).mpr (le_max_right _ _))

theorem clear (u d : Kˣ) (x : R⁰) (e : (u:K)*d = algebraMap R K x) :
    orderO u + orderO d = -(wt x:ℤ) := by
  have h : regular (u*d) := (regular_iff _).mpr ⟨x,e.symm⟩
  obtain ⟨g,hg,eg⟩ := integral_chart (u*d) h
  have g_x : (g:R) = x := IsFractionRing.injective R K (hg.trans e)
  rw [← addOrder,orderO,eg]
  change -(wt g:ℤ) = _
  rw [g_x]

theorem ultrametric (u v w : Kˣ) (sum : (u:K) + v = w) :
    min (orderO u) (orderO v) ≤ orderO w := by
  obtain ⟨a,b,rfl⟩ := represents u
  obtain ⟨c,d,rfl⟩ := represents v
  let z := frac (b*d) 1
  have hz : (z:K) = algebraMap R K b * algebraMap R K d := by
    change algebraMap R K ((b:R)*d) / algebraMap R K (1:R) = _
    simp
  have nz (f : R⁰) : algebraMap R K f ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R K) f.property
  have h₁ : (frac a b:K) * z = algebraMap R K (a*d:R⁰) := by
    rw [hz,Submonoid.coe_mul,map_mul]
    change algebraMap R K a / algebraMap R K b * _ = _
    rw [← mul_assoc,div_mul_cancel₀ _ (nz b)]
  have h₂ : (frac c d:K) * z = algebraMap R K (c*b:R⁰) := by
    rw [hz,Submonoid.coe_mul,map_mul,mul_comm (algebraMap R K b)]
    change algebraMap R K c / algebraMap R K d * _ = _
    rw [← mul_assoc,div_mul_cancel₀ _ (nz d)]
  have e : (w:K)*z = algebraMap R K ((↑(a*d:R⁰):R)+↑(c*b:R⁰)) := by
    rw [← sum,add_mul,h₁,h₂,map_add]
  have hn : (↑(a*d:R⁰):R)+↑(c*b:R⁰) ≠ 0 := by
    intro zero
    rw [zero,map_zero] at e
    exact mul_ne_zero w.ne_zero z.ne_zero e
  let s : R⁰ := ⟨_,mem_nonZeroDivisors_of_ne_zero hn⟩
  have hs : wt s ≤ max (wt (a*d:R⁰)) (wt (c*b:R⁰)) := wt_add _ _
  have u₁ := clear (frac a b) z (a*d) h₁
  have u₂ := clear (frac c d) z (c*b) h₂
  have u₃ := clear w z s e
  omega
end FVLT.Geometry
