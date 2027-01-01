import Spaces
open WeierstrassCurve WeierstrassCurve.Affine Polynomial Module FVLT.Poles
open scoped nonZeroDivisors
noncomputable section
namespace FVLT.Geometry

theorem represents (u : Kˣ) : ∃ f g : R⁰, frac f g = u := by
  obtain ⟨x,y,h,e⟩ := IsFractionRing.div_surjective R (u : K)
  have hx : x ≠ 0 := by
    intro hx
    rw [hx,map_zero,zero_div] at e
    exact u.ne_zero e.symm
  exact ⟨⟨x,mem_nonZeroDivisors_of_ne_zero hx⟩,⟨y,h⟩, Units.ext e⟩

theorem unique_div (u : Kˣ) : ∃! d : DivPair, d ∈ principals ∧ d.1 = toPrincipalIdeal R K u := by
  obtain ⟨f,g,rfl⟩ := represents u
  refine ⟨chart f / chart g,⟨principals.div_mem (chart_mem f) (chart_mem g),finite_chart f g⟩,?_⟩
  rintro d ⟨hd,e⟩
  have eq := e.trans (finite_chart f g).symm
  exact Prod.ext eq (same_infinity hd (principals.div_mem (chart_mem f) (chart_mem g)) eq)

def divOf (u : Kˣ) := Classical.choose (unique_div u).exists
theorem spec (u : Kˣ) : divOf u ∈ principals ∧ (divOf u).1 = toPrincipalIdeal R K u :=
  Classical.choose_spec (unique_div u).exists

theorem div_mul (u v : Kˣ) : divOf (u*v) = divOf u * divOf v := by
  apply (unique_div (u*v)).unique (spec _)
  exact ⟨principals.mul_mem (spec u).1 (spec v).1, by rw [Prod.fst_mul,(spec u).2,(spec v).2,map_mul]⟩

theorem marked_divisor (a b c : ℤ) : (∃ u : Kˣ, divOf u = divisor a b c) ↔ Principal a b c := by
  rw [← projective_iff]
  constructor
  · rintro ⟨u,e⟩;rw [← e];exact (spec u).1
  · intro h
    obtain ⟨f,g,e⟩ := (show ∃ f g : R⁰, divisor a b c = chart f / chart g from h)
    exact ⟨frac f g, (unique_div _).unique (spec _) ⟨h,by rw [e,finite_chart]⟩⟩

def regular (u : Kˣ) := ((divOf u).1 : FractionalIdeal R⁰ K) ≤ 1

theorem regular_iff (u : Kˣ) : regular u ↔ ∃ f : R, algebraMap R K f = (u:K) := by
  unfold regular
  rw [(spec u).2, coe_toPrincipalIdeal,FractionalIdeal.spanSingleton_le_iff_mem,
    FractionalIdeal.mem_one_iff]

theorem integral_chart (u : Kˣ) (hu : regular u) :
    ∃ f : R⁰, algebraMap R K f = (u:K) ∧ divOf u = chart f := by
  obtain ⟨f,hf⟩ := (regular_iff u).mp hu
  have h : f ≠ 0 := by
    intro e; rw [e,map_zero] at hf;exact u.ne_zero hf.symm
  let t : R⁰ := ⟨f,mem_nonZeroDivisors_of_ne_zero h⟩
  refine ⟨t,hf,(unique_div u).unique (spec u) ⟨chart_mem t,?_⟩⟩
  change finitePart t = _
  unfold finitePart
  exact congrArg (toPrincipalIdeal R K) (Units.ext hf)

def orderO (u : Kˣ) : ℤ := (divOf u).2.toAdd
def rr (n : ℕ) : Submodule F K := (L n).map (IsScalarTower.toAlgHom F R K).toLinearMap

theorem sections (n : ℕ) (u : Kˣ) :
    (u:K) ∈ rr n ↔ regular u ∧ -(n:ℤ) ≤ orderO u := by
  constructor
  · rintro ⟨f,hf,e⟩
    change algebraMap R K f = (u:K) at e
    have hu := (regular_iff u).mpr ⟨f,e⟩
    obtain ⟨g,hg,eg⟩ := integral_chart u hu
    have ge : (g:R) = f := IsFractionRing.injective R K (hg.trans e.symm)
    refine ⟨hu,?_⟩
    rw [orderO,eg,← at_infinity,ge];exact hf
  · rintro ⟨hu,h⟩
    obtain ⟨f,hf,ef⟩ := integral_chart u hu
    rw [orderO,ef,← at_infinity] at h
    exact ⟨f,h,hf⟩

set_option maxHeartbeats 1000000 in
theorem rrDim (n : ℕ) : finrank F (rr n) = n/2+1+(n-1)/2 := by
  let e := (IsScalarTower.toAlgHom F R K).toLinearMap
  have inj : Function.Injective e := IsFractionRing.injective R K
  exact (Submodule.equivMapOfInjective e inj (L n)).finrank_eq.symm.trans (ranks n)

theorem onePointRR (n : ℕ) (hn : 1 ≤ n) : finrank F (rr n) + 1 = n+1 := by
  rw [rrDim];omega
end FVLT.Geometry
