import FVLTFiniteMeasurementV1
import Mathlib.Analysis.Fourier.ZMod

/-! Exact Fin/ZMod conversion and DFT of the actual H1 residue average. -/
namespace Ruliology.CellularAutomata.FVLTDFTPeriodAverageV1
open FVLTFiniteMeasurementV1 FVLTPeriodProjectorsV1 AddChar
noncomputable section
variable {N : ℕ} [NeZero N]

def toCyclic (x : State N) (t : ZMod N) : ℂ := x ⟨t.val,ZMod.val_lt t⟩
def fromCyclic (f : ZMod N → ℂ) (i : Fin N) : ℂ := f (i.val : ZMod N)

theorem from_to (x : State N) : fromCyclic (toCyclic x)=x := by
  funext i
  simp [fromCyclic,toCyclic,ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]

theorem to_from (f : ZMod N → ℂ) : toCyclic (fromCyclic f)=f := by
  funext t
  simp [toCyclic,fromCyclic]

def cyclicEquiv : State N ≃ (ZMod N → ℂ) where
  toFun := toCyclic
  invFun := fromCyclic
  left_inv := from_to
  right_inv := to_from

def natLift (f : ZMod N → ℂ) (t : ℕ) : ℂ := f (t : ZMod N)
def translate (h : ZMod N) (f : ZMod N → ℂ) (t : ZMod N) : ℂ := f (t+h)

def average (m : ℕ) (f : ZMod N → ℂ) : ZMod N → ℂ :=
  (((N/m:ℕ):ℂ)⁻¹) • ∑ j ∈ Finset.range (N/m), translate ((j*m:ℕ):ZMod N) f

omit [NeZero N] in
theorem average_apply (m : ℕ) (f : ZMod N → ℂ) (t : ZMod N) :
    average m f t = (((N/m:ℕ):ℂ)⁻¹) * ∑ j ∈ Finset.range (N/m), f (t+((j*m:ℕ):ZMod N)) := by
  simp [average,translate,smul_eq_mul]

theorem H1_average_eq (m : ℕ) (f : ZMod N → ℂ) (t : ZMod N) :
    Q N m (natLift f) t.val = average m f t := by
  rw [Q,average_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp [natLift]

theorem dft_translate (h k : ZMod N) (f : ZMod N → ℂ) :
    ZMod.dft (translate h f) k = ZMod.stdAddChar (h*k)*ZMod.dft f k := by
  rw [ZMod.dft_apply,ZMod.dft_apply,Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight h) _ _ ?_
  intro t
  change ZMod.stdAddChar (-(t*k))*f (t+h) =
    ZMod.stdAddChar (h*k)*(ZMod.stdAddChar (-((t+h)*k))*f (t+h))
  rw [← mul_assoc,← map_add_eq_mul]
  congr 2
  ring

theorem dft_average (m : ℕ) (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (average m f) k = (((N/m:ℕ):ℂ)⁻¹) *
      (∑ j ∈ Finset.range (N/m), ZMod.stdAddChar ((((j*m:ℕ):ZMod N)*k))) * ZMod.dft f k := by
  unfold average
  rw [map_smul,map_sum]
  simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,dft_translate]
  rw [← Finset.sum_mul]
  ring

end
end Ruliology.CellularAutomata.FVLTDFTPeriodAverageV1
