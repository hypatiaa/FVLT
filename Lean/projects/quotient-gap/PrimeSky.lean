import PrimeHits
open Finset GramLift
namespace PrimeSky
noncomputable section

def ink (i : ℕ) : ℂ := GramReturn.pen 1 (f i) i (1/3)
def side (i : ℕ) := if i%6 = 1 then f i else -f i

theorem phase (i : ℕ) :
    ink i = (f i:ℂ) * (Complex.exp ((Real.pi:ℂ)/3*Complex.I))^i := by
  unfold ink GramReturn.pen
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 2
  ring

theorem angle : Complex.exp ((Real.pi:ℂ)/3*Complex.I) =
    ((1/2:ℝ):ℂ) + (((Real.sqrt 3/2:ℝ):ℂ)*Complex.I) := by
  rw [show (Real.pi:ℂ)/3 = ((Real.pi/3:ℝ):ℂ) by push_cast; ring,
    Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    Real.cos_pi_div_three,Real.sin_pi_div_three]

theorem clock (i : ℕ) :
    ink i = ((f i/2:ℝ):ℂ) + ((Real.sqrt 3/2*side i:ℝ):ℂ)*Complex.I := by
  rw [phase]
  let z := Complex.exp ((Real.pi:ℂ)/3*Complex.I)
  have turn : z^6 = 1 := by
    unfold z
    rw [← Complex.exp_nat_mul, show (↑(6:ℕ):ℂ)*((Real.pi:ℂ)/3*Complex.I) =
      2*Real.pi*Complex.I by norm_num;ring,Complex.exp_two_pi_mul_I]
  have red : z^i = z^(i%6) := by
    calc
      _ = z^(i%6 + 6*(i/6)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,turn,one_pow,mul_one]
  change (f i:ℂ) * z^i = _
  rw [red]
  by_cases hc : i.Coprime 6
  · have u : (i%6).Coprime 6 := by
      rw [Nat.Coprime,← Nat.gcd_rec,Nat.gcd_comm]
      exact hc
    have r : i%6 = 1 ∨ i%6 = 5 := by
      have h : i%6 < 6 := Nat.mod_lt _ (by decide)
      generalize i%6 = j at u h ⊢
      interval_cases j <;> first | decide | contradiction
    rcases r with r|r
    · simp only [r,pow_one,side,↓reduceIte]
      unfold z
      rw [angle]
      push_cast
      ring
    · have hz : z^5 = star z := by
        unfold z
        rw [← Complex.exp_nat_mul,Complex.star_def,← Complex.exp_conj]
        simp only [map_mul,map_div₀,Complex.conj_ofReal,Complex.conj_I,map_ofNat]
        rw [show (↑(5:ℕ):ℂ)*((Real.pi:ℂ)/3*Complex.I) =
          (Real.pi:ℂ)/3*(-Complex.I)+2*Real.pi*Complex.I by norm_num;ring,
          Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
      rw [r,hz]
      unfold z
      rw [angle]
      simp [side,r]
      ring
  · simp [side,f,hc]

theorem transport {p m : ℕ} (hp : p.Prime) (hc : p.Coprime 6) (hd : m.Coprime p) :
    ink (m*p) = if p%6 = 1 then -ink m else -star (ink m) := by
  have e : f (m*p) = -f m := by
    have a := GramStrip.primeFlip hp hc m
    change f (m*p) = -GramStrip.mu (p*6) m at a
    rw [a]
    simp [GramStrip.mu,f,Nat.coprime_mul_iff_right]
    split <;> split <;> first | rfl | tauto
  have residues (x : ℕ) (hx : x.Coprime 6) : x%6 = 1 ∨ x%6 = 5 := by
    have u : (x%6).Coprime 6 := by
      rw [Nat.Coprime,← Nat.gcd_rec,Nat.gcd_comm]
      exact hx
    have h : x%6 < 6 := Nat.mod_lt _ (by decide)
    generalize x%6 = j at u h ⊢
    interval_cases j <;> first | decide | contradiction
  rw [clock,clock]
  by_cases h : m.Coprime 6
  · rcases residues p hc with a|a <;> rcases residues m h with b|b <;>
      simp [side,e,Nat.mul_mod m p 6,a,b] <;> ring
  · have z : f m = 0 := by simp [f,h]
    simp [side,e,z]

def draw (S : Finset ℕ) := ∑ i ∈ S, ink i

theorem read (S : Finset ℕ) :
    (draw S).re = (∑ i ∈ S, f i)/2 ∧
    (draw S).im = Real.sqrt 3/2 * ∑ i ∈ S, side i := by
  unfold draw
  simp [clock,Complex.re_sum,Complex.im_sum,sum_div,mul_sum]

theorem energy (S : Finset ℕ) :
    4 * Complex.normSq (draw S) = (∑ i ∈ S, f i)^2 + 3*(∑ i ∈ S, side i)^2 := by
  rw [Complex.normSq_apply,(read S).1,(read S).2]
  linear_combination (∑ i ∈ S, side i)^2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
theorem signedSquare (S : Finset ℕ) :
    2 * (Complex.normSq (draw S) + ((draw S)^2).re) = (∑ i ∈ S, f i)^2 := by
  rw [Complex.normSq_apply,sq,Complex.mul_re,(read S).1]
  ring

theorem runRead {ι : Type} (runs : Finset ι) (sites : ι → Finset ℕ)
    (h : ℝ) (hh : ∀ j ∈ runs, |∑ i ∈ sites j, f i| = h) :
    ∑ j ∈ runs, 2 * (Complex.normSq (draw (sites j)) + ((draw (sites j))^2).re) =
      (runs.card:ℝ)*h^2 := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro j hj
  rw [signedSquare,← sq_abs,hh j hj]
end
#print axioms signedSquare
#print axioms runRead
#print axioms transport
#print axioms phase
#print axioms angle
#print axioms clock
#print axioms read
#print axioms energy
end PrimeSky
