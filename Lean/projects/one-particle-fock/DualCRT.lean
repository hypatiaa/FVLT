import DualFock

namespace FVLT.DualCRT
noncomputable section
open Finset
variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Frequency of a product of characters pulled back along the two residue maps. -/
def dualBin (i : ZMod m) (j : ZMod n) : ZMod (m*n) :=
  ((n*i.val+m*j.val : ℕ) : ZMod (m*n))

private lemma char_nat {r : ℕ} [NeZero r] (a : ℕ) :
    ZMod.stdAddChar (a : ZMod r) = Complex.exp (2*Real.pi*Complex.I*a/r) := by
  simpa using (ZMod.stdAddChar_coe (N := r) (a:ℤ))

omit [NeZero m] [NeZero n] in
private lemma crt_nat (h : m.Coprime n) (a : ℕ) :
    ZMod.chineseRemainder h (a : ZMod (m*n)) = ((a : ZMod m),(a : ZMod n)) := by
  rw [map_natCast]
  rfl

private lemma phase (h : m.Coprime n) (i : ZMod m) (j : ZMod n) (t : ZMod (m*n)) :
    ZMod.stdAddChar (t*dualBin i j) =
      ZMod.stdAddChar ((ZMod.chineseRemainder h t).1*i) *
      ZMod.stdAddChar ((ZMod.chineseRemainder h t).2*j) := by
  let u := t.val
  have ht : (u : ZMod (m*n)) = t := ZMod.natCast_zmod_val _
  rw [← ht,crt_nat]
  change ZMod.stdAddChar ((u : ZMod (m*n)) * ((n*i.val+m*j.val:ℕ):ZMod (m*n))) =
    ZMod.stdAddChar ((u : ZMod m)*i) * ZMod.stdAddChar ((u : ZMod n)*j)
  conv_rhs => rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j]
  push_cast
  simp only [← Nat.cast_mul, ← Nat.cast_add, char_nat, ← Complex.exp_add]
  congr 1
  push_cast
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp [hm,hn]


private lemma scaled (h : m.Coprime n) (i : ZMod m) (j : ZMod n) :
    ZMod.chineseRemainder h (dualBin i j) = ((n:ZMod m)*i,(m:ZMod n)*j) := by
  rw [dualBin,crt_nat]
  simp

private def uLeft (h : m.Coprime n) : (ZMod m)ˣ :=
  ((ZMod.isUnit_iff_coprime n m).mpr h.symm).unit

/-- The frequency bijection is the dual of CRT, not the CRT residue map itself. -/
def dualEquiv (h : m.Coprime n) : ZMod m × ZMod n ≃ ZMod (m*n) :=
  ((uLeft h).mulLeft.prodCongr (uLeft h.symm).mulLeft).trans (ZMod.chineseRemainder h).toEquiv.symm

theorem dualEquiv_apply (h : m.Coprime n) (p : ZMod m × ZMod n) :
    dualEquiv h p = dualBin p.1 p.2 := by
  apply (ZMod.chineseRemainder h).injective
  rw [scaled]
  rcases p with ⟨i,j⟩
  simp [dualEquiv,uLeft, Units.mulLeft]

private lemma unit_val {d : ℕ} [NeZero d] (k : ZMod d) :
    IsUnit k ↔ k.val.Coprime d := by
  simpa using (ZMod.isUnit_iff_coprime k.val d)

/-- A dual bin is primitive exactly when both local frequencies are primitive. -/
theorem primitive_dualBin (h : m.Coprime n) (i : ZMod m) (j : ZMod n) :
    (dualBin i j).val.Coprime (m*n) ↔ i.val.Coprime m ∧ j.val.Coprime n := by
  rw [← unit_val, ← unit_val, ← unit_val]
  have eqv : IsUnit (dualBin i j) ↔ IsUnit ((ZMod.chineseRemainder h) (dualBin i j)) :=
    ⟨fun z => z.map _, fun z => by simpa using z.map (ZMod.chineseRemainder h).symm⟩
  rw [eqv,scaled,Prod.isUnit_iff]
  simp [IsUnit.mul_iff,(ZMod.isUnit_iff_coprime n m).mpr h.symm,(ZMod.isUnit_iff_coprime m n).mpr h]

def productSignal (h : m.Coprime n) (f : ZMod m → ℂ) (g : ZMod n → ℂ) (t : ZMod (m*n)) :=
  f (ZMod.chineseRemainder h t).1 * g (ZMod.chineseRemainder h t).2

theorem dft_product (h : m.Coprime n) (f : ZMod m → ℂ) (g : ZMod n → ℂ)
    (i : ZMod m) (j : ZMod n) :
    ZMod.dft (productSignal h f g) (dualBin i j) = ZMod.dft f i * ZMod.dft g j := by
  simp only [ZMod.dft_apply, smul_eq_mul,productSignal]
  let A := fun u : ZMod m => ZMod.stdAddChar (-(u*i))*f u
  let B := fun v : ZMod n => ZMod.stdAddChar (-(v*j))*g v
  calc
    _ = ∑ t : ZMod (m*n), A (ZMod.chineseRemainder h t).1 * B (ZMod.chineseRemainder h t).2 := by
      apply sum_congr rfl
      intro t _
      simp only [A,B,AddChar.map_neg_eq_inv,phase h, mul_inv_rev]
      ring
    _ = ∑ p : ZMod m × ZMod n, A p.1 * B p.2 :=
      (ZMod.chineseRemainder h).toEquiv.sum_comp (fun p => A p.1 * B p.2)
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [← mul_sum,← sum_mul,A,B]

open FVLT.DualFock

/-- Multiplicativity with amplitudes normalized by the group size. -/
theorem amplitude_product (h : m.Coprime n) (f : ZMod m → ℂ) (g : ZMod n → ℂ)
    (i : ZMod m) (j : ZMod n) :
    amplitude (productSignal h f g) (dualBin i j) = amplitude f i * amplitude g j := by
  simp only [amplitude,dft_product,Nat.cast_mul]
  ring

/-- Restrict the dual CRT permutation to the primitive conductor. -/
theorem primitive_product (h : m.Coprime n) :
    ((primitive m) ×ˢ (primitive n)).map (dualEquiv h).toEmbedding = primitive (m*n) := by
  ext k
  obtain ⟨⟨i,j⟩,rfl⟩ := (dualEquiv h).surjective k
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  simp [primitive,dualEquiv_apply,primitive_dualBin h]

theorem primitive_count_product (h : m.Coprime n) :
    (primitive (m*n)).card = (primitive m).card * (primitive n).card := by
  rw [← primitive_product h,card_map,card_product]

/-- The top-conductor energy of a product of CRT-pulled signals is the product
of their top-conductor energies for the sum inner product. -/
theorem fullEnergy_product (h : m.Coprime n) (f : ZMod m → ℂ) (g : ZMod n → ℂ) :
    fullEnergy (productSignal h f g) = fullEnergy f * fullEnergy g := by
  rw [full_energy_all_bins,full_energy_all_bins f,full_energy_all_bins g,← primitive_product h]
  simp only [sum_map,Equiv.coe_toEmbedding,dualEquiv_apply,amplitude_product,product_mass,Nat.cast_mul]
  ring

end
end FVLT.DualCRT
