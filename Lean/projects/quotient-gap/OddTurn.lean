import SpinOrbit
namespace OddTurn

theorem sharpen (b d n p q k : ℤ) (hn : n ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hp : Odd p) (hq : Odd q)
    (h : (q:ℚ)/(2*n^2) = (p:ℚ)/(2*n^2)+2/((b:ℚ)*d)+k) :
    b*d ∣ 2*n^2 := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨w,hw⟩ := hq
  refine ⟨w-u-n^2*k,?_⟩
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  rw [hu,hw] at h
  push_cast at h
  field_simp at h
  apply Int.cast_injective (α := ℚ)
  push_cast
  linarith

theorem exclude (b d n : ℤ) (hn : 0<n) (hb : n<b) (hd : n<d)
    (bo : Odd b) (do' : Odd d) : ¬ b*d ∣ 2*n^2 := by
  rintro ⟨t,ht⟩
  have a : n^2 < b*d := by
    rw [pow_two]
    exact mul_lt_mul hb hd.le hn (by omega)
  have hpos : 0 < n^2 := by positivity
  have h1 : 0<t := by
    by_contra! h0
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ b*d by omega) h0
    omega
  have h2 : t<2 := by
    by_contra! h0
    have := mul_le_mul_of_nonneg_left h0 (show 0 ≤ b*d by omega)
    omega
  obtain ⟨r,hr⟩ := bo.mul do'
  rw [show t=1 by omega,mul_one] at ht
  omega

theorem blocked (b d n p q k : ℤ) (hn : 0<n) (hb : n<b) (hd : n<d)
    (bo : Odd b) (do' : Odd d) (hp : Odd p) (hq : Odd q) :
    (q:ℚ)/(2*n^2) ≠ (p:ℚ)/(2*n^2)+2/((b:ℚ)*d)+k := by
  intro h
  exact exclude b d n hn hb hd bo do'
    (sharpen b d n p q k hn.ne' (by omega) (by omega) hp hq h)

end OddTurn
#print axioms OddTurn.sharpen
#print axioms OddTurn.exclude
#print axioms OddTurn.blocked
