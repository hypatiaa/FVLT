import Mathlib

namespace RosetteSmallPrime.Arc

/-- Largest power of p at most X (used at p prime, X positive). -/
def wheel (X p : ℕ) : ℕ := p^(Nat.log p X)

/-- Frequency in turns, including one term per prime with its multiplicity. -/
noncomputable def freq (X d : ℕ) : ℝ :=
  (d.primeFactorsList.map fun p => ((wheel X p : ℝ)⁻¹)).sum

private theorem recip_bound (X p k : ℕ) (hX : 0<X) (hp : 1<p) (hk : p^k ≤ X) :
    ((wheel X p : ℝ)⁻¹) ≤ (X:ℝ)^(-((k:ℝ)/(k+1))) := by
  let q := wheel X p
  have hqpos : 0 < q := Nat.pow_pos (by omega)
  have h1 : p^k ≤ q :=
    Nat.pow_le_pow_right (by omega) (Nat.le_log_of_pow_le hp hk)
  have h2 : X ≤ q*p := by
    exact (by simpa [q,wheel,pow_succ] using (Nat.lt_pow_succ_log_self hp X).le)
  have h3 : X^k ≤ q^(k+1) := by
    calc X^k ≤ (q*p)^k := Nat.pow_le_pow_left h2 k
         _ = q^k*p^k := mul_pow .. 
         _ ≤ q^k*q := Nat.mul_le_mul_left _ h1
         _ = _ := (pow_succ _ _).symm
  have xh : (0:ℝ) < X := by exact_mod_cast hX
  have qh : (0:ℝ) < q := by exact_mod_cast hqpos
  have k1 : (0:ℝ)<(k+1:ℕ) := by positivity
  have h4 : (X:ℝ)^((k:ℝ)/((k+1:ℕ):ℝ)) ≤ (q:ℝ) := by
    have v := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (X:ℝ)^k)
      (by exact_mod_cast h3 : (X:ℝ)^k ≤ (q:ℝ)^(k+1)) (inv_nonneg.mpr k1.le)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (q:ℝ), ← Real.rpow_mul xh.le,
      ← Real.rpow_mul qh.le, mul_inv_cancel₀ k1.ne', Real.rpow_one] at v
    simpa [div_eq_mul_inv] using v
  change (q:ℝ)⁻¹ ≤ _
  rw [Real.rpow_neg xh.le]
  apply inv_anti₀ (Real.rpow_pos_of_pos xh _)
  simpa using h4

private theorem large_length (X : ℕ) (l : List ℕ) (hl : ∀ p ∈ l, X < p^3)
    (hpos : 0<l.prod) (hprod : l.prod ≤ X) : l.length ≤ 2 := by
  rcases l with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ <;> try simp
  change a*(b*(c*t.prod)) ≤ X at hprod
  change 0<a*(b*(c*t.prod)) at hpos
  have ht : 1 ≤ t.prod := by
    by_contra! h
    have hz : t.prod=0 := by omega
    simp [hz] at hpos
  let k := min a (min b c)
  have ka : k≤a := min_le_left .. 
  have kb : k≤b := (min_le_right ..).trans (min_le_left ..)
  have kc : k≤c := (min_le_right ..).trans (min_le_right ..)
  have kbig : X<k^3 := by
    have ke : k=a ∨ k=b ∨ k=c := by dsimp [k]; omega
    rcases ke with h|h|h <;> rw [h] <;> apply hl <;> simp
  have ctr : k^3 ≤ X := by
    calc k^3 = k*(k*(k*1)) := by ring
         _ ≤ a*(b*(c*t.prod)) := Nat.mul_le_mul ka (Nat.mul_le_mul kb (Nat.mul_le_mul kc ht))
         _ ≤ _ := hprod
  omega

private theorem length_le_log (X : ℕ) (l : List ℕ) (h : ∀ p∈l, 2≤p) (hp : l.prod≤X) :
    l.length ≤ Nat.log 2 X := by
  apply Nat.le_log_of_pow_le (by decide)
  apply le_trans _ hp
  clear hp
  induction l with
  | nil => simp
  | cons p t ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h p (by simp)) (ih (fun r hr => h r (by simp [hr])))

/-- The actual small-prime frequency bound, with the integer base-two logarithm. -/
theorem freq_le (X d : ℕ) (hX : 0<X) (hd : 0<d) (hdX : d≤X)
    (hs : ∀ p ∈ d.primeFactorsList, p^2 ≤ X) :
    freq X d ≤ 2 * (X:ℝ)^(-(2/3:ℝ)) + (Nat.log 2 X:ℝ)*(X:ℝ)^(-(3/4:ℝ)) := by
  let L := d.primeFactorsList
  let large := fun p : ℕ => decide (X<p^3)
  let u := (X:ℝ)^(-(2/3:ℝ))
  let v := (X:ℝ)^(-(3/4:ℝ))
  have hu : 0≤u := by dsimp [u]; positivity
  have hv : 0≤v := by dsimp [v]; positivity
  have hpr : ∀ p∈L, 1<p := fun _ h => (Nat.prime_of_mem_primeFactorsList h).one_lt
  have hprod : L.prod=d := Nat.prod_primeFactorsList hd.ne'
  have hsub := List.filter_sublist (p:=large) (l:=L)
  have hdvd := hsub.prod_dvd_prod
  have hflt : (L.filter large).prod ∣ d := hprod ▸ hdvd
  have fl := large_length X (L.filter large) (by simp [large]) (Nat.pos_of_dvd_of_pos hflt hd)
    ((Nat.le_of_dvd hd hflt).trans hdX)
  have ll := length_le_log X L hpr (hprod.le.trans hdX)
  have mass (l : List ℕ) (h1 : ∀ p∈l, 1<p) (h2 : ∀ p∈l, p^2≤X) :
      (l.map fun p => ((wheel X p : ℝ)⁻¹)).sum ≤ (l.filter large).length*u + l.length*v := by
    induction l with
    | nil => simp
    | cons p t ih =>
      have ht := ih (fun j hj => h1 j (by simp [hj])) (fun j hj => h2 j (by simp [hj]))
      by_cases hb : X<p^3
      · have hcost : ((wheel X p : ℝ)⁻¹) ≤ u := by
          convert recip_bound X p 2 hX (h1 p (by simp)) (h2 p (by simp)) using 1
          norm_num [u]
        simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons, Nat.cast_add,
          Nat.cast_one, show large p = true from by simp [large,hb], ite_true]
        nlinarith
      · have hcost : ((wheel X p : ℝ)⁻¹) ≤ v := by
          convert recip_bound X p 3 hX (h1 p (by simp)) (by omega) using 1
          norm_num [v]
        simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons, Nat.cast_add,
          Nat.cast_one, show large p = false from by simp [large,hb], Bool.false_eq_true, ite_false]
        nlinarith
  apply (mass L hpr hs).trans
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast fl) hu)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ll) hv)

def smallPrimes (X : ℕ) :=
  (Finset.range (X+1)).filter fun p => p.Prime ∧ p^2 ≤ X

def clockSize (X : ℕ) := ∏ p ∈ smallPrimes X, wheel X p

theorem clockSize_pos (X : ℕ) : 0 < clockSize X := by
  apply Finset.prod_pos
  intro p hp
  exact Nat.pow_pos (Finset.mem_filter.mp hp).2.1.pos

def exponent (X d : ℕ) : ℕ :=
  (d.primeFactorsList.map fun p => clockSize X / wheel X p).sum

theorem exponent_div_clock (X d : ℕ) (hdX : d≤X)
    (hs : ∀ p ∈ d.primeFactorsList, p^2≤X) :
    (exponent X d : ℝ)/(clockSize X : ℝ) = freq X d := by
  have hq : (0:ℝ) < clockSize X := by exact_mod_cast clockSize_pos X
  have hp (p : ℕ) (h : p ∈ d.primeFactorsList) :
      ((clockSize X / wheel X p : ℕ) : ℝ) =
      (clockSize X : ℝ) * ((wheel X p : ℝ)⁻¹) := by
    have hm : p ∈ smallPrimes X := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Nat.le_of_mem_primeFactorsList h; omega),
        Nat.prime_of_mem_primeFactorsList h,hs p h⟩
    have hv : wheel X p ∣ clockSize X := Finset.dvd_prod_of_mem _ hm
    rw [Nat.cast_div hv (by exact_mod_cast (Nat.pow_pos (Nat.prime_of_mem_primeFactorsList h).pos :
      0 < wheel X p).ne'),div_eq_mul_inv]
  have mass (l : List ℕ) (h : ∀ p∈l, p∈d.primeFactorsList) :
      ((l.map fun p => clockSize X / wheel X p).sum : ℕ) =
      (clockSize X:ℝ)*(l.map fun p => ((wheel X p:ℝ)⁻¹)).sum := by
    induction l with
    | nil => simp
    | cons p t ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
      rw [hp p (h p (by simp)),ih (fun j hj => h j (by simp [hj]))]
  unfold exponent freq
  rw [mass _ (fun _ h=>h)]
  field_simp

theorem bandwidth_div_clock (X d e : ℕ) (hX : 0<X) (hd : 0<d) (hdX : d≤X)
    (hs : ∀ p ∈ d.primeFactorsList, p^2≤X) :
    ((exponent X d - exponent X e : ℕ) : ℝ)/(clockSize X : ℝ)
      ≤ 2 * (X:ℝ)^(-(2/3:ℝ)) + (Nat.log 2 X:ℝ)*(X:ℝ)^(-(3/4:ℝ)) := by
  have hsub : ((exponent X d-exponent X e : ℕ) : ℝ) ≤ (exponent X d:ℝ) :=
    by exact_mod_cast Nat.sub_le (exponent X d) (exponent X e)
  apply le_trans (div_le_div_of_nonneg_right hsub (Nat.cast_nonneg (clockSize X)))
  rw [exponent_div_clock X d hdX hs]
  exact freq_le X d hX hd hdX hs

end RosetteSmallPrime.Arc
