import CompareArc

open MeasureTheory Set CompareArc
noncomputable section
namespace TypeTwo

abbrev Pair := ℕ × ℕ
def prod (p : Pair) := p.1*p.2
def coeff (P : Finset Pair) (w : Pair → ℝ) (k : ℕ) :=
  ∑ p ∈ P, if prod p = k then w p else 0
def grouped (P : Finset Pair) (w : Pair → ℝ) (F : ℕ → ℝ) :=
  ∑ k ∈ P.image prod, coeff P w k * F k

theorem collapse (P : Finset Pair) (w : Pair → ℝ) (F : ℕ → ℝ) :
    grouped P w F = ∑ p ∈ P, w p * F (prod p) := by
  unfold grouped coeff
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_eq_single_of_mem (prod p) (Finset.mem_image_of_mem prod hp)]
  · simp
  · intro k _ ne
    simp [Ne.symm ne]

def mark (r m : ℕ) : ℝ := if m%6 = r then 1 else 0
def chi (odd : Bool) (m : ℕ) := mark 1 m + (if odd then -1 else 1) * mark 5 m

theorem multiplicative (odd : Bool) (m n : ℕ) :
    chi odd (m*n) = chi odd m * chi odd n := by
  unfold chi mark
  rw [Nat.mul_mod]
  have a := Nat.mod_lt m (by decide : 0 < 6)
  have b := Nat.mod_lt n (by decide : 0 < 6)
  generalize m%6 = u at *
  generalize n%6 = v at *
  interval_cases u <;> interval_cases v <;> cases odd <;> norm_num

def channel (P : Finset Pair) (w : Pair → ℝ) (F : ℕ → ℝ) (r : ℕ) :=
  grouped P w (fun k => F k * mark r k)
def twist (P : Finset Pair) (w : Pair → ℝ) (F : ℕ → ℝ) (odd : Bool) :=
  ∑ p ∈ P, w p * F (prod p) * (chi odd p.1 * chi odd p.2)

theorem split (P : Finset Pair) (w : Pair → ℝ) (F : ℕ → ℝ) (odd : Bool) :
    twist P w F odd = channel P w F 1 + (if odd then -1 else 1)*channel P w F 5 := by
  unfold channel twist
  rw [collapse,collapse,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← multiplicative]
  unfold prod chi
  ring

theorem joint (P : Finset Pair) (w : Pair → ℝ) (F : ℕ → ℝ) :
    2*((channel P w F 1)^2 + (channel P w F 5)^2) =
      (twist P w F false)^2 + (twist P w F true)^2 := by
  rw [split,split]
  norm_num
  ring

theorem factor (M L : Finset ℕ) (a b F : ℕ → ℝ) (odd : Bool) :
    twist (M ×ˢ L) (fun p => a p.1*b p.2) F odd =
      ∑ m ∈ M, ∑ n ∈ L, (a m * chi odd m) * (b n * chi odd n) * F (m*n) := by
  unfold twist
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  simp only [prod]
  ring

def kernel (h H : ℕ) (s : ℝ) (k : ℕ) : ℝ :=
  (if ⌊s⌋₊ < k ∧ k ≤ ⌊s⌋₊+h then 1 else 0) -
    (h:ℝ)/H * (if ⌊s⌋₊ < k ∧ k ≤ ⌊s⌋₊+H then 1 else 0)

theorem collision :
    prod (55,91) = 5005 ∧ prod (65,77) = 5005 ∧
    coeff {(55,91),(65,77)} (fun _ => 1) 5005 = 2 ∧
    (55%6,91%6) = (1,1) ∧ (65%6,77%6) = (5,5) := by
  unfold coeff
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [prod]

theorem uniqueProduct (P : Finset Pair) (w : Pair → ℝ) (k : ℕ) :
    grouped P w (fun j => if j = k then 1 else 0) = coeff P w k := by
  rw [collapse]
  unfold coeff
  apply Finset.sum_congr rfl
  intro p _
  split <;> simp

def represents (P : Finset Pair) (w : Pair → ℝ) (h H : ℕ) (X : ℝ) : Prop :=
  ∀ s ∈ Icc X (2*X), ∀ r : ℕ, r = 1 ∨ r = 5 →
    residual h H r s = channel P w (kernel h H s) r

theorem transfer (P : Finset Pair) (w : Pair → ℝ) (h H : ℕ) (X : ℝ)
    (eqn : represents P w h H X) :
    2 * (∫ s in Icc X (2*X), energy h H s) =
    ∫ s in Icc X (2*X), ((twist P w (kernel h H s) false)^2 +
      (twist P w (kernel h H s) true)^2) := by
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  dsimp only [energy]
  rw [eqn s hs 1 (Or.inl rfl),eqn s hs 5 (Or.inr rfl)]
  exact joint _ _ _

theorem compare (P : Finset Pair) (w : Pair → ℝ) (h H : ℕ) (X C : ℝ)
    (eqn : represents P w h H X) (hx : 0 < X) (hh : h < H)
    (edge : (Real.log X)^40*h ≤ X)
    (long : ∀ s ∈ Icc X (2*X), ∀ r : ℕ, r = 1 ∨ r = 5 →
      2*(Real.log X)^40 * |refSum h H r s| ≤ h)
    (band : (Real.log X)^120 * (∫ s in Icc X (2*X),
      ((twist P w (kernel h H s) false)^2 + (twist P w (kernel h H s) true)^2)) ≤
      2*C*X*(h:ℝ)^2) : CompareAt h C X := by
  refine ⟨hx,edge,H,hh,?_,long⟩
  rw [← transfer P w h H X eqn] at band
  linarith

theorem expand (P : Finset Pair) (w : Pair → ℝ) (F : ℕ → ℝ) (S : Finset ℕ)
    (support : ∀ k ∉ S, F k = 0) :
    grouped P w F = ∑ k ∈ S, coeff P w k * F k := by
  unfold grouped
  have vanish (k : ℕ) (hk : k ∉ P.image prod) : coeff P w k = 0 := by
    unfold coeff
    apply Finset.sum_eq_zero
    intro p hp
    exact ite_eq_right (fun e => hk (Finset.mem_image.mpr ⟨p,hp,e⟩))
  let U := P.image prod ∪ S
  have a : P.image prod ⊆ U := Finset.subset_union_left
  have b : S ⊆ U := Finset.subset_union_right
  rw [Finset.sum_subset a (fun k _ hk => by rw [vanish k hk,zero_mul]),
      Finset.sum_subset b (fun k _ hk => by rw [support k hk,mul_zero])]

def window (h : ℕ) (s : ℝ) (k : ℕ) : ℝ :=
  if ⌊s⌋₊ < k ∧ k ≤ ⌊s⌋₊+h then 1 else 0

theorem actual (P : Finset Pair) (w : Pair → ℝ) (h r : ℕ) (s : ℝ)
    (hw : ∀ k ∈ Finset.Ioc ⌊s⌋₊ (⌊s⌋₊+h), k%6 = r →
      coeff P w k = (ArithmeticFunction.moebius k : ℝ)) :
    channel P w (window h s) r = TileMean.ap h r s := by
  unfold channel TileMean.ap
  rw [expand P w _ (Finset.Ioc ⌊s⌋₊ (⌊s⌋₊+h))]
  · apply Finset.sum_congr rfl
    intro k hk
    by_cases u : k%6 = r
    · simp [window, Finset.mem_Ioc.mp hk, mark, u, hw k hk u]
    · simp [mark,u]
  · intro k hk
    simp only [Finset.mem_Ioc] at hk
    simp [window,hk]

theorem fidelity (P : Finset Pair) (w : Pair → ℝ) (h H : ℕ) (X : ℝ)
    (hh : h ≤ H)
    (hw : ∀ s ∈ Icc X (2*X), ∀ k ∈ Finset.Ioc ⌊s⌋₊ (⌊s⌋₊+H),
      k%6 = 1 ∨ k%6 = 5 → coeff P w k = (ArithmeticFunction.moebius k : ℝ)) :
    represents P w h H X := by
  intro s hs r hr
  have u (k : ℕ) (hk : k ∈ Finset.Ioc ⌊s⌋₊ (⌊s⌋₊+H)) (e : k%6 = r) :=
    hw s hs k hk (by rwa [e])
  have v (k : ℕ) (hk : k ∈ Finset.Ioc ⌊s⌋₊ (⌊s⌋₊+h)) (e : k%6 = r) :=
    u k (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hk).1,
      (Finset.mem_Ioc.mp hk).2.trans (Nat.add_le_add_left hh _)⟩) e
  unfold CompareArc.residual refSum
  rw [← actual P w h r s v,← actual P w H r s u]
  unfold channel grouped
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold window kernel
  ring
theorem primeGap (P : Finset Pair) (w : Pair → ℝ) (k : ℕ) (pk : Nat.Prime k)
    (both : ∀ p ∈ P, 1 < p.1 ∧ 1 < p.2) :
    coeff P w k = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  apply ite_eq_right
  intro e
  have d : p.1 ∣ k := e ▸ dvd_mul_right p.1 p.2
  obtain ⟨a,b⟩ := both p hp
  have z := (Nat.dvd_prime pk).mp d
  unfold prod at e
  have u : p.1 * 1 < p.1 * p.2 := Nat.mul_lt_mul_of_pos_left b (by omega)
  rw [mul_one] at u
  omega

open ArithmeticFunction

def truncMu (U : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun d => if d ≤ U then moebius d else 0, by simp⟩

def tailMu (U : ℕ) := moebius - truncMu U
def partner (U : ℕ) : ArithmeticFunction ℤ := 1 - truncMu U * zeta

theorem partnerTail (U : ℕ) :
    partner U = (tailMu U * zeta : ArithmeticFunction ℤ) := by
  unfold partner tailMu
  rw [sub_mul,moebius_mul_coe_zeta]

theorem decomposition (U : ℕ) :
    moebius = truncMu U + truncMu U - (truncMu U * truncMu U) * zeta +
      tailMu U * partner U := by
  unfold tailMu partner
  calc
    _ = moebius + truncMu U * (1 - moebius * (zeta : ArithmeticFunction ℤ)) := by
      rw [moebius_mul_coe_zeta]; ring
    _ = _ := by ring

theorem lowVanish (U k : ℕ) (hk : k ≤ U) :
    tailMu U k = 0 ∧ partner U k = 0 := by
  have h (d : ℕ) (hd : d ≤ U) : tailMu U d = 0 := by
    unfold tailMu
    change moebius d - (if d ≤ U then moebius d else 0) = 0
    simp [hd]
  refine ⟨h k hk,?_⟩
  rw [partnerTail,ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨e,nz⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have u : p.1 ∣ k := e ▸ dvd_mul_right _ _
  rw [h _ ((Nat.le_of_dvd (Nat.pos_of_ne_zero nz) u).trans hk),zero_mul]

def pairs (B : ℕ) : Finset Pair :=
  (Finset.range (B+1)).biUnion Nat.divisorsAntidiagonal

theorem fiber (B k : ℕ) (hk : k ≤ B) :
    (pairs B).filter (fun p => prod p = k) = Nat.divisorsAntidiagonal k := by
  ext p
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hp,e⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hp
    have u := (Nat.mem_divisorsAntidiagonal.mp hj).1
    rwa [← e,show prod p = j from u]
  · intro hp
    exact ⟨Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (by omega),hp⟩,
      (Nat.mem_divisorsAntidiagonal.mp hp).1⟩

def mix (U : ℕ) (p : Pair) : ℝ :=
  ((tailMu U p.1 * partner U p.2 -
    (truncMu U * truncMu U) p.1 * (zeta : ArithmeticFunction ℤ) p.2 : ℤ) : ℝ)

theorem exactMix (B U k : ℕ) (lo : U < k) (hi : k ≤ B) :
    coeff (pairs B) (mix U) k = (moebius k : ℝ) := by
  unfold coeff
  rw [← Finset.sum_filter, fiber B k hi]
  have z : truncMu U k = 0 := by simp [truncMu,not_le.mpr lo]
  have v := congrArg (fun f : ArithmeticFunction ℤ => f k) (decomposition U)
  change moebius k = (truncMu U k + truncMu U k -
    ((truncMu U * truncMu U) * (zeta : ArithmeticFunction ℤ)) k) +
    (tailMu U * partner U) k at v
  rw [z,zero_add,zero_sub,neg_add_eq_sub] at v
  rw [v, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
    ← Finset.sum_sub_distrib,Int.cast_sum]
  rfl

theorem fullWindows (B U h H : ℕ) (X : ℝ) (hh : h ≤ H)
    (lo : U ≤ ⌊X⌋₊) (hi : ⌊2*X⌋₊ + H ≤ B) :
    represents (pairs B) (mix U) h H X := by
  apply fidelity _ _ _ _ _ hh
  intro s hs k hk _
  obtain ⟨l,u⟩ := Finset.mem_Ioc.mp hk
  exact exactMix _ _ _ (lt_of_le_of_lt (lo.trans (Nat.floor_mono hs.1)) l)
    (u.trans ((Nat.add_le_add_right (Nat.floor_mono hs.2) H).trans hi))
def largeWeight (U : ℕ) (p : Pair) : ℝ := (tailMu U p.1 : ℝ) * (partner U p.2 : ℝ)
def correction (U : ℕ) (p : Pair) : ℝ := mix U p - largeWeight U p

theorem corrected (B U h H : ℕ) (X s : ℝ) (r : ℕ) (hr : r = 1 ∨ r = 5)
    (hh : h ≤ H) (lo : U ≤ ⌊X⌋₊) (hi : ⌊2*X⌋₊ + H ≤ B) (hs : s ∈ Icc X (2*X)) :
    CompareArc.residual h H r s = channel (pairs B) (largeWeight U) (kernel h H s) r +
      channel (pairs B) (correction U) (kernel h H s) r := by
  rw [fullWindows B U h H X hh lo hi s hs r hr]
  unfold channel
  rw [collapse,collapse,collapse,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold correction
  ring

theorem pays (a b c d : ℝ) :
    (a+c)^2+(b+d)^2 ≤ a^2+b^2 ↔ 2*(a*c+b*d) ≤ -(c^2+d^2) := by
  constructor <;> intro e <;> linarith

theorem actualCost (B U h H : ℕ) (X s : ℝ)
    (hh : h ≤ H) (lo : U ≤ ⌊X⌋₊) (hi : ⌊2*X⌋₊ + H ≤ B) (hs : s ∈ Icc X (2*X)) :
    let A := channel (pairs B) (largeWeight U) (kernel h H s)
    let D := channel (pairs B) (correction U) (kernel h H s)
    energy h H s ≤ (A 1)^2+(A 5)^2 ↔
      2*(A 1*D 1+A 5*D 5) ≤ -((D 1)^2+(D 5)^2) := by
  intro A D
  unfold energy
  rw [corrected B U h H X s 1 (Or.inl rfl) hh lo hi hs,
    corrected B U h H X s 5 (Or.inr rfl) hh lo hi hs]
  exact pays (A 1) (A 5) (D 1) (D 5)
end TypeTwo

#print axioms TypeTwo.collapse
#print axioms TypeTwo.multiplicative
#print axioms TypeTwo.split
#print axioms TypeTwo.joint
#print axioms TypeTwo.factor
#print axioms TypeTwo.collision
#print axioms TypeTwo.uniqueProduct
#print axioms TypeTwo.transfer
#print axioms TypeTwo.compare
#print axioms TypeTwo.expand
#print axioms TypeTwo.actual
#print axioms TypeTwo.fidelity
#print axioms TypeTwo.primeGap
#print axioms TypeTwo.partnerTail
#print axioms TypeTwo.decomposition
#print axioms TypeTwo.lowVanish
#print axioms TypeTwo.fiber
#print axioms TypeTwo.exactMix
#print axioms TypeTwo.fullWindows
#print axioms TypeTwo.corrected
#print axioms TypeTwo.pays
#print axioms TypeTwo.actualCost
