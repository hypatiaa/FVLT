import PartnerBand
open TypeTwo PartnerBand
noncomputable section
namespace ScaleSplit

def cut (U R i : ℕ) := min (2^i*U) R

theorem edge (U R i : ℕ) (h : U ≤ R) :
    U ≤ cut U R i ∧ cut U R i ≤ R ∧ cut U R i ≤ cut U R (i+1) ∧
    cut U R (i+1) ≤ 2*cut U R i := by
  have e : U ≤ 2^i*U := Nat.le_mul_of_pos_left _ (by positivity)
  unfold cut
  rw [show 2^(i+1)*U = 2*(2^i*U) by ring]
  omega

def part (a b d : ℕ) : ℝ := if a < d ∧ d ≤ b then 1 else 0

theorem glue (a b c d : ℕ) (ab : a ≤ b) (bc : b ≤ c) :
    part a b d + part b c d = part a c d := by
  unfold part
  split_ifs <;> first | omega | norm_num

def piece (U R J i d : ℕ) :=
  if i = J then part R (2*R) d else part (cut U R i) (cut U R (i+1)) d

theorem telescope (U R J d : ℕ) (h : U ≤ R) :
    (∑ i ∈ Finset.range J, part (cut U R i) (cut U R (i+1)) d) =
    part U (cut U R J) d := by
  induction J with
  | zero => simp [cut,min_eq_left h,part]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih]
    exact glue _ _ _ _ (edge U R k h).1 (edge U R k h).2.2.1

theorem count (U R J d : ℕ) (h : U ≤ R) (cap : R ≤ 2^J*U) :
    (∑ i ∈ Finset.range (J+1), piece U R J i d) = part U (2*R) d := by
  rw [Finset.sum_range_succ]
  have s : (∑ i ∈ Finset.range J, piece U R J i d) = part U R d := by
    conv => rhs; rw [← show cut U R J = R from min_eq_right cap]
    rw [← telescope U R J d h]
    exact Finset.sum_congr rfl fun i hi => ite_eq_right (ne_of_lt (Finset.mem_range.mp hi))
  rw [s,show piece U R J J d = part R (2*R) d by simp [piece]]
  exact glue _ _ _ _ h (by omega)

theorem reach (R d q : ℕ) (h : d*q ≤ 4*R^2) (hd : 2*R < d) :
    q ≤ 2*R := by
  by_contra! hq
  have z := Nat.mul_lt_mul_of_lt_of_lt hd hq
  rw [show 2*R*(2*R) = 4*R^2 by ring] at z
  omega

theorem radius (X : ℕ) (hx : 100 ≤ X) : 3*X ≤ 4*Nat.sqrt X ^ 2 := by
  have s := Nat.lt_succ_sqrt X
  have t : 10 ≤ Nat.sqrt X := Nat.le_sqrt.mpr hx
  nlinarith

def ticket (U R J i : ℕ) (swap : Bool) (p : Pair) : ℝ :=
  if swap then (if 2*R < p.1 then piece U R J i p.2 else 0)
  else piece U R J i p.1

theorem once (U R J : ℕ) (p : Pair) (h : U ≤ R) (cap : R ≤ 2^J*U)
    (hp : prod p ≤ 4*R^2) (nz : largeWeight U p ≠ 0) :
    (∑ i ∈ Finset.range (J+1), ticket U R J i false p) +
    (∑ i ∈ Finset.range (J+1), ticket U R J i true p) = 1 := by
  have a : U < p.1 := by
    by_contra! e
    exact nz (by simp [largeWeight,(lowVanish U _ e).1])
  have b : U < p.2 := by
    by_contra! e
    exact nz (by simp [largeWeight,(lowVanish U _ e).2])
  by_cases g : 2*R < p.1
  · have l := reach R p.1 p.2 hp g
    simp [ticket,g,count U R J _ h cap,part,a,b,l,not_le.mpr g]
  · simp [ticket,g,count U R J _ h cap,part,a,le_of_not_gt g]

theorem admissible (U R J i : ℕ) (h : U ≤ R) :
    ∃ M b : ℕ, U ≤ M ∧ M ≤ R ∧ M ≤ b ∧ b ≤ 2*M ∧ piece U R J i = part M b := by
  by_cases e : i = J
  · exact ⟨R,2*R,h,le_rfl,by omega,le_rfl,by funext; simp [piece,e]⟩
  · obtain ⟨a,b,c,d⟩ := edge U R i h
    exact ⟨_,_,a,b,c,d,by funext; simp [piece,e]⟩

theorem companion (X M d q : ℕ) (m : M < d) (u : d ≤ 2*M)
    (lo : X < d*q) (hi : d*q ≤ 3*X) :
    X < 3*M*q ∧ M*q ≤ 3*X := by
  exact ⟨lo.trans_le (Nat.mul_le_mul_right q (by omega)),
    (Nat.mul_le_mul_right q m.le).trans hi⟩

def readBlock (P : Finset Pair) (U R J : ℕ) (F : ℕ → ℝ) (odd sw : Bool) (i : ℕ) :=
  twist P (fun p => ticket U R J i sw p * largeWeight U p) F odd

theorem rebuild (P : Finset Pair) (X U R J : ℕ) (F : ℕ → ℝ) (odd : Bool)
    (h : U ≤ R) (cap : R ≤ 2^J*U) (size : 3*X ≤ 4*R^2)
    (supp : ∀ k, 3*X < k → F k = 0) :
    twist P (largeWeight U) F odd =
    ∑ i ∈ Finset.range (J+1), (readBlock P U R J F odd false i +
      readBlock P U R J F odd true i) := by
  unfold readBlock twist
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := Finset.range (J+1)),
    Finset.sum_comm (s := Finset.range (J+1)),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases z : largeWeight U p = 0
  · simp [z]
  by_cases l : prod p ≤ 3*X
  · simp only [← Finset.sum_mul,← add_mul,once U R J p h cap (l.trans size) z,one_mul]
  · simp [supp _ (lt_of_not_ge l)]

theorem energy (J : ℕ) (a b : ℕ → ℝ) :
    (∑ i ∈ Finset.range (J+1), (a i + b i))^2 ≤
      2*((J:ℝ)+1)*∑ i ∈ Finset.range (J+1), (a i^2+b i^2) := by
  have c := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (J+1))
    (fun _ => (1:ℝ)) (fun i => a i + b i)
  simp at c
  have e : (∑ i ∈ Finset.range (J+1), (a i + b i)^2) ≤
      2*∑ i ∈ Finset.range (J+1), (a i^2+b i^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i-b i)]
  exact c.trans ((mul_le_mul_of_nonneg_left e (by positivity)).trans_eq (by ring))

def clip (f : ArithmeticFunction ℤ) (l r : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun d => if l < d ∧ d ≤ r then f d else 0, by simp⟩

theorem clipped (f : ArithmeticFunction ℤ) (l r a b : ℕ) (odd : Bool) (t : ℝ) :
    poly (clip f l r) odd t a b = poly f odd t (max a l) (min b r) := by
  have seteq : Finset.Ioc (max a l) (min b r) =
      (Finset.Ioc a b).filter (fun d => l < d ∧ d ≤ r) := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_Ioc]
    omega
  unfold poly
  rw [seteq,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  change ((if l < d ∧ d ≤ r then f d else 0 : ℤ) : ℂ) * _ = _
  split <;> simp

theorem inheritBand (U B J : ℕ) (L V T : ℝ) (hv : 0 ≤ V) (hl : 1 ≤ L)
    (hj : (J:ℝ) ≤ L) (hf : 1+Real.log (B/(U+1) : ℕ) ≤ L)
    (cap : B ≤ 2^J*U) (src : ∀ t : ℝ, |t| ≤ T → Source U B t V)
    (odd : Bool) (t : ℝ) (ht : |t| ≤ T) (a b l r : ℕ) (hb : b ≤ B) :
    ‖poly (clip (tailMu U) l r) odd t a b‖ ≤ 2*L^2*V ∧
    ‖poly (clip (partner U) l r) odd t a b‖ ≤ 2*L^2*V := by
  rw [clipped,clipped]
  exact band U B J L V T hv hl hj hf cap src odd t ht _ _ ((min_le_left b r).trans hb)

theorem combined (P : Finset Pair) (X U J : ℕ) (F : ℕ → ℝ) (odd : Bool)
    (hx : 100 ≤ X) (h : U ≤ Nat.sqrt X) (cap : Nat.sqrt X ≤ 2^J*U)
    (supp : ∀ k, 3*X < k → F k = 0) :
    (twist P (largeWeight U) F odd)^2 ≤
      2*((J:ℝ)+1)*∑ i ∈ Finset.range (J+1),
        ((readBlock P U (Nat.sqrt X) J F odd false i)^2 +
         (readBlock P U (Nat.sqrt X) J F odd true i)^2) := by
  rw [rebuild P X U _ J F odd h cap (radius X hx) supp]
  exact energy J _ _

end ScaleSplit
#print axioms ScaleSplit.clipped
#print axioms ScaleSplit.inheritBand
#print axioms ScaleSplit.combined
#print axioms ScaleSplit.admissible
#print axioms ScaleSplit.companion
#print axioms ScaleSplit.rebuild
#print axioms ScaleSplit.energy
#print axioms ScaleSplit.edge
#print axioms ScaleSplit.glue
#print axioms ScaleSplit.telescope
#print axioms ScaleSplit.count
#print axioms ScaleSplit.reach
#print axioms ScaleSplit.radius
#print axioms ScaleSplit.once
