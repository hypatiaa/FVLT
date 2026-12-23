import WindCap
open Finset
namespace WindCap
noncomputable section
def active (h : ℕ) := (Icc 1 h).filter fun e => Squarefree e ∧ Nat.Coprime e 6
def orient (e : ℕ) : ℝ := (-1:ℝ)^e.primeFactors.card
def M (h : ℕ) := ∑ e ∈ active h, orient e
def strip (x : ℕ) := (active (ht x)).filter fun d => 2 ≤ d ∧ 2*x < d*d
def R (x d : ℕ) := ∑ e ∈ slow x (supp x) d, vec x d e
theorem stripRow (x d : ℕ) (hd : d ∈ strip x) :
    ‖R x d‖^2 = (M (ht x) - M d)^2 := by
  obtain ⟨da,dd,dx⟩ := mem_filter.mp hd
  obtain ⟨di,ds,dc⟩ := mem_filter.mp da
  have hh : ht x * ht x ≤ 3*x := Nat.sqrt_le _
  have hh' : ht x ≤ d*d := by
    by_contra bad
    have w := Nat.mul_le_mul (show 2 ≤ ht x by nlinarith) (show d*d ≤ ht x by omega)
    omega
  have cl (e : ℕ) (de : d < e) (eh : e ≤ ht x) :=
    lowerZone x d e (ht x) dx de eh hh (by omega)
  have same : slow x (supp x) d = active (ht x) \ active d := by
    ext e
    simp only [slow,supp,active,mem_filter,mem_Icc,mem_sdiff]
    constructor
    · rintro ⟨⟨i,_,_,s,c,g,_⟩,_⟩
      exact ⟨⟨i,s,c⟩, fun z => (not_le.mpr g) z.1.2⟩
    · rintro ⟨⟨i,s,c⟩,ne⟩
      have de : d < e := lt_of_not_ge (fun le => ne ⟨⟨i.1,le⟩,s,c⟩)
      exact ⟨⟨i,ds,dc,s,c,de,lt_of_le_of_lt hh' (Nat.mul_lt_mul_of_pos_left de (by omega))⟩,
        (cl e de i.2).2.2⟩
  have sub : active d ⊆ active (ht x) := by
    intro e he
    obtain ⟨i,h⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp i).1,(mem_Icc.mp i).2.trans (mem_Icc.mp di).2⟩,h⟩
  let u : EuclideanSpace ℝ (Fin 36) := EuclideanSpace.single (idx 2) (orient d)
  have hu : ‖u‖ = 1 := by simp [u,orient,norm_pow]
  have e1 : R x d = (M (ht x) - M d) • u := by
    unfold R M
    rw [← sum_sdiff_eq_sub sub,← same,Finset.sum_smul]
    apply sum_congr rfl
    intro e he
    obtain ⟨i,_,_,_,_,de,_⟩ := mem_filter.mp (mem_filter.mp he).1
    unfold vec
    rw [(cl e de (mem_Icc.mp i).2).1]
    simp [u,orient,pow_add,mul_comm, PiLp.ext_iff]
  rw [e1,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs]
def mass (s : Finset ℕ) (x : ℕ) := ∑ d ∈ s, (M (ht x) - M d)^2
theorem controlled (s : Finset ℕ) (x : ℕ) (hs : s ⊆ strip x) :
    mass s x ≤ ASlow x := by
  have sub : s ⊆ Icc 1 (ht x) := fun _ h => (mem_filter.mp (mem_filter.mp (hs h)).1).1
  calc
    mass s x = ∑ d ∈ s, ‖R x d‖^2 := sum_congr rfl (fun _ hd => (stripRow _ _ (hs hd)).symm)
    _ ≤ ASlow x := sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
theorem overlap (x y : ℕ) :
    ((strip x ∩ strip y).card : ℝ) * (M (ht y) - M (ht x))^2 ≤ 2*(ASlow x + ASlow y) := by
  let s := strip x ∩ strip y
  have h : (s.card : ℝ) * (M (ht y) - M (ht x))^2 ≤ 2*(mass s x + mass s y) := by
    unfold mass
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact
      (sum_le_sum (s:=s) (f:=fun _ => (M (ht y) - M (ht x))^2)
        (g:=fun d => 2*((M (ht x) - M d)^2 + (M (ht y) - M d)^2))
        (fun d _ => by nlinarith [sq_nonneg (M (ht y)+M (ht x)-2*M d)]))
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (controlled s x inter_subset_left) (controlled s y inter_subset_right)) (by norm_num))
#print axioms stripRow
#print axioms overlap
end
end WindCap
