import Displacement23
open Finset
namespace Disp23
def box (X H d : ℕ) := (Icc 1 (X/d)) ×ˢ (Icc 1 (2*H/d))
def large (X H T : ℕ) :=
  ((Icc 1 X) ×ˢ (Ico H (2*H))).filter fun z => T < Nat.gcd z.1 z.2
theorem cover (X H T : ℕ) :
    large X H T ⊆ (Ioc T (2*H)).biUnion (fun d =>
      (box X H d).image fun z => (d*z.1,d*z.2)) := by
  rintro ⟨n,r⟩ hz
  simp only [large,mem_filter,mem_product,mem_Icc,mem_Ico] at hz
  obtain ⟨⟨⟨hn,hx⟩,⟨hr,hu⟩⟩,ht⟩ := hz
  let d := n.gcd r
  have hd : 0 < d := by unfold d;omega
  have ha : d*(n/d)=n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n r)
  have hb : d*(r/d)=r := Nat.mul_div_cancel' (Nat.gcd_dvd_right n r)
  have hrp : 0 < r := by omega
  have he : d ≤ r := Nat.le_of_dvd hrp (Nat.gcd_dvd_right n r)
  refine mem_biUnion.mpr ⟨d,mem_Ioc.mpr ⟨ht,by omega⟩,mem_image.mpr ⟨(n/d,r/d),?_,by simp [ha,hb]⟩⟩
  simp only [box,mem_product,mem_Icc]
  exact ⟨⟨Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n r)) hd,Nat.div_le_div_right hx⟩,
    ⟨Nat.div_pos he hd,Nat.div_le_div_right hu.le⟩⟩
theorem telescoping (T b : ℕ) (ht : 0 < T) (h : T ≤ b) :
    ∑ d ∈ Ioc T b, 1/(d:ℝ)^2 ≤ 1/(T:ℝ)-1/(b:ℝ) := by
  induction b,h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have eq : Ioc T (b+1) = insert (b+1) (Ioc T b) := by ext; simp;omega
    rw [eq,sum_insert (by simp)]
    push_cast
    have hp : (0:ℝ) < b := by exact_mod_cast (ht.trans_le hb)
    have u : 1/((b:ℝ)+1)^2 ≤ 1/(b:ℝ)-1/((b:ℝ)+1) := by
      field_simp; nlinarith
    linarith
theorem largeCap (X H T : ℕ) (ht : 0 < T) :
    ((large X H T).card:ℝ) ≤ (X:ℝ)*(2*H)/T := by
  have a := (card_le_card (cover X H T)).trans card_biUnion_le
  have b : (∑ d ∈ Ioc T (2*H), 1/(d:ℝ)^2) ≤ 1/(T:ℝ) := by
    by_cases h : T ≤ 2*H
    · exact (telescoping T _ ht h).trans (sub_le_self _ (by positivity))
    · rw [Ioc_eq_empty_of_le (by omega : 2*H ≤ T),sum_empty];positivity
  refine (Nat.cast_le.mpr a).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ d ∈ Ioc T (2*H), (X:ℝ)*(2*H)*(1/(d:ℝ)^2) := by
      apply sum_le_sum
      intro d hd
      have hp : 0 < d := ht.trans (mem_Ioc.mp hd).1
      refine (Nat.cast_le.mpr card_image_le).trans ?_
      simp only [box,card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul]
      have key (m : ℕ) : ((m/d:ℕ):ℝ) ≤ (m:ℝ)/d := by
        apply (le_div_iff₀ (by positivity : (0:ℝ)<d)).mpr
        exact_mod_cast Nat.div_mul_le_self m d
      apply (mul_le_mul (key X) (key (2*H)) (by positivity) (by positivity)).trans
      push_cast; exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left b (show 0 ≤ (X:ℝ)*(2*H) by positivity)
#print axioms cover
#print axioms telescoping
#print axioms largeCap
end Disp23
