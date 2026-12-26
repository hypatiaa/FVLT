import Loss38
open Finset
namespace PrimitiveAtlas

def exits (a b q X : ℕ) := (live X).filter fun n =>
  n.Coprime q ∧ a ∣ n ∧ ¬ b ∣ n ∧ X < b*(n/a)

lemma bucket {b k : ℕ} (hb : 0 < b) (_hk : 0 < k) (s : Finset ℕ)
    (lo : b*k ≤ 25*s.card) (hi : ∀ m ∈ s, m ≤ 12*(b*k)) :
    ∃ i ≤ 12*b, k ≤ 325*(s.filter fun m => m/k = i).card := by
  let f := fun i => s.filter fun m => m/k = i
  let r := range (12*b+1)
  have sub : s ⊆ r.biUnion f := by
    intro m hm
    have h : m/k ≤ 12*b := by
      apply Nat.div_le_of_le_mul
      nlinarith [hi m hm]
    exact mem_biUnion.mpr ⟨m/k,mem_range.mpr (by omega),mem_filter.mpr ⟨hm,rfl⟩⟩
  obtain ⟨i,h,e⟩ := exists_max_image r (fun i => (f i).card) (by simp [r])
  refine ⟨i,by unfold r at h;rw [mem_range] at h;omega,?_⟩
  have u := (card_le_card sub).trans card_biUnion_le
  have v : s.card ≤ 13*b*(f i).card := by
    apply le_trans u
    apply le_trans (sum_le_sum e)
    simp only [sum_const,smul_eq_mul,r,card_range]
    exact Nat.mul_le_mul_right _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ hb
  change b*k ≤ b*(325*(f i).card)
  nlinarith

theorem boundary {a b q : ℕ} (pa : a.Prime) (pb : b.Prime) (pq : q.Prime)
    (ha : 150 ≤ a) (hab : a < b) (hq : 150 ≤ q) (hne : a ≠ q)
    (k : ℕ) (hk : 0 < k) :
    ∃ X ≥ k, X ≤ 4225*a*b*(exits a b q X).card := by
  let s := mates a b (b*k) \ mults q (b*k)
  have lo : b*k ≤ 25*s.card := by
    have h : (mates a b (b*k)).card ≤ s.card + (mults q (b*k)).card := by
      apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro m hm
      simp only [s,mem_union,mem_sdiff,hm]
      tauto
    have := stock ha (ha.trans hab.le) (b*k)
    have := multBound hq (b*k)
    omega
  have hi : ∀ m ∈ s, m ≤ 12*(b*k) := by
    intro m hm
    simp only [s,mates,live,band,mem_sdiff,mem_filter,mem_Ioc] at hm
    exact hm.1.1.1.1.2
  obtain ⟨i,hi',hc⟩ := bucket pb.pos hk s lo hi
  let X := a*((i+1)*k)
  have ax : 0 < a := pa.pos
  refine ⟨X,by unfold X; nlinarith [Nat.le_mul_of_pos_left k (Nat.succ_pos i),
    Nat.le_mul_of_pos_left ((i+1)*k) ax],?_⟩
  let t := s.filter fun m => m/k = i
  have sub : t.image (fun m => a*m) ⊆ exits a b q X := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨hs,he⟩ := mem_filter.mp hm
    have u := hi m hs
    simp only [s,mates,live,band,mem_sdiff,mem_filter,mem_Ioc,mem_union] at hs
    obtain ⟨⟨⟨⟨⟨l,_⟩,c⟩,sf⟩,no⟩,nq⟩ := hs
    have big : a*k < m := by have := Nat.mul_le_mul_right k hab.le;omega
    have pos : 0 < m := by omega
    have ca := avoid pa pos u (fun h => no (Or.inl (Or.inr h)))
    have cb := avoid pb pos u (fun h => no (Or.inr h))
    have cq := avoid pq pos u nq
    have lm : i*k ≤ m := (Nat.le_div_iff_mul_le hk).mp he.ge
    have um : m < (i+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (by omega)
    have top : X ≤ a*m+a*k := by unfold X;nlinarith [Nat.mul_le_mul_left a lm]
    have left : X < 2*(a*m) := by nlinarith [Nat.le_mul_of_pos_left m ax]
    have right : X < b*m := by nlinarith [Nat.mul_le_mul_right m hab]
    have ca6 := pa.coprime_iff_not_dvd.mpr (show ¬a ∣ 6 from
      fun hd => by have := Nat.le_of_dvd (by decide : 0 < 6) hd;omega)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨by omega,Nat.mul_le_mul_left a um.le⟩,ca6.mul_left c⟩,
      (Nat.squarefree_mul ca).mpr ⟨pa.squarefree,sf⟩⟩,
      ((Nat.coprime_primes pa pq).mpr hne).mul_left cq.symm,dvd_mul_right _ _,
      pb.coprime_iff_not_dvd.mp (((Nat.coprime_primes pb pa).mpr hab.ne').mul_right cb),?_⟩
    rwa [Nat.mul_div_cancel_left _ ax]
  have inj : Function.Injective (fun m => a*m) := fun _ _ e => Nat.eq_of_mul_eq_mul_left ax e
  have h := card_le_card sub
  rw [card_image_of_injective _ inj] at h
  have bound : k ≤ 325*(exits a b q X).card := hc.trans (Nat.mul_le_mul_left _ h)
  calc
    X ≤ a*((13*b)*(325*(exits a b q X).card)) :=
      Nat.mul_le_mul_left a (Nat.mul_le_mul (by omega) bound)
    _ = _ := by ring
#print axioms boundary
end PrimitiveAtlas
