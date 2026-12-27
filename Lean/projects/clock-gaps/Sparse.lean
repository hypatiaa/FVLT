import Dyadic
open Finset ArithmeticFunction
namespace ClockGrid
set_option maxHeartbeats 1200000
theorem exceptionPacking (s : Finset Pair) (Y L g : ℕ)
    (A : Finset ℕ) (ha : ∀ p ∈ s, (p.2-p.1)/g ∈ A)
    (hs : ∀ p ∈ s, Short Y L p ∧ common p = g) :
    s.card ≤ Y/g * A.card := by
  let f : Pair → Pair := fun p => (p.1/g, (p.2-p.1)/g)
  have recov (p : Pair) (hp : p ∈ s) :
      (f p).1*g = p.1 ∧ (f p).2*g = p.2-p.1 := by
    have h := (hs p hp).2
    have a : g ∣ p.1 := h ▸ Nat.gcd_dvd_left _ _
    have b : g ∣ p.2 := h ▸ Nat.gcd_dvd_right _ _
    exact ⟨Nat.div_mul_cancel a, Nat.div_mul_cancel (Nat.dvd_sub b a)⟩
  have hcard : s.card ≤ ((Icc 1 (Y/g)) ×ˢ A).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨a,b,c,d⟩ := (hs p hp).1
      obtain ⟨u,v⟩ := recov p hp
      refine mem_product.mpr ⟨mem_Icc.mpr ⟨?_,Nat.div_le_div_right b⟩,
        ha p hp⟩
      · by_contra! h
        rw [show (f p).1 = 0 by omega, zero_mul] at u
        omega
    · intro p hp q hq eq
      obtain ⟨a,b⟩ := recov p hp
      obtain ⟨c,d⟩ := recov q hq
      rw [eq] at a b
      have e := (hs p hp).1.2.2.1
      have i := (hs q hq).1.2.2.1
      exact Prod.ext (by omega) (by omega)
  simpa using hcard


def gap (p : Pair) := (p.2-p.1)/common p
noncomputable def price (G : ℕ) (A : ℕ → Finset ℕ) : ℝ :=
  ∑ g ∈ Icc 1 G, ((A g).card:ℝ)/g

theorem sparse (s : Finset Pair) (Y L G : ℕ) (A : ℕ → Finset ℕ)
    (hs : ∀ p ∈ s, Short Y L p ∧ common p ≤ G ∧ gap p ∈ A (common p)) :
    |∑ p ∈ s, primitive p| ≤ (Y:ℝ)*price G A := by
  have maps : ∀ p ∈ s, common p ∈ Icc 1 G := by
    intro p hp
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ (hs p hp).1.1,(hs p hp).2.1⟩
  refine (abs_sum_le_sum_abs primitive s).trans ?_
  rw [← sum_fiberwise_of_maps_to (g := common) maps, price, mul_sum]
  refine sum_le_sum fun g _ => ?_
  let t := s.filter fun p => common p = g
  have ht := exceptionPacking t Y L g (A g) (by
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    rw [← b]
    exact (hs _ a).2.2) (by
      intro p hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      exact ⟨(hs _ a).1,b⟩)
  have hw (a : ℕ) : |signed a| ≤ 1 := by
    unfold signed
    exact_mod_cast (abs_moebius_le_one (n := a))
  calc
    _ ≤ ∑ _p ∈ t, (1:ℝ) := by
      refine sum_le_sum fun p _ => ?_
      rw [primitive, abs_mul]
      simpa using mul_le_mul (hw (p.1/common p)) (hw (p.2/common p)) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    _ = (t.card:ℝ) := by simp
    _ ≤ (↑(Y/g):ℝ) * (A g).card := by exact_mod_cast ht
    _ ≤ ((Y:ℝ)/g) * (A g).card := mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
    _ = _ := by ring

#print axioms sparse

theorem afterExceptions (A : ℕ → Finset ℕ) (s : Finset ℕ) (b : ℕ → ℕ)
    (Y L G : ℕ) (hG : 0 < G) (hL : G ≤ L)
    (hs : ∀ a ∈ s, 0 < a ∧ a ≤ Y)
    (hb : ∀ a ∈ s, ∀ c ∈ s, b a = b c → c-a ≤ L)
    (sf : ∀ a ∈ s, Squarefree a) :
    |cells s b signed - s.card -
      2 * ∑ p ∈ upper s b with common p ≤ G ∧ gap p ∉ A (common p), primitive p| ≤
      2*((Y:ℝ)*L*(1/G-1/L)) + 2*Y*price G A := by
  let u := (upper s b).filter fun p => common p ≤ G
  let hit := fun p => gap p ∈ A (common p)
  have paid := sparse (u.filter hit) Y L G A (by
    intro p hp
    obtain ⟨v,h⟩ := mem_filter.mp hp
    obtain ⟨z,i⟩ := mem_filter.mp v
    obtain ⟨c,j,k⟩ := mem_filter.mp z
    obtain ⟨d,e⟩ := mem_product.mp c
    exact ⟨⟨(hs _ d).1,(hs _ d).2,j,hb _ d _ e k⟩,i,h⟩)
  have ht := signedReduction s b Y L G hG hL hs hb sf
  have he := sum_filter_add_sum_filter_not u hit primitive
  have eq : (u.filter fun p => ¬ hit p) =
      ((upper s b).filter fun p => common p ≤ G ∧ gap p ∉ A (common p)) := by
    simp [u,hit,filter_filter]
  rw [← eq]
  change |cells s b signed - s.card - 2 * ∑ p ∈ u, primitive p| ≤ _ at ht
  have pa := abs_le.mp paid
  have ta := abs_le.mp ht
  apply abs_le.mpr
  constructor <;> linarith

#print axioms afterExceptions

theorem priceBound (G T : ℕ) (A : ℕ → Finset ℕ)
    (h : ∀ g ∈ Icc 1 G, (A g).card ≤ T) :
    price G A ≤ T * (1 + Real.log G) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log G)
    (Nat.cast_nonneg T))
  rw [price,harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
  refine sum_le_sum fun g hg => ?_
  rw [Rat.cast_inv,Rat.cast_natCast,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h g hg) (by positivity)

theorem sparseGrid (A : ℕ → Finset ℕ) (s : Finset ℕ) (b : ℕ → ℕ)
    (Y L G : ℕ) (hG : 0 < G) (hL : G ≤ L)
    (scale : L ≤ 4*G^2) (cap : ∀ g ∈ Icc 1 G, (A g).card ≤ G)
    (hs : ∀ a ∈ s, 0 < a ∧ a ≤ Y)
    (hb : ∀ a ∈ s, ∀ c ∈ s, b a = b c → c-a ≤ L)
    (sf : ∀ a ∈ s, Squarefree a) :
    |cells s b signed - s.card -
      2 * ∑ p ∈ upper s b with common p ≤ G ∧ gap p ∉ A (common p), primitive p| ≤
      2*Y*G*(5+Real.log G) := by
  refine (afterExceptions A s b Y L G hG hL hs hb sf).trans ?_
  have gp : (0:ℝ) < G := by exact_mod_cast hG
  have lp : (0:ℝ) < L := by exact_mod_cast hG.trans_le hL
  have sc : (L:ℝ)/G ≤ 4*G := by
    rw [div_le_iff₀ gp]
    have sl : (L:ℝ) ≤ 4*(G:ℝ)^2 := by exact_mod_cast scale
    nlinarith
  have p := mul_le_mul_of_nonneg_left (priceBound G G A cap) (by positivity : (0:ℝ) ≤ 2*Y)
  have a := mul_le_mul_of_nonneg_left sc (by positivity : (0:ℝ) ≤ 2*Y)
  have b' : (L:ℝ)*(1/G-1/L) ≤ (L:ℝ)/G := by
    rw [mul_sub, mul_one_div, mul_one_div]
    exact sub_le_self _ (by positivity)
  have c := mul_le_mul_of_nonneg_left b' (by positivity : (0:ℝ) ≤ 2*Y)
  linarith

#print axioms sparseGrid

def bucket (p : Pair) := (common p,gap p)

theorem typicalUpper (A : ℕ → Finset ℕ) (s : Finset ℕ) (b : ℕ → ℕ)
    (Y L G : ℕ) (hG : 0 < G) (hL : G ≤ L)
    (scale : L ≤ 4*G^2) (cap : ∀ g ∈ Icc 1 G, (A g).card ≤ G)
    (hs : ∀ a ∈ s, 0 < a ∧ a ≤ Y)
    (hb : ∀ a ∈ s, ∀ c ∈ s, b a = b c → c-a ≤ L)
    (sf : ∀ a ∈ s, Squarefree a)
    (typ : ∀ g ∈ Icc 1 G, ∀ t ∈ Icc 1 L, t ∉ A g →
      (∑ p ∈ upper s b with bucket p = (g,t), primitive p) ≤ (Y:ℝ)/G/g) :
    cells s b signed ≤ s.card + 2*Y*G*(5+Real.log G) +
      2*((Y:ℝ)/G*L)*(1+Real.log G) := by
  let r := (upper s b).filter fun p => common p ≤ G ∧ gap p ∉ A (common p)
  have maps : ∀ p ∈ r, bucket p ∈ Icc 1 G ×ˢ Icc 1 L := by
    intro p hp
    obtain ⟨a,u,_⟩ := mem_filter.mp hp
    obtain ⟨c,i,j⟩ := mem_filter.mp a
    obtain ⟨d,e⟩ := mem_product.mp c
    have pos : 0 < common p := Nat.gcd_pos_of_pos_left _ (hs _ d).1
    have dv : common p ∣ p.2-p.1 :=
      Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨pos,u⟩,mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt i) dv) pos,
        (Nat.div_le_self _ _).trans (hb _ d _ e j)⟩⟩
  have bound : (∑ p ∈ r, primitive p) ≤ (Y:ℝ)/G*L*(1+Real.log G) := by
    rw [← sum_fiberwise_of_maps_to (g := bucket) maps, sum_product]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log G)
      (by positivity : (0:ℝ) ≤ (Y:ℝ)/G*L))
    rw [harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
    refine sum_le_sum fun g hg => ?_
    rw [Rat.cast_inv,Rat.cast_natCast]
    calc
      _ ≤ ∑ _t ∈ Icc 1 L, (Y:ℝ)/G/g := by
        refine sum_le_sum fun t ht => ?_
        by_cases h : t ∈ A g
        · have emp : r.filter (fun p => bucket p = (g,t)) = ∅ := by
            ext p
            simp only [r,mem_filter,bucket,Prod.mk.injEq,notMem_empty,iff_false]
            rintro ⟨⟨_,_,n⟩,a,b'⟩
            exact n (by rw [a,b']; exact h)
          rw [emp,sum_empty]
          positivity
        · have eq : r.filter (fun p => bucket p = (g,t)) =
              (upper s b).filter (fun p => bucket p = (g,t)) := by
            ext p
            simp only [r,mem_filter,bucket,Prod.mk.injEq]
            exact ⟨fun x => ⟨x.1.1,x.2⟩,fun ⟨a,c,d⟩ =>
              ⟨⟨a,by rw [c]; exact (mem_Icc.mp hg).2,by rw [c,d]; exact h⟩,c,d⟩⟩
          rw [eq]
          exact typ g hg t ht h
      _ = _ := by simp; ring
  have z := (abs_le.mp (sparseGrid A s b Y L G hG hL scale cap hs hb sf)).2
  unfold r at bound
  linarith
#print axioms typicalUpper
end ClockGrid
