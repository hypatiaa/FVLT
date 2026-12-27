import Sparse
open Finset
namespace ClockGrid
set_option maxHeartbeats 1000000

theorem noThree (y a b c : ℕ) (hy : 8 < y) (ha : a ≤ 2*y)
    (hb : b ≤ 2*y) (hc : c ≤ 2*y) : a*b*c < y^4 := by
  calc
    _ ≤ 2*y*(2*y)*(2*y) := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = 8*y^3 := by ring
    _ < y*y^3 := Nat.mul_lt_mul_of_pos_right hy (pow_pos (by omega) _)
    _ = _ := by ring

theorem exactLayer (s : Finset ℕ) (g L t : ℕ) (hg : 0 < g)
    (sf : ∀ a ∈ s, Squarefree a) :
    (∑ p ∈ upper s (fun a => a/L) with bucket p = (g,t), signed p.1 * signed p.2) =
    ∑ q ∈ upper (s.image (fun a => a/g) |>.filter (fun u => g*u ∈ s))
       (fun u => g*u/L) with common q = 1 ∧ q.2-q.1 = t, signed q.1 * signed q.2 := by
  symm
  let f : Pair → Pair := fun q => (g*q.1,g*q.2)
  apply sum_bij (fun q _ => f q)
  · intro q hq
    simp only [upper,mem_filter,mem_product] at hq
    obtain ⟨⟨⟨⟨_,a⟩,⟨_,b⟩⟩,c,d⟩,e,i⟩ := hq
    simp only [upper,mem_filter,mem_product,bucket,gap,common,f,Prod.mk.injEq,
      Nat.gcd_mul_left, show q.1.gcd q.2 = 1 from e, mul_one, ← Nat.mul_sub,
      Nat.mul_div_cancel_left _ hg]
    exact ⟨⟨⟨a,b⟩,Nat.mul_lt_mul_of_pos_left c hg,d⟩,trivial,i⟩
  · intro p _ q _ eq
    simp only [f,Prod.mk.injEq] at eq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hg eq.1) (Nat.eq_of_mul_eq_mul_left hg eq.2)
  · intro p hp
    simp only [upper,mem_filter,mem_product,bucket,Prod.mk.injEq] at hp
    obtain ⟨⟨⟨a,b⟩,c,d⟩,e,i⟩ := hp
    have u : g*(p.1/g) = p.1 := Nat.mul_div_cancel' (e ▸ Nat.gcd_dvd_left _ _)
    have v : g*(p.2/g) = p.2 := Nat.mul_div_cancel' (e ▸ Nat.gcd_dvd_right _ _)
    refine ⟨(p.1/g,p.2/g),?_,Prod.ext u v⟩
    simp only [upper,mem_filter,mem_product,common,u,v]
    have k := (strip (sf _ a) (sf _ b)).1
    unfold gap at i
    rw [e] at i
    unfold common at e
    rw [e] at k
    refine ⟨⟨⟨⟨mem_image_of_mem _ a,a⟩,⟨mem_image_of_mem _ b,b⟩⟩,?_,d⟩,k,?_⟩
    · exact lt_of_mul_lt_mul_left (by rwa [u,v]) (Nat.zero_le g)
    · rw [← i,← Nat.mul_div_cancel_left (p.2/g-p.1/g) hg, Nat.mul_sub,v,u]
  · intro q hq
    simp only [upper,mem_filter,mem_product] at hq
    obtain ⟨⟨⟨⟨_,a⟩,⟨_,b⟩⟩,_,_⟩,e,_⟩ := hq
    have k := (strip (sf _ a) (sf _ b)).2
    rw [Nat.gcd_mul_left,show q.1.gcd q.2 = 1 from e,mul_one,
      Nat.mul_div_cancel_left _ hg,Nat.mul_div_cancel_left _ hg] at k
    unfold signed
    simp only [f]
    exact_mod_cast k.symm
#print axioms exactLayer

theorem automatic (s : Finset ℕ) (L G g : ℕ) (_hg : 0 < g) (hL : 0 < L)
    (odd : ∀ a ∈ s, a % 2 = 1) (wide : L ≤ 2*g*(G+1)) (T : Finset ℕ)
    (hit : ∀ t ∈ T, ∃ p ∈ upper s (fun a => a/L), bucket p = (g,t)) :
    T.card ≤ G := by
  have limits (t : ℕ) (ht : t ∈ T) : 0 < t ∧ t%2 = 0 ∧ t/2 ≤ G := by
    obtain ⟨p,hp,eq⟩ := hit t ht
    simp only [upper,mem_filter,mem_product] at hp
    obtain ⟨⟨a,b⟩,c,d⟩ := hp
    simp only [bucket,Prod.mk.injEq,gap] at eq
    obtain ⟨e,i⟩ := eq
    rw [e] at i
    have du : g ∣ p.1 := e ▸ Nat.gcd_dvd_left _ _
    have dv : g ∣ p.2 := e ▸ Nat.gcd_dvd_right _ _
    have z : g*t = p.2-p.1 := by rw [← i,Nat.mul_div_cancel' (Nat.dvd_sub dv du)]
    have o := odd _ a
    have r := odd _ b
    have og : g%2 = 1 := by
      obtain ⟨m,hm⟩ := du
      rw [hm,Nat.mul_mod] at o
      by_cases h : g%2 = 0
      · simp [h] at o
      · omega
    have even : (g*t)%2 = 0 := by omega
    rw [Nat.mul_mod,og,one_mul,Nat.mod_mod] at even
    have l := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self (p.2/L))
    rw [← d,Nat.succ_mul] at l
    have x := Nat.div_mul_le_self p.1 L
    have y : g*t < g*(2*(G+1)) := by
      rw [show g*(2*(G+1)) = 2*g*(G+1) by ring]; omega
    have lt := lt_of_mul_lt_mul_left y (Nat.zero_le g)
    exact ⟨Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at z; omega),even,by omega⟩
  have bound : T.card ≤ (Icc 1 G).card := by
    apply card_le_card_of_injOn (fun t => t/2)
    · intro t ht
      obtain ⟨a,b,c⟩ := limits t ht
      exact mem_Icc.mpr ⟨by dsimp; omega,c⟩
    · intro a ha b hb eq
      have x := (limits a ha).2.1
      have y := (limits b hb).2.1
      dsimp at eq
      omega
  simpa using bound
#print axioms automatic
#print axioms noThree

theorem residualFilter (g u : ℕ) (sg : Squarefree g) (cg : Nat.Coprime g 6) :
    (Squarefree (g*u) ∧ Nat.Coprime (g*u) 6) ↔
    (Squarefree u ∧ Nat.Coprime u (6*g)) := by
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨a,_,b⟩
    exact ⟨a.squarefree_of_dvd (dvd_mul_left _ _),b,(Nat.coprime_of_squarefree_mul a).symm⟩
  · rintro ⟨a,b,c⟩
    exact ⟨(Nat.squarefree_mul c.symm).mpr ⟨sg,a⟩,cg,b⟩
#print axioms residualFilter
end ClockGrid
