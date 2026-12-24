import Five
open Finset
namespace WindCap
noncomputable section
set_option maxHeartbeats 1400000
theorem rowUnit (x e n j : ℕ) (h : n ∈ layer x e j) : e.Coprime 6 := by
  obtain ⟨b,hb,_⟩ := mem_image.mp ((layers x e n j).mp h).1
  exact (mem_filter.mp (mem_filter.mp hb).1).2.2.1

theorem isolatedPrime (x p e n : ℕ) (hp : p.Prime) (big : ht x < 5*p)
    (row : e ∈ Icc 1 (ht x)) (donor : n ∈ layer x e 4)
    (share : 1 < Nat.gcd p e) : e = p := by
  have dv : p ∣ e := by
    have q := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p e)
    have z := Nat.gcd_dvd_right p e
    rwa [q.resolve_left (by omega)] at z
  have c := rowUnit x e n 4 donor
  obtain ⟨k,rfl⟩ := dv
  have ck := c.of_dvd_left (dvd_mul_left k p)
  have bound := mem_Icc.mp row
  have small : k < 5 := Nat.lt_of_mul_lt_mul_left (a:=p) (by nlinarith)
  have one : k = 1 := by
    interval_cases k <;> first | rfl | exact absurd ck (by decide)
  simp [one]

def classStock (x j m r t : ℕ) :=
  ∑ d ∈ Icc 1 t, if d%m = r then (layer x d j).card^2 else 0

def funded (x j m : ℕ) :=
  ∀ r < m, ∀ t ≤ ht x, 4^(j-4)*classStock x j m r t ≤ classStock x 4 m r t

theorem collectStock (x j m t : ℕ) (hm : 0 < m) :
    ∑ r ∈ range m, classStock x j m r t = stock x j t := by
  unfold classStock stock
  rw [sum_comm]
  exact sum_congr rfl fun d _ => by simp [Nat.mod_lt d hm]

theorem residuePay (x j m : ℕ) (hm : 0 < m) (h : funded x j m) :
    BaseCharge x j := by
  rw [baseCriterion,← collectStock x j m _ hm,← collectStock x 4 m _ hm,mul_sum]
  exact sum_le_sum fun r hr => h r (mem_range.mp hr) _ le_rfl

theorem residueAll (m : ℕ) (hm : 0 < m)
    (h : ∀ x : ℕ, 0 < x → ∀ j, 5 ≤ j → j < depth x → funded x j m) : U A := by
  apply baseSuffices
  intro x hx j hj hd
  by_cases e : j = 4
  · simp [e,baseCriterion]
  exact residuePay x j m hm (h x hx j (by omega) hd)
#print axioms isolatedPrime
#print axioms residuePay
#print axioms residueAll

-- Slots ordered by row within a residue. Every heavy rank takes a block
-- of distinct base ranks in the same residue, available by the same prefix.
def fitsClass (x j m r : ℕ) :=
  ∃ f : Fin (classStock x j m r (ht x)) × Fin (4^(j-4)) →
        Fin (classStock x 4 m r (ht x)),
  Function.Injective f ∧ ∀ t ≤ ht x, ∀ p,
    p.1.val < classStock x j m r t → (f p).val < classStock x 4 m r t

theorem classTransport (x j m r : ℕ) (hr : r < m) (h : funded x j m) :
    fitsClass x j m r := by
  let w : ℕ := 4^(j-4)
  have bound (a b n : ℕ) (ha : a < classStock x j m r n) (hb : b < w)
      (hn : n ≤ ht x) : w*a+b < classStock x 4 m r n := by
    calc
      _ < w*(a+1) := by rw [mul_add,mul_one];omega
      _ ≤ _ := (Nat.mul_le_mul_left w ha).trans (h r hr n hn)
  refine ⟨fun p => ⟨w*p.1.val+p.2.val,bound _ _ _ p.1.isLt p.2.isLt le_rfl⟩,?_,?_⟩
  · intro p q e
    have z : w*p.1.val+p.2.val = w*q.1.val+q.2.val := congrArg Fin.val e
    have lt (a b c : ℕ) (hab : a < b) (hc : c < w) : w*a+c < w*b := by
      have t := Nat.mul_le_mul_left w hab
      rw [Nat.succ_eq_add_one,mul_add,mul_one] at t
      omega
    have t : p.1.val = q.1.val := by
      rcases lt_trichotomy p.1.val q.1.val with l|l|l
      · have v := lt _ _ _ l p.2.isLt
        omega
      · exact l
      · have v := lt _ _ _ l q.2.isLt
        omega
    rw [t] at z
    exact Prod.ext (Fin.ext t) (Fin.ext (Nat.add_left_cancel z))
  · intro t ht' p hp
    exact bound _ _ _ hp p.2.isLt ht'

theorem primeExample : Nat.Prime 8369 ∧ 40111 < 5*8369 := by norm_num

#print axioms classTransport
#print axioms primeExample
end
end WindCap

namespace WindCap
theorem prefixNecessary (x j m r : ℕ) (hf : fitsClass x j m r) (t : ℕ) (ht' : t ≤ ht x) :
    4^(j-4)*classStock x j m r t ≤ classStock x 4 m r t := by
  obtain ⟨f,inj,h⟩ := hf
  have mono : classStock x j m r t ≤ classStock x j m r (ht x) := by
    unfold classStock
    exact sum_le_sum_of_subset (Icc_subset_Icc (le_refl 1) ht')
  let g : Fin (classStock x j m r t) × Fin (4^(j-4)) →
      Fin (classStock x j m r (ht x)) × Fin (4^(j-4)) :=
    fun p => (Fin.castLE mono p.1,p.2)
  let u : Fin (classStock x j m r t) × Fin (4^(j-4)) →
      Fin (classStock x 4 m r t) := fun p => ⟨(f (g p)).val,h t ht' (g p) p.1.isLt⟩
  have hu : Function.Injective u := by
    intro a b e
    have ev := congrArg Fin.val e
    have ab : g a = g b := inj (Fin.ext ev)
    have ab1 := congrArg (fun p => p.1.val) ab
    have ab2 := congrArg Prod.snd ab
    exact Prod.ext (Fin.ext ab1) ab2
  have k := Fintype.card_le_of_injective u hu
  simpa [mul_comm] using k

theorem exactPrefix (x j m : ℕ) :
    funded x j m ↔ ∀ r < m, fitsClass x j m r := by
  exact ⟨fun h r hr => classTransport x j m r hr h,
    fun h r hr => prefixNecessary x j m r (h r hr)⟩
#print axioms exactPrefix
end WindCap

namespace WindCap
def vertex (h d : ℕ) := 5 ≤ d ∧ d < h ∧ Squarefree d ∧ d.Coprime 6

theorem viaFive (h d : ℕ) (v : vertex h d) (outside : ¬(d.Prime ∧ h ≤ 5*d)) :
    ∃ e, vertex h e ∧ 5 ∣ e ∧ 1 < Nat.gcd d e := by
  obtain ⟨lower,upper,_,unit⟩ := v
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  have pu := unit.of_dvd_left dv
  have ps := hp.two_le
  have small : 5*p < h := by
    obtain ⟨k,eq⟩ := dv
    have ku := unit.of_dvd_left (show k ∣ d from ⟨p,eq.trans (Nat.mul_comm _ _)⟩)
    by_cases one : k = 1
    · have same : d = p := by simpa [one] using eq
      rw [same] at outside
      exact lt_of_not_ge (fun ge => outside ⟨hp,ge⟩)
    have kl : 5 ≤ k := by
      by_contra! z
      interval_cases k <;> contradiction
    nlinarith
  have five : Nat.Prime 5 := by decide
  have fu : Nat.Coprime 5 6 := by decide
  by_cases eq : p = 5
  · subst p
    refine ⟨5,⟨le_rfl,by omega,five.prime.squarefree,fu⟩,dvd_refl _,?_⟩
    rw [Nat.gcd_eq_right dv]; decide
  have sf := (Nat.squarefree_mul ((Nat.coprime_primes five hp).mpr (Ne.symm eq))).mpr
    ⟨five.prime.squarefree,hp.prime.squarefree⟩
  refine ⟨5*p,⟨by omega,small,sf,fu.mul_left pu⟩,dvd_mul_right _ _,?_⟩
  exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
    (Nat.dvd_gcd dv (dvd_mul_left p 5)))

theorem alone (h p e : ℕ) (hp : p.Prime) (big : h ≤ 5*p)
    (v : vertex h e) (share : 1 < Nat.gcd p e) : e = p := by
  obtain ⟨_,small,_,u⟩ := v
  have dv : p ∣ e := by
    have q := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p e)
    have z := Nat.gcd_dvd_right p e
    rwa [q.resolve_left (by omega)] at z
  obtain ⟨k,rfl⟩ := dv
  have ck := u.of_dvd_left (dvd_mul_left k p)
  have b : k < 5 := Nat.lt_of_mul_lt_mul_left (a:=p) (by nlinarith)
  have one : k = 1 := by
    interval_cases k <;> first | rfl | exact absurd ck (by decide)
  simp [one]
#print axioms viaFive
#print axioms alone
end WindCap
