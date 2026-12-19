import Neighbor
noncomputable section
namespace SignedCut.Scales.Dilation
open RHConnections.ArithmeticFourierInversion RHConnections.ArithmeticFourierShortBlocks

def c (p : ℕ) := 1 - (p:ℝ)⁻¹

theorem factor {p : ℕ} (hp : p.Prime) (n : ℕ) :
    coeff 1 (p*n) = (if p ∣ n then coeff 1 n else 0) - c p * coeff 1 n := by
  by_cases hn : n = 0
  · simp [hn]
  have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have cop := hp.coprime_iff_not_dvd.mpr hm
  cases k with
  | zero =>
    simp only [pow_zero,one_mul,ite_eq_right hm,
      (scalar_coeff_multiplicative 1).map_mul_of_coprime cop]
    have e := Neighbor.pp p 0 hp
    simp only [zero_add,pow_one] at e
    rw [e,c]
    field_simp
    ring
  | succ k =>
    have dvd : p ∣ p^(k+1)*m := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    rw [ite_eq_left dvd,← Nat.mul_assoc,← pow_succ',
       (scalar_coeff_multiplicative 1).map_mul_of_coprime (cop.pow_left (k+2)),
       (scalar_coeff_multiplicative 1).map_mul_of_coprime (cop.pow_left (k+1)),
       Neighbor.pp p (k+1) hp,Neighbor.pp p k hp,c]
    simp only [pow_succ]
    field_simp
    ring

def E (p x : ℕ) := ∑ n ∈ Finset.Ioc 0 x, if p ∣ n then coeff 1 n else 0

theorem filtered {p : ℕ} (hp : p.Prime) (x : ℕ) :
    E p (p*x) = E p x - c p * S 1 x := by
  have h : E p (p*x) = ∑ n ∈ Finset.Ioc 0 x, coeff 1 (p*n) := by
    unfold E
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_bij' (fun i _ => p*i) (fun j _ => j/p)
    · intro i hi
      obtain ⟨a,b⟩ := Finset.mem_Ioc.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨Nat.mul_pos hp.pos a,Nat.mul_le_mul_left _ b⟩,dvd_mul_right p i⟩
    · intro i hi
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
      obtain ⟨u,v⟩ := Finset.mem_Ioc.mp a
      obtain ⟨j,rfl⟩ := b
      rw [Nat.mul_div_cancel_left j hp.pos]
      exact Finset.mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left u,Nat.le_of_mul_le_mul_left v hp.pos⟩
    · intro i _
      exact Nat.mul_div_cancel_left i hp.pos
    · intro j hj
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2
    · intro _ _
      rfl
  rw [h]
  simp_rw [factor hp]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  rfl

def A (p x h t : ℕ) := inc (S 1) (p^t*x) (p^t*h)
def B (p x h t : ℕ) := inc (E p) (p^t*x) (p^t*h)

theorem transport {p : ℕ} (hp : p.Prime) (x h t : ℕ) :
    B p x h (t+1) = B p x h t - c p * A p x h t := by
  unfold A B inc
  rw [pow_succ', Nat.mul_assoc,Nat.mul_assoc p (p^t) h,← Nat.mul_add,filtered hp,filtered hp]
  ring

theorem compensation {p : ℕ} (hp : p.Prime) (x h n : ℕ) :
    ∑ t ∈ Finset.range n, (2*c p*A p x h t*B p x h (t+1) + (c p*A p x h t)^2)
      = (B p x h 0)^2 - (B p x h n)^2 := by
  rw [← Finset.sum_range_sub' (fun t => (B p x h t)^2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transport hp]
  ring
theorem sibling_transport {p : ℕ} (hp : p.Prime) (x h t : ℕ) :
    let l := x
    let r := x+h
    c p * (A p l h t * B p r h (t+1) + A p r h t * B p l h (t+1)) +
      c p ^ 2 * A p l h t * A p r h t =
      B p l h t * B p r h t - B p l h (t+1) * B p r h (t+1) := by
  dsimp only
  rw [transport hp,transport hp]
  ring

theorem doubled (x h n : ℕ) :
    ∑ t ∈ Finset.range n, A 2 x h t * B 2 x h (t+1) ≤
      (B 2 x h 0)^2 - (1/4:ℝ)*∑ t ∈ Finset.range n, (A 2 x h t)^2 := by
  have e := compensation Nat.prime_two x h n
  rw [Finset.sum_add_distrib,show c 2 = 1/2 by norm_num [c]] at e
  simp only [show (2:ℝ)*(1/2)=1 by norm_num, one_mul, mul_pow] at e
  rw [← Finset.mul_sum] at e
  nlinarith [sq_nonneg (B 2 x h n)]
end SignedCut.Scales.Dilation
