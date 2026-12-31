import LaneTail
open ArithmeticFunction TypeTwo PartnerBand LaneFold LaneTail
open scoped ComplexConjugate
noncomputable section
namespace LaneAbel

def cell (S : Finset ℕ) (z : ℕ → ℂ) (J r : ℕ) :=
  ∑ d ∈ S, if d % q J = r then z d else 0

theorem squares (S : Finset ℕ) (z : ℕ → ℂ) (J : ℕ) :
    level S z J = ∑ r ∈ Finset.range (q J), ‖cell S z J r‖^2 := by
  have e (r : ℕ) : ‖cell S z J r‖^2 =
      ∑ d ∈ S, if d % q J = r then (z d * conj (cell S z J r)).re else 0 := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj]
    unfold cell
    rw [Finset.sum_mul,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro d _
    split <;> simp
  simp_rw [e]
  rw [Finset.sum_comm]
  unfold level
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_eq_single_of_mem (d % q J) (Finset.mem_range.mpr (Nat.mod_lt _ (by unfold q; positivity)))]
  · rw [ite_eq_left rfl,cell,map_sum,Finset.mul_sum,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro u _
    unfold together cross
    by_cases h : d % q J = u % q J
    · simp [h]
    · simp [h,Ne.symm h]
  · intro r _ ne
    simp [Ne.symm ne]

theorem upper (a b r J : ℕ) (t : ℝ) :
    early a b r J t ≤ ‖lane r t a b‖^2 := by
  rw [← start,telescope _ _ J,squares,early]
  exact le_add_of_nonneg_left (by positivity)

def raw (r : ℕ) (t : ℝ) (d : ℕ) :=
  (moebius d : ℂ) * (mark r d : ℂ) * Complex.exp (↑(-t * Real.log d) * Complex.I)
def pref (r : ℕ) (t : ℝ) (a b : ℕ) := ∑ d ∈ Finset.Ioc a b, raw r t d
def w (a : ℕ) : ℝ := 1/((a:ℝ)+1)
def rest (r : ℕ) (t : ℝ) (a b : ℕ) := lane r t a b - pref r t a b * (w b : ℂ)

theorem drop (n : ℕ) : 0 ≤ w n - w (n+1) := by
  unfold w
  push_cast
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))

theorem update (a b r : ℕ) (t : ℝ) (h : a ≤ b) :
    rest r t a (b+1) = rest r t a b +
      pref r t a (b+1) * ((w b - w (b+1) : ℝ) : ℂ) := by
  have e : Finset.Ioc a (b+1) = insert (b+1) (Finset.Ioc a b) := by
    ext d
    simp only [Finset.mem_insert, Finset.mem_Ioc]
    omega
  unfold rest pref lane raw w
  simp only [e, Finset.sum_insert (show b+1 ∉ Finset.Ioc a b by simp)]
  push_cast
  ring

theorem remainder (a b r : ℕ) (t B : ℝ) (h : a ≤ b)
    (p : ∀ n, a < n → n ≤ b → ‖pref r t a n‖ ≤ B) :
    ‖rest r t a b‖ ≤ B*(w a - w b) := by
  induction b, h using Nat.le_induction with
  | base => simp [rest,lane,pref]
  | succ n h ih =>
    rw [update a n r t h]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (drop n)]
    have l := ih (fun m hm hn => p m hm (by omega))
    linarith [mul_le_mul_of_nonneg_right (p (n+1) (by omega) le_rfl) (drop n)]

theorem sharp (a b r : ℕ) (t B : ℝ) (h : a < b)
    (p : ∀ n, a < n → n ≤ b → ‖pref r t a n‖ ≤ B) :
    ‖lane r t a b‖ ≤ B/((a:ℝ)+1) := by
  have e : lane r t a b = rest r t a b + pref r t a b * (w b : ℂ) := by unfold rest; ring
  rw [e]
  apply (norm_add_le _ _).trans
  have pos : 0 ≤ w b := by unfold w; positivity
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos]
  apply (add_le_add (remainder a b r t B h.le p)
    (mul_le_mul_of_nonneg_right (p b h le_rfl) pos)).trans
  unfold w
  exact le_of_eq (by ring)

theorem earlyBound (a b r J : ℕ) (t B : ℝ) (h : a < b)
    (p : ∀ n, a < n → n ≤ b → ‖pref r t a n‖ ≤ B) :
    early a b r J t ≤ (B/((a:ℝ)+1))^2 := by
  exact (upper a b r J t).trans (pow_le_pow_left₀ (norm_nonneg _) (sharp a b r t B h p) 2)

theorem localDecay (U N A k : ℕ) (C : ℝ) (u : 1 < U)
    (p : ∀ a b : ℕ, U ≤ a → b ≤ N → a < b → b ≤ 2*a →
      ∀ r : ℕ, r = 1 ∨ r = 5 → ∀ t : ℝ, |t| ≤ (a:ℝ)^A →
        ‖pref r t a b‖ * (Real.log a)^(10*k+3) ≤ C*((a:ℝ)+1)) :
    LaneScale.LocalBound U N A k C := by
  intro a b ha hb h cap r hr t ht
  have l := Real.log_pos (show (1:ℝ) < a by exact_mod_cast u.trans_le ha)
  have z : 0 < (Real.log a)^(10*k+3) := by positivity
  rw [← le_div_iff₀ z]
  apply le_trans (sharp a b r t (C*((a:ℝ)+1)/(Real.log a)^(10*k+3)) h ?_)
  · exact le_of_eq (by field_simp)
  · intro n hn nb
    rw [le_div_iff₀ z]
    exact p a n ha (nb.trans hb) hn (nb.trans cap) r hr t ht

def back (r : ℕ) (t : ℝ) (a b : ℕ) := (b:ℂ)*lane r t a b - pref r t a b

theorem backStep (a b r : ℕ) (t : ℝ) (h : a ≤ b) :
    back r t a (b+1) = back r t a b + lane r t a b := by
  have e : Finset.Ioc a (b+1) = insert (b+1) (Finset.Ioc a b) := by
    ext d
    simp only [Finset.mem_insert, Finset.mem_Ioc]
    omega
  unfold back pref lane raw
  simp only [e, Finset.sum_insert (show b+1 ∉ Finset.Ioc a b by simp)]
  have ne : ((b+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
  rw [mul_add,mul_div_cancel₀ _ ne]
  push_cast
  ring

theorem backBound (a b r : ℕ) (t V : ℝ) (h : a < b)
    (p : ∀ n, a < n → n ≤ b → ‖lane r t a n‖ ≤ V) :
    ‖back r t a b‖ ≤ ((b:ℝ)-a-1)*V := by
  induction b, h using Nat.le_induction with
  | base => rw [backStep _ _ _ _ le_rfl]; simp [back,lane,pref]
  | succ n h ih =>
    rw [backStep a n r t (by omega)]
    apply (norm_add_le _ _).trans
    push_cast
    linarith [ih (fun m hm hn => p m hm (by omega)), p n h (by omega)]

theorem reverseBound (a b r : ℕ) (t V : ℝ) (h : a < b)
    (p : ∀ n, a < n → n ≤ b → ‖lane r t a n‖ ≤ V) :
    ‖pref r t a b‖ ≤ (2*(b:ℝ)-a-1)*V := by
  have e : pref r t a b = (b:ℂ)*lane r t a b - back r t a b := by unfold back; ring
  rw [e]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_natCast]
  linarith [backBound a b r t V h p,
    mul_le_mul_of_nonneg_left (p b h le_rfl) (Nat.cast_nonneg (α := ℝ) b)]

theorem factorThree (U N a b r : ℕ) (t V : ℝ) (v : 0 ≤ V)
    (s : Source U N t V) (ua : U ≤ a) (bn : b ≤ N) (h : a < b)
    (cap : b ≤ 2*a) (hr : r = 1 ∨ r = 5) :
    ‖pref r t a b‖ / ((a:ℝ)+1) ≤ 3*V := by
  rw [div_le_iff₀ (by positivity)]
  have l : (b:ℝ) ≤ 2*a := by exact_mod_cast cap
  apply le_trans (reverseBound a b r t V h (fun n hn nb =>
    s a n ua (nb.trans bn) hn (nb.trans cap) r hr))
  nlinarith [mul_le_mul_of_nonneg_right l v]

end LaneAbel
#print axioms LaneAbel.factorThree
#print axioms LaneAbel.backStep
#print axioms LaneAbel.backBound
#print axioms LaneAbel.reverseBound
#print axioms LaneAbel.earlyBound
#print axioms LaneAbel.localDecay
#print axioms LaneAbel.squares
#print axioms LaneAbel.upper
#print axioms LaneAbel.drop
#print axioms LaneAbel.update
#print axioms LaneAbel.remainder
#print axioms LaneAbel.sharp
