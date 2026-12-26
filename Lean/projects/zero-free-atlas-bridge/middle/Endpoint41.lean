import Character40
open Finset ArithmeticFunction
namespace Endpoint
open Occupation
noncomputable section

def band (f : ℕ → ℝ) (X : ℕ) := ∑ n ∈ slab X, f n
def hit (f : ℕ → ℝ) (p X : ℕ) := ∑ n ∈ (slab X).filter (p ∣ ·), f n
def flip (p : ℕ) (f : ℕ → ℝ) (n : ℕ) := if p ∣ n then -f n else f n
def Rule (f : ℕ → ℝ) := ∀ p : ℕ, p.Prime → |f p| ≤ 1 ∧
    ∀ n, f (p*n) = if p ∣ n then 0 else f p * f n
def Envelope (f : ℕ → ℝ) (C : ℝ) := ∀ X, |band f X| ≤ C * Real.sqrt X

lemma delta (p X : ℕ) (f : ℕ → ℝ) :
    band (flip p f) X = band f X - 2*hit f p X := by
  simp only [band,hit,flip,sum_filter,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split <;> ring

lemma recurrence {p : ℕ} (hp : p.Prime) {f : ℕ → ℝ} (h : Rule f) (X : ℕ) :
    hit f p X = f p * (band f (X/p) - hit f p (X/p)) := by
  have eq : (slab X).filter (fun n => p ∣ n) =
      (slab (X/p)).image (p*·) := by
    ext n
    have d : X/p/2 = X/2/p := by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm p]
    simp only [slab,d,mem_filter,mem_Ioc,mem_image,Nat.div_lt_iff_lt_mul hp.pos,
      Nat.le_div_iff_mul_le hp.pos]
    constructor
    · rintro ⟨⟨l,u⟩,m,rfl⟩
      exact ⟨m,by rw [mul_comm];exact ⟨l,u⟩,rfl⟩
    · rintro ⟨m,⟨l,u⟩,rfl⟩
      exact ⟨by rw [mul_comm];exact ⟨l,u⟩,dvd_mul_right _ _⟩
  unfold hit band
  rw [eq,sum_image (show Function.Injective (p*·) from fun _ _ e =>
    Nat.eq_of_mul_eq_mul_left hp.pos e).injOn,sum_filter,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro n _
  rw [(h p hp).2]
  split <;> simp

lemma flip_rule {p : ℕ} (hp : p.Prime) {f : ℕ → ℝ} (h : Rule f) : Rule (flip p f) := by
  intro q hq
  constructor
  · unfold flip
    split <;> simpa using (h q hq).1
  intro n
  simp only [flip,(h q hq).2,hp.dvd_mul]
  by_cases e : p ∣ q
  · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp e
    subst q
    by_cases b : p ∣ n <;> simp [b]
  · by_cases b : p ∣ n <;> by_cases c : q ∣ n <;> simp [e,b,c]

lemma hit_le {p : ℕ} (hp : p.Prime) {f : ℕ → ℝ} (h : Rule f)
    {C : ℝ} (hc : 0 ≤ C) (H : Envelope f C) (X : ℕ) :
    |hit f p X| ≤ C / (Real.sqrt p - 1) * Real.sqrt X := by
  have gt : 1 < Real.sqrt p := by
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    simpa using Real.sqrt_lt_sqrt (by norm_num) h1
  induction X using Nat.strong_induction_on with
  | h X ih =>
    by_cases z : X=0
    · simp [z,hit,slab]
    have i := ih (X/p) (Nat.div_lt_self (by omega) hp.one_lt)
    rw [recurrence hp h,abs_mul]
    apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (h p hp).1)
    apply le_trans (abs_sub _ _)
    apply le_trans (add_le_add (H _) i)
    have sq : Real.sqrt p * Real.sqrt ↑(X/p) ≤ Real.sqrt X := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.mul_div_le X p)
    have pos : 0 < Real.sqrt p - 1 := by linarith
    calc
      _ = C / (Real.sqrt p - 1) * (Real.sqrt p * Real.sqrt ↑(X/p)) := by field_simp;ring
      _ ≤ _ := mul_le_mul_of_nonneg_left sq (by positivity)

def cost (p : ℕ) := 1 + 2 / (Real.sqrt p - 1)

theorem one_step {p : ℕ} (hp : p.Prime) {f : ℕ → ℝ} (h : Rule f)
    {C : ℝ} (hc : 0 ≤ C) (H : Envelope f C) :
    Envelope (flip p f) (C * cost p) := by
  intro X
  rw [delta]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold cost
  have a := hit_le hp h hc H X
  apply le_trans (add_le_add (H X) (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2)))
  apply le_of_eq
  ring

def turned (s : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  (∏ p ∈ s, if p ∣ n then (-1:ℝ) else 1) * f n

theorem finite_steps (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    {f : ℕ → ℝ} (h : Rule f) {C : ℝ} (hc : 0 ≤ C) (H : Envelope f C) :
    Envelope (turned s f) (C * ∏ p ∈ s, cost p) := by
  induction s using Finset.induction_on generalizing f C with
  | empty => simpa [turned,Envelope,band] using H
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have eq : turned (insert p s) f = turned s (flip p f) := by
      funext n
      simp only [turned,prod_insert hn,flip]
      split <;> ring
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have gt : 1 < Real.sqrt p := by simpa using Real.sqrt_lt_sqrt (by norm_num) h1
    have pos : 0 ≤ cost p := by
      unfold cost
      have : 0 < Real.sqrt p - 1 := by linarith
      positivity
    rw [eq,prod_insert hn,← mul_assoc]
    exact ih (fun r hr => hs r (mem_insert_of_mem hr)) (flip_rule hp h)
      (mul_nonneg hc pos) (one_step hp h hc H)

def base {T : ℕ} (χ : DirichletCharacter ℤ T) (n : ℕ) : ℝ :=
  if Squarefree n then (χ n : ℝ) else 0

theorem base_rule {T : ℕ} (χ : DirichletCharacter ℤ T) : Rule (base χ) := by
  intro p hp
  constructor
  · simp only [base,hp.squarefree,ite_true]
    by_cases z : χ p = 0
    · simp [z]
    have h := (MulChar.apply_ne_zero_iff.mp z).map χ
    rcases Int.isUnit_iff.mp h with a|a <;> simp [a]
  intro n
  by_cases e : p ∣ n
  · have ns : ¬ Squarefree (p*n) := fun sf =>
      hp.ne_one (Nat.isUnit_iff.mp (sf p (Nat.mul_dvd_mul_left _ e)))
    simp [base,e,ns]
  · have eq := Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr e)
    by_cases s : Squarefree n <;> simp [base,e,eq,s,hp.squarefree]
#print axioms finite_steps

theorem base_bound {T : ℕ} [NeZero T] (χ : DirichletCharacter ℤ T) (hne : χ ≠ 1) :
    Envelope (base χ) (2*T) := by
  intro X
  have h := characterHalf χ hne X 0 (by decide)
  obtain ⟨u,v⟩ := identities (fun n => χ n) X
  rw [u,abs_le] at h
  have g : |alt (fun n => χ n) X| ≤ 2*(T : ℤ)*X.sqrt := by rw [v,abs_le];omega
  have eq : band (base χ) X = ((alt (fun n => χ n) X : ℤ) : ℝ) := by
    unfold band alt
    rw [Int.cast_sum]
    apply sum_congr rfl
    intro n _
    by_cases s : Squarefree n
    · rw [← mul_assoc,← moebius_apply_of_squarefree s,← sq,moebius_sq_eq_one_of_squarefree s]
      simp [base,s]
    · simp [base,s,moebius_eq_zero_of_not_squarefree s]
  rw [eq,← Int.cast_abs]
  apply le_trans (Int.cast_le.mpr g)
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast (show X.sqrt^2 ≤ X by rw [sq];exact Nat.sqrt_le X)

def through (X : ℕ) := (range (X+1)).filter Nat.Prime

lemma finish {T : ℕ} (χ : DirichletCharacter ℤ T) (X : ℕ) :
    band (turned (through X) (base χ)) X = (total (fun n => χ n) X : ℝ) := by
  unfold band total
  rw [Int.cast_sum]
  apply sum_congr rfl
  intro n hn
  obtain ⟨l,u⟩ := mem_Ioc.mp hn
  by_cases s : Squarefree n
  · have ne : n ≠ 0 := by omega
    have pe : (through X).filter (· ∣ n) = n.primeFactors := by
      ext p
      simp only [through,mem_filter,mem_range,Nat.mem_primeFactors]
      exact ⟨fun h => ⟨h.1.2,h.2,ne⟩,fun h =>
        ⟨⟨by have := Nat.le_of_dvd (by omega : 0 < n) h.2.1;omega,h.1⟩,h.2.1⟩⟩
    unfold turned
    rw [← prod_filter,pe,prod_const,moebius_apply_of_squarefree s,cardFactors_apply,
      ← Nat.toFinset_factors,List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList ne).mp s)]
    simp [base,s]
  · simp [turned,base,s,moebius_eq_zero_of_not_squarefree s]

theorem endpoint {T : ℕ} [NeZero T] (χ : DirichletCharacter ℤ T) (hne : χ ≠ 1) (X : ℕ) :
    |(total (fun n => χ n) X : ℝ)| ≤ 2*T * (∏ p ∈ through X, cost p) * Real.sqrt X := by
  rw [← finish]
  exact finite_steps _ (fun p hp => (mem_filter.mp hp).2) (base_rule χ)
    (by positivity) (base_bound χ hne) X
#print axioms endpoint
end
end Endpoint
