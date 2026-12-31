import FreqGate
open MeasureTheory Set ComplexConjugate
noncomputable section
namespace LogMean
open scoped Pointwise

def tone (m : ℕ) (t : ℝ) := Complex.exp (↑(-t * Real.log m) * Complex.I)
def series (P : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) := ∑ m ∈ P, (a m : ℂ)*tone m t
def beat (m n : ℕ) (t : ℝ) := Real.cos (t*(Real.log n - Real.log m))
def kernel (T : ℝ) (m n : ℕ) := ∫ t in Icc (-T) T, beat m n t

theorem cross (m n : ℕ) (a b t : ℝ) :
    ((↑a*tone m t) * conj (↑b*tone n t)).re = a*b*beat m n t := by
  unfold tone beat
  rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
    Complex.conj_I,mul_mul_mul_comm,← Complex.exp_add,← Complex.ofReal_mul]
  rw [show ((↑(-t*Real.log m) : ℂ)*Complex.I + ↑(-t*Real.log n)* -Complex.I) =
    ↑(t*(Real.log n-Real.log m))*Complex.I by push_cast; ring]
  rw [Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]

theorem expand (P : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    ‖series P a t‖^2 = ∑ m ∈ P, ∑ n ∈ P, a m*a n*beat m n t := by
  rw [Complex.sq_norm,← Complex.ofReal_re (Complex.normSq (series P a t)),← Complex.mul_conj]
  unfold series
  simp only [map_sum,Finset.sum_mul,Finset.mul_sum,Complex.re_sum,cross]
  rw [Finset.sum_comm]

theorem exactPower (P : Finset ℕ) (a : ℕ → ℝ) (T : ℝ) :
    FreqGate.power (Icc (-T) T) (series P a) =
      ∑ m ∈ P, ∑ n ∈ P, a m*a n*kernel T m n := by
  unfold FreqGate.power kernel
  simp only [expand]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m _
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · intro n _
      exact Continuous.integrableOn_Icc (by unfold beat; fun_prop)
  · intro m _
    exact Continuous.integrableOn_Icc (by unfold beat; fun_prop)

theorem symm (T : ℝ) (m n : ℕ) : kernel T m n = kernel T n m := by
  unfold kernel beat
  simp_rw [show Real.log n - Real.log m = -(Real.log m - Real.log n) by ring,
    mul_neg,Real.cos_neg]

theorem off (T : ℝ) (ht : 0 ≤ T) (m n N : ℕ) (p : 0 < m) (h : m < n) (u : n ≤ N) :
    |kernel T m n| ≤ 2*(N:ℝ)*((↑(n-m) : ℝ)⁻¹) := by
  have pm : (0:ℝ) < m := by exact_mod_cast p
  have mn : (m:ℝ) < n := by exact_mod_cast h
  have pn := pm.trans mn
  have d := sub_pos.mpr (Real.log_lt_log pm mn)
  have b := Real.log_le_sub_one_of_pos (div_pos pm pn)
  rw [Real.log_div pm.ne' pn.ne'] at b
  have e : (n:ℝ)-m ≤ (Real.log n-Real.log m)*n := by
    have z := (le_div_iff₀ pn).mp (show 1-(Real.log n-Real.log m) ≤ (m:ℝ)/n by linarith)
    linarith
  unfold kernel beat
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    intervalIntegral.integral_comp_mul_right Real.cos d.ne',integral_cos,smul_eq_mul,
    abs_mul,abs_inv,abs_of_pos d,Nat.cast_sub h.le]
  have z : (Real.log n-Real.log m)⁻¹ ≤ (N:ℝ)*((n:ℝ)-m)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ d (sub_pos.mpr mn),one_mul]
    exact e.trans (by rw [mul_comm (N:ℝ)]; exact mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ N by exact_mod_cast u) d.le)
  have sinb (x y : ℝ) : |Real.sin x - Real.sin y| ≤ 2 := by
    exact (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one x,Real.abs_sin_le_one y])
  calc
    _ ≤ ((N:ℝ)*((n:ℝ)-m)⁻¹)*2 := mul_le_mul z (sinb _ _) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem charge (S : Finset ℕ) (N : ℕ) (f : ℕ → ℕ)
    (inj : Set.InjOn f S) (ran : ∀ n ∈ S, f n ∈ Finset.Icc 1 N) :
    ∑ n ∈ S, ((f n : ℝ)⁻¹) ≤ 1+Real.log N := by
  have h : S.image f ⊆ Finset.Icc 1 N := Finset.image_subset_iff.mpr ran
  calc
    _ = ∑ k ∈ S.image f, (k:ℝ)⁻¹ := (Finset.sum_image inj).symm
    _ ≤ ∑ k ∈ Finset.Icc 1 N, (k:ℝ)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg h (by intros; positivity)
    _ ≤ _ := by simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
        using harmonic_le_one_add_log N

theorem row (P : Finset ℕ) (N m : ℕ) (T : ℝ) (ht : 0 ≤ T)
    (support : P ⊆ Finset.Icc 1 N) (hm : m ∈ P) :
    ∑ n ∈ P, |kernel T m n| ≤ 2*T + 4*N*(1+Real.log N) := by
  obtain ⟨pm,um⟩ := Finset.mem_Icc.mp (support hm)
  have side (S : Finset ℕ) (f : ℕ → ℕ) (inj : Set.InjOn f S)
      (ran : ∀ n ∈ S, f n ∈ Finset.Icc 1 N)
      (e : ∀ n ∈ S, |kernel T m n| ≤ 2*N*((f n:ℝ)⁻¹)) :
      ∑ n ∈ S, |kernel T m n| ≤ 2*N*(1+Real.log N) := by
    refine (Finset.sum_le_sum e).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (charge S N f inj ran) (by positivity)
  have a := side ((P.erase m).filter (fun n => n < m)) (fun n => m-n)
    (by intro x hx y hy e; simp at hx hy e; omega)
    (by intro n hn; simp at hn ⊢; omega)
    (by
      intro n hn
      obtain ⟨hh,l⟩ := Finset.mem_filter.mp hn
      rw [symm]
      exact off T ht n m N (Finset.mem_Icc.mp (support (Finset.mem_of_mem_erase hh))).1 l um)
  have b := side ((P.erase m).filter (fun n => ¬ n < m)) (fun n => n-m)
    (by intro x hx y hy e; simp at hx hy e; omega)
    (by
      intro n hn
      have v := (Finset.mem_Icc.mp (support (Finset.mem_of_mem_erase (Finset.mem_filter.mp hn).1))).2
      simp at hn ⊢
      omega)
    (by
      intro n hn
      have v := (Finset.mem_Icc.mp (support (Finset.mem_of_mem_erase (Finset.mem_filter.mp hn).1))).2
      simp at hn
      exact off T ht m n N pm (by omega) v)
  have d : |kernel T m m| = 2*T := by
    unfold kernel beat
    simp [Real.volume_real_Icc_of_le (by linarith : -T ≤ T),two_mul]
    linarith [abs_of_nonneg ht]
  rw [← Finset.add_sum_erase _ _ hm,d,← Finset.sum_filter_add_sum_filter_not (P.erase m) (fun n => n < m)]
  linarith

theorem schur (P : Finset ℕ) (a : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (D : ℝ)
    (s : ∀ m n, K m n = K n m) (h : ∀ m ∈ P, ∑ n ∈ P, |K m n| ≤ D) :
    (∑ m ∈ P, ∑ n ∈ P, a m*a n*K m n) ≤ D*∑ m ∈ P, a m^2 := by
  have z : (∑ m ∈ P, ∑ n ∈ P, a m^2*|K m n|) ≤ D*∑ m ∈ P, a m^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    rw [← Finset.mul_sum,mul_comm]
    exact mul_le_mul_of_nonneg_right (h m hm) (sq_nonneg _)
  have e : (∑ m ∈ P, ∑ n ∈ P, a n^2*|K m n|) = ∑ m ∈ P, ∑ n ∈ P, a m^2*|K m n| := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [s j i]
  have b : 2*(∑ m ∈ P, ∑ n ∈ P, a m*a n*K m n) ≤
      (∑ m ∈ P, ∑ n ∈ P, a m^2*|K m n|) + (∑ m ∈ P, ∑ n ∈ P, a n^2*|K m n|) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro m _
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n _
    rcases le_total 0 (K m n) with u|u
    · rw [abs_of_nonneg u]
      nlinarith [mul_nonneg (sq_nonneg (a m-a n)) u]
    · rw [abs_of_nonpos u]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (a m+a n)) u]
  linarith

theorem mean (P : Finset ℕ) (a : ℕ → ℝ) (N : ℕ) (T : ℝ) (ht : 0 ≤ T)
    (support : P ⊆ Finset.Icc 1 N) :
    FreqGate.power (Icc (-T) T) (series P a) ≤
      (2*T+4*N*(1+Real.log N))*∑ m ∈ P, a m^2 := by
  rw [exactPower]
  exact schur P a (kernel T) _ (symm T) fun m hm => row P N m T ht support hm

theorem subset (P : Finset ℕ) (a : ℕ → ℝ) (N : ℕ) (T : ℝ) (ht : 0 ≤ T)
    (support : P ⊆ Finset.Icc 1 N) (S : Set ℝ) (sub : S ⊆ Icc (-T) T) :
    FreqGate.power S (series P a) ≤
      (2*T+4*N*(1+Real.log N))*∑ m ∈ P, a m^2 := by
  apply le_trans _ (mean P a N T ht support)
  have i : IntegrableOn (fun t => ‖series P a t‖^2) (Icc (-T) T) :=
    Continuous.integrableOn_Icc (by unfold series tone; fun_prop)
  exact setIntegral_mono_set i (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall sub)

def tau (n : ℕ) : ℝ := n.divisors.card
def box (N : ℕ) := Finset.Icc 1 N ×ˢ Finset.Icc 1 N

theorem submul (m n : ℕ) : tau (m*n) ≤ tau m*tau n := by
  unfold tau
  rw [Nat.divisors_mul]
  exact_mod_cast (Finset.card_mul_le : (m.divisors*n.divisors).card ≤ _)

theorem fiber (N k : ℕ) (hk : k ∈ Finset.Icc 1 N) :
    ((box N).filter (fun p => p.1*p.2 = k)).card = k.divisors.card := by
  obtain ⟨pk,uk⟩ := Finset.mem_Icc.mp hk
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    exact Nat.mem_divisors.mpr ⟨⟨p.2,(Finset.mem_filter.mp hp).2.symm⟩,by omega⟩
  · rintro ⟨a,b⟩ ha ⟨c,d⟩ hc e
    simp only [box,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at ha hc
    change a = c at e
    subst c
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha.1.1.1 (ha.2.trans hc.2.symm))
  · intro d hd
    obtain ⟨q,hq⟩ := (Nat.mem_divisors.mp hd).1
    have v := Nat.divisor_le hd
    have w := Nat.pos_of_mem_divisors hd
    have z : q ∈ k.divisors := Nat.mem_divisors.mpr ⟨⟨d,by rw [mul_comm]; exact hq⟩,by omega⟩
    have y := Nat.divisor_le z
    have x := Nat.pos_of_mem_divisors z
    exact ⟨(d,q),by simp only [box,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]; omega,rfl⟩

def cost (j k : ℕ) := tau k^j / k
def moment (N j : ℕ) := ∑ k ∈ Finset.Icc 1 N, cost j k

theorem costNonneg (j k : ℕ) : 0 ≤ cost j k := by unfold cost tau; positivity

theorem step (N j : ℕ) : moment N (j+1) ≤ moment N j ^ 2 := by
  have e (k : ℕ) (hk : k ∈ Finset.Icc 1 N) :
      cost (j+1) k = ∑ p ∈ box N, if p.1*p.2 = k then cost j (p.1*p.2) else 0 := by
    rw [← Finset.sum_filter]
    trans ∑ _p ∈ (box N).filter (fun p => p.1*p.2 = k), cost j k
    · rw [Finset.sum_const,fiber N k hk,nsmul_eq_mul]
      unfold cost tau
      rw [pow_succ]
      ring
    · exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  unfold moment
  rw [Finset.sum_congr rfl e,Finset.sum_comm,sq,Finset.sum_mul_sum,box,Finset.sum_product]
  refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
  simp only [Finset.sum_ite_eq]
  split
  · unfold cost
    rw [Nat.cast_mul,div_mul_div_comm,← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by unfold tau; positivity)
      (submul m n) j) (by positivity)
  · exact mul_nonneg (costNonneg _ _) (costNonneg _ _)

theorem momentBound (N j : ℕ) : moment N j ≤ (1+Real.log N)^(2^j) := by
  induction j with
  | zero =>
    simp only [moment,cost,pow_zero,one_div,pow_one]
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      using harmonic_le_one_add_log N
  | succ j ih =>
    rw [pow_succ,pow_mul]
    exact (step N j).trans (pow_le_pow_left₀
      (Finset.sum_nonneg fun k _ => costNonneg j k) ih 2)

theorem weight (P : Finset ℕ) (a : ℕ → ℝ) (N : ℕ) (D : ℝ)
    (_pos : 0 < D) (support : P ⊆ Finset.Icc 1 N)
    (bound : ∀ k ∈ P, |a k| ≤ tau k^2 / k)
    (lo : ∀ k ∈ P, D ≤ 3*k) :
    D * ∑ k ∈ P, a k^2 ≤ 3*(1+Real.log N)^16 := by
  calc
    _ ≤ 3*∑ k ∈ P, cost 4 k := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have pk : (0:ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp (support hk)).1
      calc
        _ ≤ 3*(k:ℝ)*(tau k^2/k)^2 := mul_le_mul (lo k hk)
          (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (bound k hk) 2)
          (sq_nonneg _) (by positivity)
        _ = _ := by unfold cost; field_simp
    _ ≤ 3*moment N 4 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg support (fun i _ _ => costNonneg _ i)) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (momentBound N 4) (by norm_num)

def constant (X : ℝ) := 72*(1+Real.log (6*X))^17

theorem scale (P : Finset ℕ) (a : ℕ → ℝ) (N : ℕ) (X D T : ℝ) (S : Set ℝ)
    (pos : 0 < D) (dx : D ≤ X) (ht : 0 ≤ T) (hn : 1 ≤ N) (cap : (N:ℝ) ≤ 6*D)
    (support : P ⊆ Finset.Icc 1 N) (sub : S ⊆ Icc (-T) T)
    (bound : ∀ k ∈ P, |a k| ≤ tau k^2 / k)
    (lo : ∀ k ∈ P, D ≤ 3*k) :
    FreqGate.power S (series P a) ≤ constant X*(1+T/D) := by
  let L := 1+Real.log (6*X)
  have p : (1:ℝ) ≤ N := by exact_mod_cast hn
  have q : 1+Real.log N ≤ L :=
    add_le_add le_rfl (Real.log_le_log (by linarith) (by linarith))
  have l : 1 ≤ L := le_trans (by linarith [Real.log_nonneg p] : 1 ≤ 1+Real.log N) q
  have h : 2*T+4*N*(1+Real.log N) ≤ 24*(D+T)*L := by
    have b := mul_le_mul (show 4*(N:ℝ) ≤ 24*D by linarith) q
      (show 0 ≤ 1+Real.log N by linarith [Real.log_nonneg p]) (by positivity)
    nlinarith
  have w := (weight P a N D pos support bound lo).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [Real.log_nonneg p]) q 16) (by norm_num))
  apply le_trans (subset P a N T ht support S sub)
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = (2*T+4*N*(1+Real.log N))*(D*∑ k ∈ P, a k^2) := by ring
    _ ≤ 24*(D+T)*L*(3*L^16) := mul_le_mul h w (by positivity) (by positivity)
    _ = _ := by unfold constant L; field_simp; ring

def group (P Q : Finset ℕ) (a b : ℕ → ℝ) (k : ℕ) :=
  ∑ p ∈ (P ×ˢ Q).filter (fun p => p.1*p.2 = k), a p.1*b p.2

theorem multiply (P Q : Finset ℕ) (a b : ℕ → ℝ)
    (hp : ∀ m ∈ P, 0 < m) (hq : ∀ n ∈ Q, 0 < n) :
    (fun t => series P a t * series Q b t) =
      series ((P ×ˢ Q).image TypeTwo.prod) (group P Q a b) := by
  funext t
  have e (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : tone (m*n) t = tone m t*tone n t := by
    unfold tone
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),mul_add,
      Complex.ofReal_add,add_mul,Complex.exp_add]
  unfold series group
  simp only [Finset.sum_filter,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero,
    Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm (s := (P ×ˢ Q).image TypeTwo.prod),Finset.sum_product]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
  have z : m*n ∈ (P ×ˢ Q).image TypeTwo.prod :=
    Finset.mem_image.mpr ⟨(m,n),Finset.mem_product.mpr ⟨hm,hn⟩,rfl⟩
  rw [Finset.sum_ite_eq,ite_eq_left z,e m n (hp m hm) (hq n hn),Complex.ofReal_mul]
  ring

theorem groupedBound (P Q : Finset ℕ) (a b : ℕ → ℝ) (k : ℕ) (pk : 0 < k)
    (h : ∀ m ∈ P, ∀ n ∈ Q, |a m*b n| ≤ tau (m*n) / (m*n : ℕ)) :
    |group P Q a b k| ≤ tau k^2 / k := by
  let S := (P ×ˢ Q).filter (fun p => p.1*p.2 = k)
  have sub : S ⊆ (box k).filter (fun p => p.1*p.2 = k) := by
    intro p hp
    have e := (Finset.mem_filter.mp hp).2
    have u : p.1 ∈ k.divisors := Nat.mem_divisors.mpr ⟨⟨_,e.symm⟩,pk.ne'⟩
    have v : p.2 ∈ k.divisors := Nat.mem_divisors.mpr ⟨⟨p.1,by rw [mul_comm]; exact e.symm⟩,pk.ne'⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors u,Nat.divisor_le u⟩,
       Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors v,Nat.divisor_le v⟩⟩,e⟩
  have c := Finset.card_le_card sub
  rw [fiber k k (Finset.mem_Icc.mpr ⟨pk,le_rfl⟩)] at c
  unfold group
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _p ∈ S, tau k / k := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨v,e⟩ := Finset.mem_filter.mp hp
      obtain ⟨u,w⟩ := Finset.mem_product.mp v
      simpa only [e] using h _ u _ w
    _ = S.card*(tau k / k) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ tau k*(tau k / k) := mul_le_mul_of_nonneg_right (by unfold tau; exact_mod_cast c)
      (by unfold tau; positivity)
    _ = _ := by ring

theorem strip (P : Finset ℕ) (a : ℕ → ℝ) (X D T : ℝ) (S : Set ℝ)
    (pos : 1 ≤ D) (dx : D ≤ X) (ht : 0 ≤ T) (sub : S ⊆ Icc (-T) T)
    (bounds : ∀ k ∈ P, D ≤ 3*k ∧ (k:ℝ) ≤ 6*D)
    (coeff : ∀ k ∈ P, |a k| ≤ tau k^2 / k) :
    FreqGate.power S (series P a) ≤ constant X*(1+T/D) := by
  have p : 0 < D := by linarith
  apply scale P a ⌊6*D⌋₊ X D T S p dx ht (Nat.le_floor (by norm_num; linarith))
    (Nat.floor_le (by positivity)) _ sub coeff (fun k hk => (bounds k hk).1)
  intro k hk
  obtain ⟨l,r⟩ := bounds k hk
  exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by rintro rfl; norm_num at l; linarith),
    Nat.le_floor r⟩

theorem both (P Q : Finset ℕ) (a b : ℕ → ℝ) (X M T : ℝ) (S : Set ℝ)
    (m : 1 ≤ M) (x : M ≤ X) (ht : 0 ≤ T) (sub : S ⊆ Icc (-T) T)
    (left : ∀ k ∈ P, M ≤ k ∧ (k:ℝ) ≤ 2*M)
    (right : ∀ k ∈ Q, X/M ≤ 3*k ∧ (k:ℝ) ≤ 3*(X/M))
    (prod : ∀ d ∈ P, ∀ q ∈ Q, |a d*b q| ≤ tau (d*q) / (d*q : ℕ))
    (single : ∀ q ∈ Q, |b q| ≤ tau q^2 / q) :
    FreqGate.power S (fun t => series P a t * series Q b t) ≤ constant X*(1+T/X) ∧
    FreqGate.power S (series Q b) ≤ constant X*(1+T/X*M) := by
  have pm : 0 < M := by linarith
  have px : 0 < X := by linarith
  have pd (d : ℕ) (hd : d ∈ P) : 0 < d := by
    exact_mod_cast (lt_of_lt_of_le pm (left d hd).1)
  have pq (q : ℕ) (hq : q ∈ Q) : 0 < q := by
    by_contra! e
    have v := (right q hq).1
    rw [Nat.eq_zero_of_le_zero e,Nat.cast_zero,mul_zero] at v
    exact (not_lt_of_ge v) (div_pos px pm)
  constructor
  · rw [multiply P Q a b pd pq]
    apply strip _ _ X X T S (m.trans x) le_rfl ht sub
    · intro k hk
      obtain ⟨⟨d,q⟩,v,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hd,hq⟩ := Finset.mem_product.mp v
      obtain ⟨dl,du⟩ := left d hd
      obtain ⟨ql,qu⟩ := right q hq
      unfold TypeTwo.prod
      simp only [Nat.cast_mul]
      have eq : M*(X/M) = X := mul_div_cancel₀ X pm.ne'
      constructor
      · nlinarith [mul_le_mul dl ql (div_pos px pm).le (by positivity)]
      · nlinarith [mul_le_mul du qu (by positivity) (by positivity)]
    · intro k hk
      apply groupedBound P Q a b k _ prod
      obtain ⟨⟨d,q⟩,v,rfl⟩ := Finset.mem_image.mp hk
      exact Nat.mul_pos (pd _ (Finset.mem_product.mp v).1) (pq _ (Finset.mem_product.mp v).2)
  · rw [show T/X*M = T/(X/M) by field_simp]
    apply strip _ _ X (X/M) T S ((one_le_div pm).mpr x)
      (div_le_self px.le m) ht sub _ single
    exact fun k hk => ⟨(right k hk).1,by linarith [(right k hk).2,div_pos px pm]⟩

open TypeTwo ArithmeticFunction

theorem muSmall (U k : ℕ) : |(tailMu U k : ℝ)| ≤ 1 := by
  have e : |(moebius k : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := k))
  change |((moebius k - (if k ≤ U then moebius k else 0) : ℤ) : ℝ)| ≤ 1
  split <;> simp [e]

theorem partnerSmall (U k : ℕ) : |(partner U k : ℝ)| ≤ tau k := by
  rw [partnerTail,coe_mul_zeta_apply,Int.cast_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  simpa [tau] using Finset.sum_le_sum (s := k.divisors) (fun i _ => muSmall U i)

def num (sw odd : Bool) (U l r k : ℕ) : ℝ :=
  (ScaleSplit.clip (if sw then partner U else tailMu U) l r k : ℝ)*chi odd k

def coef (sw odd : Bool) (U l r k : ℕ) := num sw odd U l r k / k

theorem numerator (sw odd : Bool) (U l r k : ℕ) :
    |num sw odd U l r k| ≤ if sw then tau k else 1 := by
  have a : |chi odd k| ≤ 1 := by
    unfold chi mark
    have h := Nat.mod_lt k (by decide : 0 < 6)
    generalize k%6 = u at *
    interval_cases u <;> cases odd <;> norm_num
  rw [num,abs_mul]
  apply le_trans (mul_le_of_le_one_right (abs_nonneg _) a)
  by_cases z : l < k ∧ k ≤ r
  · cases sw
    · simpa [ScaleSplit.clip,z] using muSmall U k
    · simpa [ScaleSplit.clip,z] using partnerSmall U k
  · cases sw <;> simp [ScaleSplit.clip,z,tau]

theorem monoTau (d k : ℕ) (p : 0 < k) (h : d ∣ k) : tau d ≤ tau k := by
  unfold tau
  exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd p.ne' h)

theorem productCoeff (sw odd : Bool) (U l r v w d q : ℕ) (pd : 0 < d) (pq : 0 < q) :
    |coef sw odd U l r d * coef (!sw) odd U v w q| ≤ tau (d*q) / (d*q : ℕ) := by
  unfold coef
  rw [div_mul_div_comm,abs_div,abs_mul,abs_of_pos (by positivity : 0 < (d:ℝ)*q),Nat.cast_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans (mul_le_mul (numerator sw odd U l r d) (numerator (!sw) odd U v w q)
    (abs_nonneg _) (by cases sw <;> simp [tau]))
  cases sw
  · simpa using monoTau q (d*q) (Nat.mul_pos pd pq) (dvd_mul_left q d)
  · simpa using monoTau d (d*q) (Nat.mul_pos pd pq) (dvd_mul_right d q)

theorem oneCoeff (sw odd : Bool) (U l r q : ℕ) (p : 0 < q) :
    |coef sw odd U l r q| ≤ tau q^2/q := by
  have z : 1 ≤ tau q := by
    unfold tau
    exact_mod_cast (Finset.card_pos.mpr ⟨q,Nat.mem_divisors.mpr ⟨dvd_refl _,p.ne'⟩⟩ :
      1 ≤ q.divisors.card)
  rw [coef,abs_div,abs_of_pos (by positivity : (0:ℝ) < q)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans (numerator sw odd U l r q)
  split <;> nlinarith

theorem identify (sw odd : Bool) (U a b l r : ℕ) :
    FreqGate.first sw odd U a b l r = series (Finset.Ioc a b) (coef sw odd U l r) := by
  funext t
  unfold FreqGate.first PartnerBand.poly series coef num PartnerBand.wave tone
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  ring

theorem actual (sw odd : Bool) (U a b l r c d v w : ℕ) (X M T : ℝ) (S : Set ℝ)
    (m : 1 ≤ M) (x : M ≤ X) (ht : 0 ≤ T) (sub : S ⊆ Icc (-T) T)
    (left : ∀ k ∈ Finset.Ioc a b, M ≤ k ∧ (k:ℝ) ≤ 2*M)
    (right : ∀ k ∈ Finset.Ioc c d, X/M ≤ 3*k ∧ (k:ℝ) ≤ 3*(X/M)) :
    let A := FreqGate.first sw odd U a b l r
    let B := FreqGate.first (!sw) odd U c d v w
    FreqGate.power S (fun t => A t * B t) ≤ constant X*(1+T/X) ∧
    FreqGate.power S B ≤ constant X*(1+T/X*M) := by
  rw [identify,identify]
  exact both _ _ _ _ X M T S m x ht sub left right
    (fun i hi j hj => productCoeff sw odd U l r v w i j
      (by have := Finset.mem_Ioc.mp hi; omega) (by have := Finset.mem_Ioc.mp hj; omega))
    (fun j hj => oneCoeff (!sw) odd U v w j (by have := Finset.mem_Ioc.mp hj; omega))

theorem smooth (sw odd : Bool) (U a b l r : ℕ) :
    Continuous (FreqGate.first sw odd U a b l r) := by
  rw [identify]
  unfold series tone
  fun_prop

theorem project (sw odd : Bool) (U a b l r c d v w : ℕ) (n L R M X H T : ℝ)
    (S : Set ℝ) (ms : MeasurableSet S) (hl : 2 ≤ L) (hr : L^3 ≤ R)
    (m : 1 ≤ M) (x : M ≤ X) (ht : 0 ≤ T) (sub : S ⊆ Icc (-T) T)
    (left : ∀ k ∈ Finset.Ioc a b, M ≤ k ∧ (k:ℝ) ≤ 2*M)
    (right : ∀ k ∈ Finset.Ioc c d, X/M ≤ 3*k ∧ (k:ℝ) ≤ 3*(X/M))
    (xx : X ≤ 2*n) (h : R^9 ≤ H) (base : Real.sqrt n ≤ 64*H*L^24)
    (u : 1 ≤ T/X*H) (scaleM : M ≤ Real.sqrt X)
    (small : ∀ t : ℝ, |t| ≤ X*R^30/H → R^10*‖FreqGate.first sw odd U a b l r t‖ ≤ 1) :
    R^9 * FreqGate.power S (fun t => FreqGate.first sw odd U a b l r t *
      FreqGate.first (!sw) odd U c d v w t) ≤ 2*constant X*(T/X*H) := by
  have z := actual sw odd U a b l r c d v w X M T S m x ht sub left right
  have cn : 0 ≤ constant X := by
    have e := Real.log_nonneg (by linarith : 1 ≤ 6*X)
    unfold constant
    positivity
  have ca := smooth sw odd U a b l r
  have cb := smooth (!sw) odd U c d v w
  exact FreqGate.projectBand S ms _ _ n L R M X H T _ hl hr (by linarith) xx h cn
    base u scaleM z.1 (fun _ => z.2)
    (((ca.mul cb).norm.pow 2).integrableOn_Icc.mono_set sub)
    ((cb.norm.pow 2).integrableOn_Icc.mono_set sub)
    (fun t ht' => abs_le.mpr (sub ht')) small

theorem capacity (P : Finset ℕ) (N m : ℕ) (T : ℝ) (ht : 0 ≤ T)
    (support : P ⊆ Finset.Icc 1 N) (hm : m ∈ P) :
    ∑ n ∈ P, |kernel T m n| / (2*T+4*N*(1+Real.log N)) ≤ 1 := by
  have u : 1 ≤ N := (Finset.mem_Icc.mp (support hm)).1.trans (Finset.mem_Icc.mp (support hm)).2
  have v : (1:ℝ) ≤ N := by exact_mod_cast u
  have z := Real.log_nonneg v
  rw [← Finset.sum_div,div_le_iff₀ (by positivity),one_mul]
  exact row P N m T ht support hm

theorem dyadic (sw odd : Bool) (U a b l r c d v w : ℕ) (n L R M X H T : ℝ)
    (S : Set ℝ) (ms : MeasurableSet S) (hl : 2 ≤ L) (hr : L^3 ≤ R)
    (m : 1 ≤ M) (x : M ≤ X) (ht : 0 ≤ T) (sub : S ⊆ Icc (-T) T)
    (left : ∀ k ∈ Finset.Ioc a b, M ≤ k ∧ (k:ℝ) ≤ 2*M)
    (right : ∀ k ∈ Finset.Ioc c d, X/M ≤ 3*k ∧ (k:ℝ) ≤ 3*(X/M))
    (xx : X ≤ 2*n) (h : R^9 ≤ H) (base : Real.sqrt n ≤ 64*H*L^24)
    (u : 1 ≤ T/X*H) (scaleM : M ≤ Real.sqrt X)
    (N J : ℕ) (F V : ℝ) (hv : 0 ≤ V) (fl : 1 ≤ F)
    (hj : (J:ℝ) ≤ F) (hf : 1+Real.log (N/(U+1) : ℕ) ≤ F)
    (cap : N ≤ 2^J*U) (src : ∀ t : ℝ, |t| ≤ X*R^30/H → PartnerBand.Source U N t V)
    (hb : b ≤ N) (save : R^10*(2*F^2*V) ≤ 1) :
    R^9 * FreqGate.power S (fun t => FreqGate.first sw odd U a b l r t *
      FreqGate.first (!sw) odd U c d v w t) ≤ 2*constant X*(T/X*H) := by
  have z : 1 ≤ R := (one_le_pow₀ (show 1 ≤ L by linarith) (n := 3)).trans hr
  exact project sw odd U a b l r c d v w n L R M X H T S ms hl hr m x ht sub left right
    xx h base u scaleM (FreqGate.smallFirst U N J a b l r F V R X H hv fl z hj hf cap src hb save sw odd)

end LogMean
#print axioms LogMean.capacity
#print axioms LogMean.dyadic
#print axioms LogMean.actual
#print axioms LogMean.smooth
#print axioms LogMean.project
#print axioms LogMean.muSmall
#print axioms LogMean.partnerSmall
#print axioms LogMean.numerator
#print axioms LogMean.monoTau
#print axioms LogMean.productCoeff
#print axioms LogMean.oneCoeff
#print axioms LogMean.identify
#print axioms LogMean.strip
#print axioms LogMean.both
#print axioms LogMean.multiply
#print axioms LogMean.groupedBound
#print axioms LogMean.weight
#print axioms LogMean.scale
#print axioms LogMean.submul
#print axioms LogMean.fiber
#print axioms LogMean.costNonneg
#print axioms LogMean.step
#print axioms LogMean.momentBound
#print axioms LogMean.schur
#print axioms LogMean.mean
#print axioms LogMean.subset
#print axioms LogMean.charge
#print axioms LogMean.row
#print axioms LogMean.cross
#print axioms LogMean.expand
#print axioms LogMean.exactPower
#print axioms LogMean.symm
#print axioms LogMean.off
