import Init
namespace Sieve
def tot (f : Nat → Nat) : Nat → Nat
| 0 => 0
| n+1 => tot f n + f n

theorem mono {f g : Nat → Nat} (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    tot f n ≤ tot g n := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    simp only [tot]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem plus (f g : Nat → Nat) (n : Nat) :
    tot (fun i => f i + g i) n = tot f n + tot g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tot,ih]; omega

theorem swap (f : Nat → Nat → Nat) (n m : Nat) :
    tot (fun i => tot (f i) m) n = tot (fun j => tot (fun i => f i j) n) m := by
  induction n with
  | zero =>
    simp only [tot]
    induction m with
    | zero => rfl
    | succ m ih => simp only [tot]; omega
  | succ n ih => simp only [tot,ih,plus]

theorem sparse (s n : Nat) (hs : 0 < s) (f : Nat → Nat)
    (small : ∀ i, f i ≤ 1)
    (space : ∀ i j, i < j → f i = 1 → f j = 1 → i+s ≤ j) :
    tot f n ≤ n/s+1 := by
  have aux : ∀ m, tot f m = 0 ∨ ∃ i < m, f i = 1 ∧ (tot f m - 1)*s ≤ i := by
    intro m
    induction m with
    | zero => exact .inl rfl
    | succ m ih =>
      simp only [tot]
      by_cases he : f m = 0
      · rw [he, Nat.add_zero]
        rcases ih with h|⟨i,hi,hf,h⟩
        · exact .inl h
        · exact .inr ⟨i,by omega,hf,h⟩
      · have one : f m = 1 := by have := small m; omega
        refine .inr ⟨m,by omega,one,?_⟩
        rw [one,Nat.add_sub_cancel]
        rcases ih with h|⟨i,hi,hf,h⟩
        · simp [h]
        · by_cases ne : tot f m = 0
          · simp [ne]
          have hh := space i m hi hf one
          calc
            _ = (tot f m - 1)*s+s := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
            _ ≤ m := by omega
  rcases aux n with h|⟨i,hi,_,h⟩
  · rw [h]; exact Nat.zero_le _
  · have : tot f n - 1 ≤ n/s := (Nat.le_div_iff_mul_le hs).mpr (by omega)
    omega

def hit (a b i j : Nat) : Nat :=
  if Nat.Coprime (j+11) a ∧ (j+11)*(j+11) ∣ a*i+b then 1 else 0

theorem column (a b n j : Nat) :
    tot (fun i => hit a b i j) n ≤ n/((j+11)*(j+11))+1 := by
  apply sparse _ _ (by exact Nat.mul_pos (by omega) (by omega))
  · intro i; unfold hit; split <;> omega
  intro i k hik hi hk
  simp [hit] at hi hk
  have div := Nat.dvd_sub hk.2 hi.2
  rw [Nat.add_sub_add_right,← Nat.mul_sub] at div
  have h := (hi.1.mul_left hi.1).dvd_of_dvd_mul_left div
  have := Nat.le_of_dvd (by omega : 0 < k-i) h
  omega

theorem telescopes (n p : Nat) (hp : 0 < p) :
    n/((p+1)*(p+1))+n/(p+1) ≤ n/p := by
  have a : n/((p+1)*(p+1))*(p+1) ≤ n/(p+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_assoc]
    exact Nat.div_mul_le_self _ _
  have b := Nat.div_mul_le_self n (p+1)
  apply (Nat.le_div_iff_mul_le hp).mpr
  rw [Nat.add_mul]
  rw [Nat.mul_succ] at a b
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ _) a) _) (by rw [Nat.add_comm]; exact b)

def bad (a b m i : Nat) := tot (hit a b i) m

theorem budget (a b n m : Nat) :
    tot (bad a b m) n + n/(m+10) ≤ n/10 + m := by
  unfold bad
  rw [swap]
  induction m with
  | zero => simp [tot]
  | succ m ih =>
    rw [tot]
    have col := column a b n m
    have tel := telescopes n (m+10) (by omega)
    change n/((m+11)*(m+11))+n/(m+11) ≤ n/(m+10) at tel
    rw [show m.succ + 10 = m + 11 by omega]
    omega
theorem one_le (f : Nat → Nat) (j n : Nat) (hj : j < n) : f j ≤ tot f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tot]
    by_cases h : j=n
    · subst j; omega
    · have := ih (by omega); omega

def clear (a b i : Nat) := ∀ p : Nat, 11 ≤ p → Nat.Coprime p a → ¬ p*p ∣ a*i+b

theorem clean {a b i m : Nat} (pos : 0 < a*i+b) (size : a*i+b ≤ m*m)
    (h : bad a b m i = 0) : clear a b i := by
  intro p hp hc hd
  have hsq := Nat.le_trans (Nat.le_of_dvd pos hd) size
  have hm : p ≤ m := by
    by_cases hx : m < p
    · have := Nat.mul_lt_mul_of_lt_of_lt hx hx; omega
    · omega
  have val : hit a b i (p-11) = 1 := by
    simp [hit,Nat.sub_add_cancel hp,hc,hd]
  have := one_le (hit a b i) (p-11) m (by omega)
  unfold bad at h
  omega

def bundle (i : Nat) := clear 1470 397 i ∧ clear 1470 401 i ∧ clear 1470 403 i ∧
  clear 7350 2003 i ∧ clear 7350 2011 i

theorem plenty (k : Nat) : ∃ i, k ≤ i ∧ bundle i := by
  let m := 300000 + k
  let n := 20*m
  let f := fun i => bad 1470 397 m i + bad 1470 401 m i + bad 1470 403 m i +
    bad 7350 2003 m i + bad 7350 2011 m i
  have hb : tot f n ≤ 15*m := by
    unfold f
    simp only [plus]
    have a := budget 1470 397 n m
    have b := budget 1470 401 n m
    have c := budget 1470 403 n m
    have d := budget 7350 2003 n m
    have e := budget 7350 2011 n m
    have z : 0 ≤ n/(m+10) := Nat.zero_le _
    unfold n at *
    omega
  have ex : ∃ i, k ≤ i ∧ i < n ∧ f i = 0 := by
    by_cases he : ∃ i, k ≤ i ∧ i < n ∧ f i = 0
    · exact he
    have lower : ∀ j, j ≤ n → j ≤ tot f j + k := by
      intro j
      induction j with
      | zero => intro; omega
      | succ j ih =>
        intro hj
        have := ih (by omega)
        rw [tot]
        by_cases h : j < k
        · omega
        · have hne : f j ≠ 0 := fun e => he ⟨j, by omega,by omega,e⟩
          omega
    have := lower n (Nat.le_refl _)
    unfold n m at *
    omega
  obtain ⟨i,hk,hi,zero⟩ := ex
  have sq := Nat.mul_le_mul_right m (show 300000 ≤ m by unfold m; omega)
  unfold f at zero
  unfold n at hi
  have hm : 300000 ≤ m := by unfold m; omega
  exact ⟨i,hk,clean (m:=m) (by omega) (by omega) (by omega),
    clean (m:=m) (by omega) (by omega) (by omega), clean (m:=m) (by omega) (by omega) (by omega),
    clean (m:=m) (by omega) (by omega) (by omega), clean (m:=m) (by omega) (by omega) (by omega)⟩
#print axioms plenty
end Sieve

