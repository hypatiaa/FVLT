import Four
namespace RouteWitness.Unrestricted

/-- No restriction to the six primes of 720720. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → 1 < d → p ≤ d
def Factors (a : List Nat) : Prop := ∀ p ∈ a, Prime p
def Bad (n : Nat) : Prop := ∃ a b : List Nat,
  Factors a ∧ Factors b ∧ a.prod = n ∧ b.prod = n ∧
  clock 1 a = clock 1 b ∧ a ≠ b
def Minimal (n : Nat) := Bad n ∧ ∀ d, d ∣ n → d < n → ¬ Bad d

theorem join {a b : List Nat} (ha : Factors a) (hb : Factors b) : Factors (a ++ b) := by
  intro p hp
  rcases List.mem_append.mp hp with h|h
  · exact ha p h
  · exact hb p h

theorem factors_exist (n : Nat) (hn : 0 < n) : ∃ a : List Nat, Factors a ∧ a.prod = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases one : n = 1
    · exact ⟨[],by simp [Factors],by simp [one]⟩
    by_cases prime : Prime n
    · exact ⟨[n],by simpa [Factors] using prime,by simp⟩
    have split : ∃ d, d ∣ n ∧ 1 < d ∧ d < n := by
      apply Classical.byContradiction
      intro no
      apply prime
      refine ⟨by omega,?_⟩
      intro d h hd
      exact Nat.le_of_not_gt (fun lt => no ⟨d,h,hd,lt⟩)
    obtain ⟨d,h,hd,lt⟩ := split
    obtain ⟨a,ha,ea⟩ := ih d lt (by omega)
    obtain ⟨b,hb,eb⟩ := ih (n/d) (Nat.div_lt_self hn hd) (Nat.div_pos (by omega) (by omega))
    exact ⟨a++b,join ha hb,by rw [List.prod_append,ea,eb,Nat.mul_div_cancel' h]⟩

theorem inherit_suffix {n : Nat} (h : Bad n) {r : List Nat} (hr : Factors r) :
    Bad (n*r.prod) := by
  obtain ⟨a,b,ha,hb,ea,eb,t,ne⟩ := h
  exact ⟨a++r,b++r,join ha hr,join hb hr,by rw [List.prod_append,ea],
    by rw [List.prod_append,eb],by rw [clock_append,clock_append,ea,eb,t],
    fun eq => ne (List.append_cancel_right eq)⟩

theorem inheritance {d n : Nat} (h : Bad d) (hd : d ∣ n) (hn : 0 < n) : Bad n := by
  obtain ⟨k,rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_ne_zero (fun e => by simp [e] at hn)
  obtain ⟨r,hr,rfl⟩ := factors_exist k hk
  exact inherit_suffix h hr

theorem unique_down {d n : Nat} (h : ¬ Bad n) (hd : d ∣ n) (hn : 0 < n) : ¬ Bad d :=
  fun bad => h (inheritance bad hd hn)

theorem scale (x : Nat) (r : List Nat) : clock x r = x * clock 1 r := by
  induction r generalizing x with
  | nil => simp [clock]
  | cons p r ih =>
    simp only [clock,Nat.one_mul]
    rw [ih (x*p), ih p, Nat.mul_add,Nat.mul_one,Nat.mul_assoc]

theorem short {a : List Nat} (ha : Factors a) : clock 1 a < a.prod := by
  induction a with
  | nil => decide
  | cons p a ih =>
    have hp := (ha p (by simp)).1
    have l := ih (fun q h => ha q (by simp [h]))
    have bound := Nat.mul_le_mul_left p l
    rw [Nat.mul_succ] at bound
    rw [List.prod_cons,clock,Nat.one_mul,scale p a]
    omega

theorem cut {a b u v : List Nat} (ha : Factors a) (hb : Factors b)
    (same : a.prod = b.prod) (t : clock 1 (a++u) = clock 1 (b++v)) :
    clock 1 a = clock 1 b ∧ clock 1 u = clock 1 v := by
  have la := short ha
  have lb := short hb
  rw [clock_append,clock_append,Nat.one_mul,Nat.one_mul,← same,scale a.prod u,scale a.prod v] at t
  rw [← same] at lb
  have e := congrArg (fun z => z % a.prod) t
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt la,Nat.mod_eq_of_lt lb] at e
  rw [e] at t
  exact ⟨e,Nat.mul_left_cancel (by omega : 0 < a.prod) (Nat.add_left_cancel t)⟩

theorem no_shared_room {n : Nat} (h : Minimal n) {a b u v : List Nat}
    (ha : Factors a) (hb : Factors b) (hu : Factors u) (hv : Factors v)
    (ea : (a++u).prod = n) (eb : (b++v).prod = n)
    (t : clock 1 (a++u) = clock 1 (b++v)) (ne : a++u ≠ b++v)
    (lo : 1 < a.prod) (hi : a.prod < n) : a.prod ≠ b.prod := by
  intro e
  obtain ⟨s,r⟩ := cut ha hb e t
  rw [List.prod_append] at ea eb
  rw [← e] at eb
  have uv := Nat.mul_left_cancel (by omega : 0 < a.prod) (ea.trans eb.symm)
  have ab : a = b := Classical.byContradiction fun neq =>
    h.2 a.prod ⟨u.prod,ea.symm⟩ hi ⟨a,b,ha,hb,rfl,e.symm,s,neq⟩
  have small : u.prod < n := by
    have pos := short hu
    have lt := Nat.mul_lt_mul_of_pos_right lo (by omega : 0 < u.prod)
    rwa [Nat.one_mul,ea] at lt
  have eu : u = v := Classical.byContradiction fun neq =>
    h.2 u.prod ⟨a.prod,by rw [Nat.mul_comm,ea]⟩ small ⟨u,v,hu,hv,rfl,uv.symm,r,neq⟩
  exact ne (by rw [ab,eu])


def primeTest (p : Nat) : Bool :=
  1 < p && (List.range p).all (fun d => d ≤ 1 || p%d != 0)

theorem test_sound {p : Nat} (h : primeTest p = true) : Prime p := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨h.1, ?_⟩
  intro d hd lt
  apply Nat.le_of_not_gt
  intro less
  have e := h.2 d (List.mem_range.mpr less)
  simp [Nat.mod_eq_zero_of_dvd hd, Nat.not_le.mpr lt] at e

def witness (n t : Nat) (a b : List Nat) : Bool :=
  a.all primeTest && b.all primeTest && a.prod == n && b.prod == n &&
    clock 1 a == t && clock 1 b == t && a != b

theorem verified (n t : Nat) (a b : List Nat) (h : witness n t a b = true) : Bad n := by
  simp [witness,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨pa,pb⟩,ha⟩,hb⟩,ta⟩,tb⟩,ne⟩ := h
  exact ⟨a,b,fun p hp => test_sound (pa p hp),fun p hp => test_sound (pb p hp),
    ha,hb,ta.trans tb.symm,ne⟩

theorem collision168 : Bad 168 :=
  verified 168 106 [7, 2, 2, 2, 3] [3, 2, 2, 7, 2] (by decide +kernel)

theorem collision210 : Bad 210 :=
  verified 210 51 [5, 3, 2, 7] [2, 3, 7, 5] (by decide +kernel)

theorem collision600 : Bad 600 :=
  verified 600 381 [5, 5, 2, 2, 2, 3] [2, 3, 2, 5, 5, 2] (by decide +kernel)

theorem collision720 : Bad 720 :=
  verified 720 471 [5, 3, 2, 2, 2, 2, 3] [2, 2, 2, 3, 3, 5, 2] (by decide +kernel)

theorem collision770 : Bad 770 :=
  verified 770 171 [5, 11, 2, 7] [2, 7, 11, 5] (by decide +kernel)

theorem collision780 : Bad 780 :=
  verified 780 287 [13, 3, 2, 2, 5] [2, 2, 5, 13, 3] (by decide +kernel)

theorem collision924 : Bad 924 :=
  verified 924 151 [3, 7, 2, 2, 11] [2, 2, 3, 11, 7] (by decide +kernel)

theorem collision1122 : Bad 1122 :=
  verified 1122 111 [11, 3, 2, 17] [2, 3, 17, 11] (by decide +kernel)

theorem collision1320 : Bad 1320 :=
  verified 1320 507 [11, 3, 2, 2, 2, 5] [2, 2, 5, 2, 11, 3] (by decide +kernel)

theorem collision1368 : Bad 1368 :=
  verified 1368 742 [19, 2, 2, 2, 3, 3] [3, 2, 2, 3, 19, 2] (by decide +kernel)

theorem collision1380 : Bad 1380 :=
  verified 1380 487 [3, 23, 2, 2, 5] [2, 2, 5, 23, 3] (by decide +kernel)

theorem collision1400 : Bad 1400 :=
  verified 1400 381 [5, 5, 2, 2, 2, 7] [2, 7, 2, 2, 5, 5] (by decide +kernel)

theorem collision1428 : Bad 1428 :=
  verified 1428 766 [17, 2, 7, 2, 3] [3, 2, 7, 17, 2] (by decide +kernel)

theorem collision1584 : Bad 1584 :=
  verified 1584 931 [2, 2, 11, 2, 3, 2, 3] [3, 3, 2, 2, 2, 11, 2] (by decide +kernel)

theorem collision1716 : Bad 1716 :=
  verified 1716 243 [11, 3, 2, 2, 13] [2, 3, 13, 2, 11] (by decide +kernel)

theorem collision1740 : Bad 1740 :=
  verified 1740 613 [3, 29, 2, 2, 5] [2, 5, 2, 29, 3] (by decide +kernel)

theorem collision1980 : Bad 1980 :=
  verified 1980 1216 [5, 11, 3, 2, 2, 3] [3, 2, 3, 11, 5, 2] (by decide +kernel)

theorem collision3003 : Bad 3003 :=
  verified 3003 316 [3,13,7,11] [7,11,3,13] (by decide +kernel)

/-- Includes 210 (k=1) and 1122 (k=3). No assertion of minimality or
infinitely many simultaneous primes. -/
theorem paired_family (k : Nat) (hk : 0 < k)
    (ha : Prime (2+3*k)) (hb : Prime (2+5*k)) :
    Bad ((2+3*k)*3*2*(2+5*k)) := by
  have p2 := test_sound (p:=2) (by decide)
  have p3 := test_sound (p:=3) (by decide)
  refine ⟨[2+3*k,3,2,2+5*k],[2,3,2+5*k,2+3*k],?_,?_,?_,?_,?_,?_⟩
  · simp [Factors,ha,hb,p2,p3]
  · simp [Factors,ha,hb,p2,p3]
  · simp only [List.prod_cons,List.prod_nil,Nat.mul_one,Nat.mul_assoc]
  · simp only [List.prod_cons,List.prod_nil,Nat.mul_one]
    ac_rfl
  · simp only [clock,Nat.one_mul,Nat.add_mul,Nat.mul_add]
    omega
  · intro e
    have h := (List.cons.inj e).1
    omega

#print axioms paired_family
#print axioms collision3003
#print axioms inheritance
#print axioms unique_down
#print axioms cut
#print axioms no_shared_room
end RouteWitness.Unrestricted
