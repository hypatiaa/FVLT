import MirrorSix

noncomputable section
namespace SpinOrbit
abbrev Q := Quaternion ℝ
def A : Q := ⟨0,1,-1,0⟩
def B : Q := ⟨0,0,1,-1⟩
def rotor : Q := ⟨1/2,1/2,1/2,1/2⟩
def v (x y z : ℝ) : Q := ⟨0,x,y,z⟩
def act (q u : Q) := q*u*star q

theorem compose : A*B = rotor+rotor ∧ rotor*star rotor = 1 := by
  constructor <;> ext <;> norm_num [A,B,rotor]

theorem sign (q u : Q) : act (-q) u = act q u := by
  simp [act]

theorem cycle (x y z : ℝ) : act rotor (v x y z) = v z x y := by
  ext <;> simp [act,rotor,v] <;> ring

theorem spin : rotor^3 = -1 := by
  ext <;> norm_num [rotor,pow_succ]

theorem average (x y z : ℝ) :
    v x y z + act rotor (v x y z) + act rotor (act rotor (v x y z)) =
      v (x+y+z) (x+y+z) (x+y+z) := by
  simp only [cycle]
  ext <;> simp [v] <;> ring

theorem balanced (r s t : ℝ) :
    v r (-r) 0 + act rotor (v s (-s) 0) + act rotor (act rotor (v t (-t) 0)) = 0 ↔
    r=s ∧ s=t := by
  simp only [cycle]
  constructor
  · intro h
    have i := congrArg (fun u : Q => match u with | ⟨_,a,_,_⟩ => a) h
    have j := congrArg (fun u : Q => match u with | ⟨_,_,b,_⟩ => b) h
    simp [v] at i j
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    ext <;> simp [v]

theorem third (n p q : ℕ) (h : 3*q=3*p+2*n^2) : n%3=0 := by
  have e := MirrorSix.square n
  split at e <;> omega

theorem sparse (n p q : ℕ) (h : 3*q=3*p+2*n^2) (hp : 3*n^2<2*p) :
    4*n^2<2*q := by
  omega

theorem separate (n a b d : ℕ) (sf : Squarefree a) (lo : n<a) (hi : a<2*n)
    (h : 3*(a*d)=3*(a*b)+2*n^2 ∨ 3*(a*d)=3*(a*b)+4*n^2) : False := by
  have dv : a ∣ (2*n)^2 := by
    rw [show (2*n)^2=4*n^2 by ring]
    have hd : a ∣ 3*(a*d) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hb : a ∣ 3*(a*b) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rcases h with e|e
    · rw [e] at hd
      have hx := (Nat.dvd_add_right hb).mp hd
      rw [show 4*n^2=2*(2*n^2) by ring]
      exact dvd_mul_of_dvd_right hx _
    · rw [e] at hd
      exact (Nat.dvd_add_right hb).mp hd
  obtain ⟨k,hk⟩ := (sf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp dv
  by_cases e : k ≤ 1
  · have := Nat.mul_le_mul_left a e
    omega
  · have := Nat.mul_le_mul_left a (show 2 ≤ k by omega)
    omega

def mirror (a x : ℚ) := 2*a-x

theorem farey (a b c d x : ℚ) (hb : b ≠ 0) (hd : d ≠ 0) (adj : b*c-a*d=1) :
    mirror (c/d) (mirror (a/b) x) = x+2/(b*d) := by
  unfold mirror
  field_simp
  linarith

theorem address (x : ℚ) : mirror (1/6) (mirror (0/1) x) = x+1/3 := by
  rw [farey 0 1 1 6 x (by norm_num) (by norm_num) (by norm_num)]
  ring

theorem lift (b d n p q k : ℤ) (hn : n ≠ 0)
    (hb : b ≠ 0) (hd : d ≠ 0)
    (h : (q:ℚ)/(2*n^2) = (p:ℚ)/(2*n^2)+2/((b:ℚ)*d)+k) :
    b*d ∣ 4*n^2 := by
  refine ⟨q-p-2*n^2*k,?_⟩
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  field_simp at h
  apply Int.cast_injective (α := ℚ)
  push_cast
  linarith

theorem common (r s t u : ℝ) :
    v (r+u) (-(r+u)) 0 + act rotor (v (s+u) (-(s+u)) 0) +
      act rotor (act rotor (v (t+u) (-(t+u)) 0)) =
    v r (-r) 0 + act rotor (v s (-s) 0) + act rotor (act rotor (v t (-t) 0)) ∧
    (r+u)+(s+u)+(t+u) = r+s+t+3*u := by
  simp only [cycle]
  constructor
  · ext <;> simp [v] <;> ring
  · ring

theorem witness :
    1867*2495+2160000=2515*2711 ∧ 2515*2711+2160000=2935*3059 ∧
    3*2160000=2*1800^2 ∧
    v (-2) 2 0 + act rotor (v (-2) 2 0) + act rotor (act rotor (v (-2) 2 0)) = 0 ∧
    (-2:ℤ)+(-2)+(-2) = -6 := by
  refine ⟨by decide,by decide,by decide,?_,by decide⟩
  simpa using (balanced (-2) (-2) (-2)).mpr ⟨rfl,rfl⟩

theorem collision :
    941*1067+540000=1073*1439 ∧ 1073*1439+540000=1411*1477 ∧
    1007*1061+540000=1073*1499 ∧ 1073*1499+540000=1439*1493 ∧
    3*540000=2*900^2 := by
  decide

theorem family (n j p q h : ℕ) (hn : n%3≠0) (hh : h%3≠0) :
    (3*2^j)*q ≠ (3*2^j)*p + 2*n^2*h := by
  intro e
  have z : 3 ∣ 2*n^2*h := by
    apply (Nat.dvd_add_right (show 3 ∣ 3*2^j*p by exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp
    rw [← e]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have pr : Nat.Prime 3 := by decide
  rcases pr.dvd_mul.mp z with x|x
  · rcases pr.dvd_mul.mp x with y|y
    · omega
    · exact hn (Nat.dvd_iff_mod_eq_zero.mp (pr.dvd_of_dvd_pow y))
  · exact hh (Nat.dvd_iff_mod_eq_zero.mp x)

open ArithmeticFunction
def term (a b : ℕ) : ℂ := (moebius a : ℂ)*(moebius b : ℂ)*AxisDepth.strip 1800 a b

theorem weights :
    term 1867 2495 + term 2495 1867 = -2 ∧
    term 2515 2711 + term 2711 2515 = -2 ∧
    term 2935 3059 + term 3059 2935 = -2 := by
  have h : moebius 3059 = -1 := by
    rw [show (3059:ℕ) = 7*(19*23) by decide,
        isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 7 (19*23) by decide),
        isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 19 23 by decide),
        moebius_apply_prime (show Nat.Prime 7 by decide),
        moebius_apply_prime (show Nat.Prime 19 by decide),
        moebius_apply_prime (show Nat.Prime 23 by decide)]
    norm_num
  have pair (r : ℕ) (hp : Nat.Prime r) (hc : Nat.Coprime 5 r) : moebius (5*r) = 1 := by
    rw [isMultiplicative_moebius.map_mul_of_coprime hc,
      moebius_apply_prime (show Nat.Prime 5 by decide),moebius_apply_prime hp]
    norm_num
  have h1 : moebius 2495 = 1 := pair 499 (by norm_num) (by decide)
  have h2 : moebius 2515 = 1 := pair 503 (by norm_num) (by decide)
  have h3 : moebius 2935 = 1 := pair 587 (by norm_num) (by decide)
  norm_num [term,AxisDepth.strip,h,h1,h2,h3,
    moebius_apply_prime (show Nat.Prime 1867 by norm_num),
    moebius_apply_prime (show Nat.Prime 2711 by norm_num)]

theorem sites :
    [1867,2495,2515,2711,2935,3059].Nodup ∧
    ∀ a ∈ [1867,2495,2515,2711,2935,3059], 1800 < a ∧ a^2 ≤ 3*1800^2 ∧ Nat.Coprime a 6 := by
  decide

end SpinOrbit
#print axioms SpinOrbit.weights
#print axioms SpinOrbit.sites
#print axioms SpinOrbit.common
#print axioms SpinOrbit.witness
#print axioms SpinOrbit.collision
#print axioms SpinOrbit.family
#print axioms SpinOrbit.farey
#print axioms SpinOrbit.address
#print axioms SpinOrbit.lift
#print axioms SpinOrbit.compose
#print axioms SpinOrbit.sign
#print axioms SpinOrbit.cycle
#print axioms SpinOrbit.spin
#print axioms SpinOrbit.average
#print axioms SpinOrbit.balanced
#print axioms SpinOrbit.third
#print axioms SpinOrbit.sparse
#print axioms SpinOrbit.separate
