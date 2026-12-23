import Sieve43
namespace Same
def A (l r q : Int) := 2*l*l+2*r*r-q
def B (l r q : Int) := (l+r)*(l+r)-q
structure Row where
 l : Int
 r : Int
 q : Int
 floorGap : Int
def valid (v : Row) := 0 ≤ v.floorGap ∧ v.floorGap ≤ v.l-v.r ∨
                       0 ≤ v.floorGap ∧ v.floorGap ≤ v.r-v.l
def sum (f : Row → Int) (vs : List Row) := (vs.map f).sum
def raw (v : Row) := A v.l v.r v.q
def signed (v : Row) := B v.l v.r v.q
def credit (v : Row) := v.floorGap*v.floorGap

theorem masked (vs : List Row) (h : ∀ v ∈ vs, valid v) :
    sum signed vs ≤ sum raw vs - sum credit vs := by
  induction vs with
  | nil => simp [sum]
  | cons v vs ih =>
    have hv := h v (by simp)
    have step := ih (fun w hw => h w (by simp [hw]))
    have one : signed v + credit v ≤ raw v := by
      unfold signed B credit raw A
      rcases hv with ⟨hp,hd⟩|⟨hp,hd⟩
      · have hh := Int.mul_le_mul hd hd hp (by omega)
        have he : (v.l-v.r)*(v.l-v.r)+(v.l+v.r)*(v.l+v.r)=2*v.l*v.l+2*v.r*v.r := by grind
        omega
      · have hh := Int.mul_le_mul hd hd hp (by omega)
        have he : (v.r-v.l)*(v.r-v.l)+(v.l+v.r)*(v.l+v.r)=2*v.l*v.l+2*v.r*v.r := by grind
        omega
    simp only [sum,List.map_cons,List.sum_cons] at step ⊢
    omega

def unit (z : Int) := z=1 ∨ z= -1
def rough (n : Nat) := n%2 ≠ 0 ∧ n%3 ≠ 0 ∧ n%5 ≠ 0 ∧ n%7 ≠ 0 ∧
  ∀ p : Nat, 11 ≤ p → Nat.Coprime p 7350 → ¬ p*p ∣ n
structure Laws (w : Nat → Int) : Prop where
 live : ∀ n, rough n → unit (w n)
 drop : ∀ n, n%2=0 ∨ n%3=0 ∨ n%49=0 → w n = 0
 five : ∀ n, rough n → w (5*n) = -w n

theorem bundleR (i : Nat) (hi : Sieve.bundle i) :
    rough (1470*i+397) ∧ rough (1470*i+401) ∧ rough (1470*i+403) ∧
    rough (7350*i+2003) ∧ rough (7350*i+2011) := by
  have cv : ∀ p : Nat, Nat.Coprime p 7350 → Nat.Coprime p 1470 := by
    intro p hp
    change Nat.Coprime p (1470*5) at hp
    exact hp.coprime_mul_right_right
  obtain ⟨a,b,c,d,e⟩ := hi
  unfold rough
  exact ⟨⟨by omega,by omega,by omega,by omega, fun p h hc => a p h (cv p hc)⟩,
    ⟨by omega,by omega,by omega,by omega, fun p h hc => b p h (cv p hc)⟩,
    ⟨by omega,by omega,by omega,by omega, fun p h hc => c p h (cv p hc)⟩,
    ⟨by omega,by omega,by omega,by omega,d⟩,⟨by omega,by omega,by omega,by omega,e⟩⟩

def F (t : Nat) := (t+5)/6 + (t+1)/6
def D (t : Nat) : Int := (F t : Int) - F (t/2)
def K (t : Nat) := D (t/3)+D (t/2)-5*D (t/6)
def X (h : Nat) := (h*h+2)/3
theorem edge {d e h : Nat} (big : 400 ≤ h) (lo : h ≤ d+12) (de : d<e) (eh : e≤h) :
    h < d*e ∧ K (6*X h/(d*e))=1 := by
  have lb := Nat.mul_le_mul (show h-12 ≤ d by omega) (show h-12 ≤ e by omega)
  have ub := Nat.mul_le_mul (show d≤h by omega) eh
  have ex : (h-12)*(h-12)+24*h = h*h+144 := by
    have h' : h = (h-12)+12 := by omega
    generalize h-12 = t at *
    rw [h']; grind
  have large := Nat.mul_le_mul_right h big
  have hx : 2*(d*e) ≤ 6*X h := by unfold X; omega
  have hy : 6*X h < (2+1)*(d*e) := by unfold X; omega
  exact ⟨by omega, by rw [Nat.div_eq_of_lt_le hx hy]; decide⟩

def entry (w : Nat → Int) (x d e : Nat) := w d * w e * K (6*x/(d*e))

def witness (w : Nat → Int) (x h d a : Nat) :=
  h*h ≤ 3*x ∧ 3*x < (h+1)*(h+1) ∧ 0 < d ∧ d < a ∧ a < h ∧
  ∃ z : Int, unit z ∧ B z z 2 = 2 ∧ A z z 2 = 2 ∧
    ∀ e, d < e → e ≤ h → h < d*e ∧ entry w x d e = (if e=a ∨ e=h then z else 0)

theorem build {w : Nat → Int} {d a h : Nat} (big : 400 ≤ h) (lo : h ≤ d+12)
    (da : d<a) (ah : a<h) (ud : unit (w d)) (ua : unit (w a)) (eq : w a = w h)
    (zeros : ∀ e, d < e → e ≤ h → e ≠ a → e ≠ h → w e = 0) :
    witness w (X h) h d a := by
  have hx : (h+1)*(h+1) = h*h+2*h+1 := by grind
  have uz : unit (w d * w a) := by
    rcases ud with hd|hd <;> rcases ua with ha|ha <;> rw [hd,ha] <;> unfold unit <;> decide
  refine ⟨by unfold X; omega,by unfold X; omega,by omega,da,ah,w d*w a,uz,?_,?_,?_⟩
  · rcases uz with h'|h' <;> rw [h'] <;> decide
  · rcases uz with h'|h' <;> rw [h'] <;> decide
  intro e de eh
  obtain ⟨ne,val⟩ := edge big lo de eh
  refine ⟨ne,?_⟩
  unfold entry
  rw [val,Int.mul_one]
  split
  · rename_i same
    rcases same with rfl|rfl
    · rfl
    · rw [eq]
  · rw [zeros e de eh (by omega) (by omega),Int.mul_zero]

theorem recurring (w : Nat → Int) (hw : Laws w) (k : Nat) :
    ∃ x h d a, k ≤ x ∧ witness w x h d a := by
  obtain ⟨i,ki,good⟩ := Sieve.plenty k
  obtain ⟨ra,rb,rc,rd,re⟩ := bundleR i good
  have large : ∀ h : Nat, 400 ≤ h → i ≤ h → k ≤ X h := by
    intro h hh hi
    have := Nat.mul_le_mul_right h hh
    unfold X; omega
  have u := hw.live _ rb
  have v := hw.live _ rc
  have z := hw.live _ re
  have f := hw.five _ rb
  have g := hw.five _ rc
  rw [show 5*(1470*i+401) = 7350*i+2005 by omega] at f
  rw [show 5*(1470*i+403) = 7350*i+2015 by omega] at g
  by_cases eq : w (1470*i+401) = w (1470*i+403)
  · refine ⟨_,1470*i+403,1470*i+397,1470*i+401,large _ (by omega) (by omega),
      build (by omega) (by omega) (by omega) (by omega) (hw.live _ ra) u eq ?_⟩
    intro e h1 h2 h3 h4; apply hw.drop; by_cases hh : e = 7350*i+2009 <;> first | (subst e; right; right; omega) | omega
  by_cases eq2 : w (7350*i+2005) = w (7350*i+2011)
  · have uu : unit (w (7350*i+2005)) := by unfold unit at *; omega
    refine ⟨_,7350*i+2011,7350*i+2003,7350*i+2005,large _ (by omega) (by omega),
      build (by omega) (by omega) (by omega) (by omega) (hw.live _ rd) uu eq2 ?_⟩
    intro e h1 h2 h3 h4; apply hw.drop; by_cases hh : e = 7350*i+2009 <;> first | (subst e; right; right; omega) | omega
  have eq3 : w (7350*i+2011) = w (7350*i+2015) := by unfold unit at *; omega
  have uu : unit (w (7350*i+2005)) := by unfold unit at *; omega
  refine ⟨_,7350*i+2015,7350*i+2005,7350*i+2011,large _ (by omega) (by omega),
      build (by omega) (by omega) (by omega) (by omega) uu z eq3 ?_⟩
  intro e h1 h2 h3 h4; apply hw.drop; by_cases hh : e = 7350*i+2009 <;> first | (subst e; right; right; omega) | omega

#print axioms masked
#print axioms recurring
end Same


