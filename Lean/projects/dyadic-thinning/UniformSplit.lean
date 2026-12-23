import Init
def F (t : Nat) : Int := ↑((t+5)/6 + (t+1)/6)
def D (t : Nat) := F t - F (t/2)
def K (t : Nat) := D (t/3) + D (t/2) - 5*D (t/6)
def mu (n : Nat) : Int :=
  let divs := (List.range (n+1)).filter fun d => d > 1 && n % d == 0
  if n%2 == 0 || n%3 == 0 || divs.any (fun d => n%(d*d) == 0) then 0
  else (-1 : Int) ^ (divs.filter fun d => !(divs.any fun e => e < d && d%e == 0)).length
def B (x : Nat) : Int :=
  let h := ((List.range (3*x+1)).filter fun a => a*a ≤ 3*x).length - 1
  let ds := (List.range (h+1)).filter fun d => mu d != 0
  (ds.map fun d =>
    let row := (ds.filter fun e => d < e && h < d*e).map fun e =>
      mu d * mu e * K ((6*x/(d*e))%72)
    row.sum * row.sum - (row.map fun a => a*a).sum).sum

def raw (v : List Int) := v.sum*v.sum - (v.map fun z => z*z).sum
def pos (v : List Int) : Int := ↑(raw v).toNat
def phase (v : List Int) : Int :=
  let w := v.filter (· != 0)
  let n := w.length / 2
  let l := (w.take n).sum
  let r := (w.drop n).sum
  if n = 0 then 0 else Int.ofNat (2*l*l+2*r*r-(v.map fun z => z*z).sum).toNat

theorem trim (v : List Int) :
    (v.filter (· != 0)).sum = v.sum ∧
    ((v.filter (· != 0)).map fun z => z*z).sum = (v.map fun z => z*z).sum := by
  induction v with
  | nil => simp
  | cons z v ih =>
    by_cases h : z = 0 <;> simp [h, ih.1, ih.2]

theorem sq (z : Int) : 0 ≤ z*z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -z := by omega
    have e : -z * -z = z*z := by grind
    exact e ▸ Int.mul_nonneg hn hn

theorem clip (l r q : Int) :
    ((l+r)*(l+r)-q).toNat ≤ (2*l*l+2*r*r-q).toNat := by
  have he : 2*l*l+2*r*r-q - ((l+r)*(l+r)-q) = (l-r)*(l-r) := by grind
  have hp := sq (l-r)
  omega

theorem rowBound (v : List Int) : pos v ≤ phase v := by
  unfold pos phase raw
  obtain ⟨hs,hq⟩ := trim v
  generalize v.filter (· != 0) = w at *
  dsimp only
  split
  · rename_i h
    have hw : w.length < 2 := by omega
    cases w with
    | nil => simp at hs hq; simp [← hs, ← hq]
    | cons a t =>
      cases t with
      | nil => simp at hs hq; simp [← hs, ← hq]
      | cons b u => simp at hw; omega
  · let n := w.length / 2
    have he := congrArg List.sum (List.take_append_drop n w)
    rw [List.sum_append, hs] at he
    rw [← he]
    exact Int.ofNat_le.mpr (clip _ _ _)

def rows (x : Nat) : List (List Int) :=
  let h := ((List.range (3*x+1)).filter fun a => a*a ≤ 3*x).length - 1
  let ds := (List.range (h+1)).filter fun d => mu d != 0
  (ds.map fun d =>
    let row := (ds.filter fun e => d < e && h < d*e).map fun e =>
      mu d * mu e * K ((6*x/(d*e))%72)
    row)

def total (f : List Int → Int) (x : Nat) := ((rows x).map f).sum
theorem actual (x : Nat) : B x = total raw x := by
  simp [B,total,rows,List.map_map,Function.comp_def,raw]

theorem monoTotal (f g : List Int → Int) (h : ∀ v, f v ≤ g v) (x : Nat) :
    total f x ≤ total g x := by
  unfold total
  induction rows x with
  | nil => simp
  | cons a t ih => simp only [List.map_cons,List.sum_cons]; exact Int.add_le_add (h a) ih

def P (x : Nat) := (total phase x).toNat
def T (x : Nat) := (B x).toNat
def R (x : Nat) := (total pos x).toNat
theorem sandwich (x : Nat) : T x ≤ R x ∧ R x ≤ P x := by
  have h := monoTotal raw pos (fun v => by unfold pos; omega) x
  have g := monoTotal pos phase rowBound x
  unfold T R P
  rw [actual]
  omega

def Uniform (f : Nat → Nat) := ∀ k : Nat, 0 < k → ∃ C : Nat, ∀ x : Nat, 0 < x →
    f x ^ k ≤ C * x^(k+1)
theorem down {f g : Nat → Nat} (h : ∀ x, f x ≤ g x) (hg : Uniform g) : Uniform f := by
  intro k hk
  obtain ⟨c,hc⟩ := hg k hk
  exact ⟨c, fun x hx => Nat.le_trans (Nat.pow_le_pow_left (h x) k) (hc x hx)⟩

theorem transfer (h : Uniform P) : Uniform T :=
  down (fun x => Nat.le_trans (sandwich x).1 (sandwich x).2) h

def overhead (x : Nat) := (P x - R x) + (R x - T x)
theorem accounting (x : Nat) : P x = T x + overhead x := by
  unfold overhead
  have h := sandwich x
  omega

theorem criterion : Uniform P ↔ Uniform T ∧ Uniform overhead := by
  constructor
  · intro h
    exact ⟨transfer h, down (fun x => by have := accounting x; omega) h⟩
  · rintro ⟨ht,ho⟩ k hk
    obtain ⟨c,hc⟩ := ht k hk
    obtain ⟨d,hd⟩ := ho k hk
    refine ⟨2^k * (c+d), ?_⟩
    intro x hx
    rw [Nat.mul_assoc]
    have atx := accounting x
    by_cases h : T x ≤ overhead x
    · apply Nat.le_trans (Nat.pow_le_pow_left (show P x ≤ 2*overhead x by omega) k)
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (hd x hx) (Nat.mul_le_mul_right _ (by omega)))
    · apply Nat.le_trans (Nat.pow_le_pow_left (show P x ≤ 2*T x by omega) k)
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (hc x hx) (Nat.mul_le_mul_right _ (by omega)))

#print axioms rowBound
#print axioms actual
#print axioms sandwich
#print axioms transfer
#print axioms criterion
