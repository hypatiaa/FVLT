import FVLT.StageComparison
namespace FVLT.PrimeBoundary.Hierarchy.Constructible.Bridge
open Discipline SetFormula FVLT.PrimeBoundary.Hierarchy.Arith
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def subT (r : ℕ → ℕ) : HTerm → HTerm
 | .var i => .var (r i)
 | .const x => .const x

def sub : SetFormula → (ℕ → ℕ) → ℕ → SetFormula
 | .equal s t,r,_ => .equal (subT r s) (subT r t)
 | .mem s t,r,_ => .mem (subT r s) (subT r t)
 | .neg p,r,k => .neg (sub p r k)
 | .disj p q,r,k => .disj (sub p r k) (sub q r k)
 | .some i p,r,k => .some k (sub p (Function.update r i k) (k+1))

lemma st (r : ℕ → ℕ) (v : Env) (t : HTerm) :
    evalTerm v (subT r t) = evalTerm (fun i => v (r i)) t := by cases t <;> rfl

lemma sub_ok (p : SetFormula) (r : ℕ → ℕ) (k : ℕ) (v : Env) (h : ∀ i, r i < k) :
    sat v (sub p r k) ↔ sat (fun i => v (r i)) p := by
  induction p generalizing r k v with
  | equal s t | mem s t => simp only [sub,sat,st]
  | neg p ih => exact not_congr (ih r k v h)
  | disj p q ih jh => exact or_congr (ih r k v h) (jh r k v h)
  | some i p ih =>
    simp only [sub,sat]
    apply exists_congr; intro x
    rw [ih _ _ _ (by intro j; specialize h j; simp [Function.update]; split <;> omega)]
    apply Iff.of_eq; congr 1; funext j
    by_cases e : j = i
    · subst j; simp
    · simp [e,(h j).ne]

def bit (i j : ℕ) := sub (transArith (bitF 0 1)) (fun t => if t = 0 then i else j) (i+j+1)
lemma bit_ok (v : Env) (i j m n : ℕ) (a : v i = c m) (b : v j = c n) :
    sat v (bit i j) ↔ hfMem m n := by
  unfold bit
  rw [sub_ok _ _ _ _ (by intro t; split <;> omega)]
  have e : (fun t : ℕ => v (if t = 0 then i else j)) = coded (fun t => if t = 0 then m else n) := by
    funext t; by_cases e : t = 0 <;> simp [coded,a,b,e]
  rw [e, ← holds_transArith,bitF_iff]; rfl

def valid (g : ℕ) := ∀ a x, edge g a x →
  (∃ n, a = c n) ∧
  (∀ y, hfMem y x → ∃ b, edge g b y ∧ ∃ k, b = c k) ∧
  (∀ b, (∃ k, b = c k) → (sat (fun i => if i = 0 then b else a) (bit 0 1) ↔
    ∃ y, hfMem y x ∧ edge g b y))

lemma bits (k n : ℕ) : sat (fun i => if i = 0 then c k else c n) (bit 0 1) ↔ hfMem k n :=
  bit_ok _ _ _ _ _ rfl rfl

lemma sound (g : ℕ) (h : valid g) (x a : ℕ) (e : edge g a x) : a = c x := by
  induction x using Nat.strong_induction_on generalizing a with
  | _ x ih =>
    obtain ⟨⟨n,rfl⟩,f,t⟩ := h a x e
    apply congrArg c; apply hf_ext; intro k
    rw [← bits,t (c k) ⟨k,rfl⟩]
    constructor
    · rintro ⟨y,hy,ey⟩
      have eq := ordinalCode_injective (ih y (hfMem_lt hy) _ ey)
      exact eq.symm ▸ hy
    · intro hk
      obtain ⟨b,eb,_⟩ := f k hk
      exact ⟨k,hk,ih k (hfMem_lt hk) b eb ▸ eb⟩

lemma witness (x : ℕ) : ∃ g, valid g ∧ edge g (c x) x := by
  refine ⟨graph id x, ?_, (edge_graph ..).mpr ⟨x,le_rfl,rfl,rfl⟩⟩
  intro a z e
  obtain ⟨n,hn,rfl,rfl⟩ := (edge_graph ..).mp e
  change (∃ m, c n = c m) ∧ _
  refine ⟨⟨n,rfl⟩,?_,?_⟩
  · intro y hy
    exact ⟨c y,(edge_graph ..).mpr ⟨y,(hfMem_lt hy).le.trans hn,rfl,rfl⟩,y,rfl⟩
  · rintro _ ⟨k,rfl⟩
    rw [bits]
    constructor
    · intro hk; exact ⟨k,hk,(edge_graph ..).mpr ⟨k,(hfMem_lt hk).le.trans hn,rfl,rfl⟩⟩
    · rintro ⟨y,hy,ey⟩
      obtain ⟨j,_,eq,rfl⟩ := (edge_graph ..).mp ey
      exact ordinalCode_injective eq ▸ hy

def checkF := allF 3 (allF 4 (impl (edgeF 2 3 4)
  (both (ordF 3) (both
    (allF 5 (impl (inside 5 4) (.some 6 (both (edgeF 2 6 5) (ordF 6)))))
    (allF 6 (impl (ordF 6) (iffF
      (sub (bit 0 1) (fun t => if t = 0 then 6 else 3) 7)
      (.some 5 (both (inside 5 4) (edgeF 2 6 5))))))))))
lemma check_ok (v : Env) : sat v checkF ↔ valid (v 2) := by
  have h : ∀ t : ℕ, (if t = 0 then 6 else 3) < (7 : ℕ) := by intro t; split <;> decide
  simp only [checkF,sAll,sImpl,sBoth,sIff,sEdge,sOrd,sMem,sat,sub_ok _ _ _ _ h,
    valid,Function.update_self]
  simp only [apply_ite (Function.update _ 6 _)]
  simp only [Function.update_self, Function.update_of_ne (by decide : (3:ℕ) ≠ 6)]
  simp (disch := decide) only [Function.update_of_ne,Function.update_self]

def rawF := SetFormula.some 2 (both checkF (edgeF 2 1 0))
lemma raw_ok (v : Env) : sat v rawF ↔ v 1 = c (v 0) := by
  simp only [rawF,sat,sBoth,check_ok,sEdge]
  simp [Function.update]
  constructor
  · rintro ⟨g,h,e⟩; exact sound g h _ _ e
  · intro e; rw [e]; exact witness _

lemma raw_exists (x : ℕ) : ∃! y, sat (fun i => if i = 0 then x else y) rawF := by
  simp [raw_ok]

theorem rawCodeEquivalence : RawCodeEquivalence := by
  rintro A ⟨p,h⟩
  refine ⟨SetFormula.some 1 (both rawF (sub p (fun _ => 1) 2)),fun n => ?_⟩
  rw [h]
  simp [sat,sBoth,raw_ok,sub_ok p (fun _ => 1) 2 _ (by intro; decide),Function.update,c]

theorem domains : Sω1 = L1 := rawCodeEquivalence_iff.mp rawCodeEquivalence

end
end FVLT.PrimeBoundary.Hierarchy.Constructible.Bridge
