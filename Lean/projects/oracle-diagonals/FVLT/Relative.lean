import Mathlib.Computability.RecursiveIn

/-! Total oracle computations, represented by Mathlib's Nat.RecursiveIn. -/
namespace FVLT.Oracle
open Nat
open scoped Classical
noncomputable section
abbrev RealSet := Set ℕ
abbrev Fn := ℕ → ℕ
abbrev L (n : ℕ) := (unpair n).1
abbrev R (n : ℕ) := (unpair n).2
def bit (p : Prop) : ℕ := if p then 1 else 0
def bits (X : RealSet) (n : ℕ) := bit (n ∈ X)
def ask (X : RealSet) (n : ℕ) : Part ℕ := Part.some (bits X n)
def C (X : RealSet) (f : Fn) := Nat.RecursiveIn {ask X} (fun n => Part.some (f n))
def Red (A X : RealSet) := C X (bits A)
def D (X : RealSet) (p : ℕ → Prop) := C X (fun n => bit (p n))

variable {X Y A : RealSet} {f g h k : Fn} {p q : ℕ → Prop}
theorem C.congr (hf : C X f) (e : ∀ n, f n = g n) : C X g := funext e ▸ hf
theorem C.lift (hf : C X f) (hx : Red X Y) : C Y f := by
  apply Nat.RecursiveIn.subst hf
  rintro _ (rfl : _ = ask X)
  exact hx
theorem C.query (X : RealSet) : C X (bits X) := Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
theorem C.const (n : ℕ) : C X (fun _ => n) := (Nat.Primrec.const n).recursiveIn
theorem C.input : C X (fun n => n) := Nat.Primrec.id.recursiveIn
theorem C.left : C X L := Nat.RecursiveIn.left
theorem C.right : C X R := Nat.RecursiveIn.right
theorem C.comp (hf : C X f) (hg : C X g) : C X (fun n => f (g n)) :=
  (Nat.RecursiveIn.comp hf hg).of_eq_tot fun _ => by simp
theorem C.pair (hf : C X f) (hg : C X g) : C X (fun n => Nat.pair (f n) (g n)) :=
  (Nat.RecursiveIn.pair hf hg).of_eq_tot fun _ => by simp; exact ⟨⟨trivial,trivial⟩,rfl⟩
theorem C.bin {b : ℕ → ℕ → ℕ} (hb : Primrec₂ b) (hf : C X f) (hg : C X g) :
    C X (fun n => b (f n) (g n)) := by
  have H : C X (Nat.unpaired b) := (Primrec₂.unpaired'.mpr hb).recursiveIn
  exact (H.comp (hf.pair hg)).congr fun n => by simp [Nat.unpaired]
theorem C.add (hf : C X f) (hg : C X g) : C X (fun n => f n + g n) := C.bin Primrec.nat_add hf hg
theorem C.sub (hf : C X f) (hg : C X g) : C X (fun n => f n - g n) := C.bin Primrec.nat_sub hf hg
theorem C.div (hf : C X f) (d : ℕ) : C X (fun n => f n / d) := C.bin Primrec.nat_div hf (.const d)
theorem C.mod (hf : C X f) (d : ℕ) : C X (fun n => f n % d) := C.bin Primrec.nat_mod hf (.const d)
theorem C.test (hf : C X f) (hg : C X g) (hh : C X h) (hk : C X k) :
    C X (fun n => if f n = g n then h n else k n) := by
  have B : Primrec₂ (fun a b : ℕ => if L a = R a then L b else R b) := by
    have l := Primrec.fst.comp Primrec.unpair
    have r := Primrec.snd.comp Primrec.unpair
    exact Primrec.ite (Primrec.eq.comp (l.comp Primrec.fst) (r.comp Primrec.fst))
      (l.comp Primrec.snd) (r.comp Primrec.snd)
  exact (C.bin B (hf.pair hg) (hh.pair hk)).congr fun n => by simp [L,R]
theorem C.eq (hf : C X f) (hg : C X g) : D X (fun n => f n = g n) := by
  exact (hf.test hg (.const 1) (.const 0)).congr fun _ => by simp [bit]
theorem C.lt (hf : C X f) (hg : C X g) : D X (fun n => f n < g n) := by
  exact (((hf.add (.const 1)).sub hg).test (.const 0) (.const 1) (.const 0)).congr
    fun _ => by simp [bit, Nat.sub_eq_zero_iff_le, Nat.succ_le_iff]
theorem D.ite (hp : D X p) (hf : C X f) (hg : C X g) [DecidablePred p] :
    C X (fun n => if p n then f n else g n) := by
  unfold D at hp
  exact (hp.test (.const 1) hf hg).congr fun n => by by_cases a : p n <;> simp [a,bit]
theorem D.and (hp : D X p) (hq : D X q) : D X (fun n => p n ∧ q n) := by
  unfold D at hq ⊢
  exact (hp.ite hq (.const 0)).congr fun n => by by_cases a : p n <;> simp [a,bit]
theorem D.or (hp : D X p) (hq : D X q) : D X (fun n => p n ∨ q n) := by
  unfold D at hq ⊢
  exact (hp.ite (.const 1) hq).congr fun n => by by_cases a : p n <;> simp [a,bit]
theorem D.not (hp : D X p) : D X (fun n => ¬p n) := by
  unfold D
  exact (hp.ite (.const 0) (.const 1)).congr fun n => by by_cases a : p n <;> simp [a,bit]
theorem D.congr (hp : D X p) (he : ∀ i, p i ↔ q i) : D X q :=
  (show p = q from funext fun i => propext (he i)) ▸ hp
theorem C.mem (hf : C X f) (ha : Red A X) : D X (fun n => f n ∈ A) :=
  C.comp ha hf

theorem search {P : ℕ → ℕ → Prop} (d : D X (fun z => P (L z) (R z)))
    (tot : ∀ n, ∃ m, P n m) :
    ∃ f, C X f ∧ ∀ n, P n (f n) ∧ ∀ m < f n, ¬ P n m := by
  let f := fun n => Nat.find (tot n)
  have ok (n) : P n (f n) := Nat.find_spec (tot n)
  have least (n) : ∀ m < f n, ¬ P n m := fun _ h => Nat.find_min (tot n) h
  refine ⟨f,?_,fun n => ⟨ok n,least n⟩⟩
  have v := d.ite (C.const 0) (C.const 1)
  apply (Nat.RecursiveIn.rfind v).of_eq_tot
  intro n
  apply Nat.mem_rfind.mpr
  constructor
  · simp [L,R,ok]
  · intro m hm
    simp [L,R,least n m hm]

theorem iterate (start : ℕ) (step : ℕ → ℕ → ℕ)
    (hs : C X (fun z => step (L z) (R z))) :
    C X (Nat.rec (motive := fun _ => ℕ) start step) := by
  let a := Nat.rec (motive := fun _ => ℕ) start step
  have h : C X (fun z => a (R z)) := by
    apply (Nat.RecursiveIn.prec (C.const start) (hs.comp C.right)).of_eq_tot
    intro z
    obtain ⟨i,j,rfl⟩ := Nat.pair_unpair z ▸ (show ∃ i j, Nat.pair i j = Nat.pair (L z) (R z)
      from ⟨_,_,rfl⟩)
    simp only [R,Nat.unpair_pair]
    induction j with
    | zero => exact Part.mem_some _
    | succ j ih =>
      exact Part.mem_bind_iff.mpr ⟨_,ih,by simp [L,a]⟩
  exact (h.comp ((C.const 0).pair C.input)).congr fun n => by simp [R,a]
end
end FVLT.Oracle
