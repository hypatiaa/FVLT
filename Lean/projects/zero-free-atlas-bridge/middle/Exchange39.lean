import Boundary39
open Finset
namespace PrimitiveAtlas
open scoped Classical
noncomputable section
def firstSwap : List (ℕ → ℕ) → ℕ → ℕ
  | [], n => n
  | f :: fs, n => if f n = n then firstSwap fs n else f n

def goodList (w : ℕ → ℂ) (fs : List (ℕ → ℕ)) :=
  (∀ f ∈ fs, Function.Involutive f ∧ ∀ n, f n ≠ n → w (f n) = -w n) ∧
  ∀ f ∈ fs, ∀ g ∈ fs, Function.Commute f g

theorem firstLaw {w : ℕ → ℂ} {fs : List (ℕ → ℕ)} (h : goodList w fs) (n : ℕ) :
    firstSwap fs (firstSwap fs n) = n ∧
      (firstSwap fs n ≠ n → w (firstSwap fs n) = -w n) ∧
      ∀ g : ℕ → ℕ, (∀ f ∈ fs, Function.Commute g f) → g n = n →
        g (firstSwap fs n) = firstSwap fs n := by
  induction fs with
  | nil => simp [firstSwap]
  | cons f fs ih =>
    have m : f ∈ f::fs := by simp
    have hf := h.1 f m
    have ht := ih ⟨fun u hu => h.1 u (by simp [hu]),
      fun u hu v hv => h.2 u (by simp [hu]) v (by simp [hv])⟩
    by_cases e : f n = n
    · have keep := ht.2.2 f (fun u hu => h.2 f m u (by simp [hu])) e
      simp only [firstSwap,e,ite_true,keep]
      exact ⟨ht.1,ht.2.1,fun g hg => ht.2.2 g (fun u hu => hg u (by simp [hu]))⟩
    · simp only [firstSwap,e,hf.1 n,Ne.symm e,ite_false]
      refine ⟨trivial,hf.2 n,?_⟩
      intro g hg gn
      exact (hg f m n).trans (congrArg f gn)

def survivors (fs : List (ℕ → ℕ)) (s : Finset ℕ) :=
  s.filter fun n => firstSwap fs n = n ∨ firstSwap fs n ∉ s

theorem residual {w : ℕ → ℂ} {fs : List (ℕ → ℕ)} (h : goodList w fs) (s : Finset ℕ) :
    ∑ n ∈ s, w n = ∑ n ∈ survivors fs s, w n := by
  let t := s \ survivors fs s
  have test (n : ℕ) : n ∈ t ↔ n ∈ s ∧ firstSwap fs n ≠ n ∧ firstSwap fs n ∈ s := by
    simp [t,survivors]
    tauto
  have maps (n : ℕ) (hn : n ∈ t) : firstSwap fs n ∈ t := by
    obtain ⟨m,e,r⟩ := (test n).mp hn
    rw [test,(firstLaw h n).1]
    exact ⟨r,e.symm,m⟩
  have re : ∑ n ∈ t, w (firstSwap fs n) = ∑ n ∈ t, w n := by
    apply sum_bij (fun n _ => firstSwap fs n) maps
    · intro i _ j _ e
      rw [← (firstLaw h i).1,← (firstLaw h j).1,e]
    · exact fun n hn => ⟨_,maps n hn,(firstLaw h n).1⟩
    · intros; rfl
  have zz : ∑ n ∈ t, w n = 0 := by
    have e : ∑ n ∈ t, w (firstSwap fs n) = ∑ n ∈ t, -w n :=
      sum_congr rfl fun n hn => (firstLaw h n).2.1 ((test n).mp hn).2.1
    rw [re,sum_neg_distrib] at e
    exact neg_eq_self.mp e.symm
  rw [← sum_sdiff (show survivors fs s ⊆ s from filter_subset _ _),zz,zero_add]
def primeSwap (a b n : ℕ) : ℕ :=
  if a ∣ n ∧ ¬ b ∣ n then b*(n/a)
  else if b ∣ n ∧ ¬ a ∣ n then a*(n/b) else n

def active (q X : ℕ) := (live X).filter fun n => n.Coprime q

theorem trapped {a b q X : ℕ} (fs : List (ℕ → ℕ)) :
    exits a b q X ⊆ survivors (primeSwap a b :: fs) (active q X) := by
  intro n hn
  obtain ⟨hl,c,d,e,h⟩ := mem_filter.mp hn
  have u := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hl).1).1).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hl,c⟩,Or.inr ?_⟩
  have ne : primeSwap a b n ≠ n := by simp only [primeSwap,d,e,not_false_eq_true,and_self,ite_true];omega
  simp only [firstSwap,ne,ite_false]
  simp only [primeSwap,d,e,not_false_eq_true,and_self,ite_true]
  intro ha
  exact (not_le.mpr h) (mem_Ioc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1).2

theorem fixedHead {a b q : ℕ} (pa : a.Prime) (pb : b.Prime) (pq : q.Prime)
    (ha : 150 ≤ a) (hab : a < b) (hq : 150 ≤ q) (hne : a ≠ q)
    (k : ℕ) (hk : 0 < k) :
    ∃ X ≥ k, ∀ fs : List (ℕ → ℕ),
      X ≤ 4225*a*b*(survivors (primeSwap a b :: fs) (active q X)).card := by
  obtain ⟨X,l,h⟩ := boundary pa pb pq ha hab hq hne k hk
  exact ⟨X,l,fun fs => h.trans (Nat.mul_le_mul_left _ (card_le_card (trapped fs)))⟩
#print axioms fixedHead
#print axioms residual
end
end PrimitiveAtlas
