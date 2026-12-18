import Std
namespace RouteWitness
set_option maxHeartbeats 4000000
def clock : Nat → List Nat → Nat
  | _, [] => 0
  | x, p::ps => x + clock (x*p) ps
def valid (n : Nat) (xs : List Nat) : Bool :=
  xs.prod == n && xs.all (fun p => [2,3,5,7,11,13].contains p)
def readAt (xs : List Nat) (i : Fin 11) := clock 1 (xs.take i.val)

def A := [2,3,7,5]
def B := [5,3,2,7]
theorem example210 : valid 210 A = true ∧ valid 210 B = true ∧ A ≠ B ∧
    clock 1 A = 51 ∧ clock 1 B = 51 := by decide +kernel

theorem endpoint_only {α : Type} (obs : Nat → α) (decode : α → List Nat) :
    ¬ (decode (obs (clock 1 A)) = A ∧ decode (obs (clock 1 B)) = B) := by
  rintro ⟨ha,hb⟩
  exact example210.2.2.1 (ha.symm.trans hb)

def C := [2,2,2,3,3,5,2]
def D := [5,3,2,2,2,2,3]
theorem example720 : valid 720 C = true ∧ valid 720 D = true ∧ C ≠ D ∧
    clock 1 C = 471 ∧ clock 1 D = 471 ∧ readAt C 2 ≠ readAt D 2 := by decide +kernel

def Separates (i j k : Fin 11) := ∀ a b : List Nat,
  valid 720720 a = true → valid 720720 b = true →
  clock 1 a = clock 1 b → readAt a i = readAt b i →
  readAt a j = readAt b j → readAt a k = readAt b k → a = b

def needs (a b : List Nat) (u : Nat) :=
  valid 720720 a = true ∧ valid 720720 b = true ∧ a ≠ b ∧ clock 1 a = clock 1 b ∧
  ∀ i : Fin 11, readAt a i ≠ readAt b i → i.val = u ∨ i.val = u+1

theorem hit {i j k : Fin 11} (h : Separates i j k) (a b : List Nat) (u : Nat)
    (w : needs a b u) :
    (i.val = u ∨ i.val = u+1) ∨ (j.val = u ∨ j.val = u+1) ∨ (k.val = u ∨ k.val = u+1) := by
  obtain ⟨ha,hb,ne,e,f⟩ := w
  by_cases hi : readAt a i = readAt b i
  · by_cases hj : readAt a j = readAt b j
    · exact .inr (.inr (f k (fun hk => ne (h a b ha hb e hi hj hk))))
    · exact .inr (.inl (f j hj))
  · exact .inl (f i hi)

theorem three_insufficient (i j k : Fin 11) : ¬ Separates i j k := by
  intro h
  have w0 := hit h [2,7,11,5,3,2,2,3,2,13] [5,11,2,7,3,2,2,3,2,13] 2 (by unfold needs; decide +kernel)
  have w1 := hit h [2,2,2,3,7,5,2,3,11,13] [2,2,5,3,2,7,2,3,11,13] 4 (by unfold needs; decide +kernel)
  have w2 := hit h [2,2,2,2,3,13,7,11,3,5] [2,2,2,2,7,11,3,13,3,5] 6 (by unfold needs; decide +kernel)
  have w3 := hit h [2,2,2,2,3,5,3,13,7,11] [2,2,2,2,3,5,7,11,3,13] 8 (by unfold needs; decide +kernel)
  omega
#print axioms example210
#print axioms endpoint_only
#print axioms example720
#print axioms three_insufficient
end RouteWitness
