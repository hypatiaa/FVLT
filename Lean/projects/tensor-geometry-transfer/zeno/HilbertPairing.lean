import ZenoPostulate4

namespace FVLT.HilbertPairing
open ZenoOfSidon

/-- The unique-line content of Hilbert's incidence requirement in this signature. -/
def UniqueJoin (L : LineSystem) : Prop :=
  ∀ p q : L.Pt, p ≠ q → ∃ l : L.Line, (L.On p l ∧ L.On q l) ∧
    ∀ k : L.Line, L.On p k → L.On q k → k = l

theorem uniqueJoin_iff (L : LineSystem) : UniqueJoin L ↔ L.NoSegmentSharing := by
  constructor
  · intro h i j p q ne pi qi pj qj
    obtain ⟨_, _, u⟩ := h p q ne
    exact (u i pi qi).trans (u j pj qj).symm
  · intro h p q ne
    obtain ⟨l, pl, ql⟩ := L.postulate1 p q
    exact ⟨l, ⟨pl, ql⟩, fun k pk qk => h k l p q ne pk qk pl ql⟩

theorem fork : ¬ UniqueJoin zenoYModel := by
  intro h
  have bad := (uniqueJoin_iff _).mp h .leftBranch .rightBranch .a .b
    (fun e => by cases e) trivial trivial trivial trivial
  cases bad

/- Four ordered configurations with one occurrence of each of two labels
in each factor. First and second slots are complementary. Each Bool gives
the first slot of one factor. This finite calculation does not import the
analytic degreewise projection. It uses twice the swap average over Nat. -/
abbrev Table := Bool → Bool → Nat
def direct : Table := fun a b => if a == b then 1 else 0
def crossed : Table := fun a b => direct a (!b)
def twiceAverage (x : Table) : Table := fun a b => x a b + x a (!b)
def simultaneous (x : Table) := ∀ a b, x (!a) (!b) = x a b
def independent (x : Table) := ∀ a b, x (!a) b = x a b ∧ x a (!b) = x a b

theorem paired_symmetry : simultaneous direct ∧ simultaneous crossed := by
  constructor <;> intro a b <;> cases a <;> cases b <;> rfl

theorem pairing_lost : direct ≠ crossed ∧
    ∀ a b, twiceAverage direct a b = 1 ∧ twiceAverage crossed a b = 1 := by
  constructor
  · intro h
    have e := congrFun (congrFun h false) false
    exact Nat.noConfusion e
  · intro a b
    cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem proper : ¬ independent direct := by
  intro h
  exact Nat.noConfusion (h false false).2

theorem average_independent (x : Table) (h : simultaneous x) :
    independent (twiceAverage x) := by
  intro a b
  have e := h a (!b)
  rw [Bool.not_not] at e
  unfold twiceAverage
  rw [h a b, e, Bool.not_not]
  exact ⟨Nat.add_comm _ _, Nat.add_comm _ _⟩

#print axioms uniqueJoin_iff
#print axioms fork
#print axioms paired_symmetry
#print axioms pairing_lost
#print axioms proper
#print axioms average_independent
end FVLT.HilbertPairing
