import Init
namespace Storage
-- Big-endian fields, with signed residual already represented by its 32-bit code.
def pack (k s r y : Nat) :=
 ((k*4294967296+s)*4294967296+r)*1099511627776+y
def fits (k s r y : Nat) :=
 k < 16777216 ∧ s < 4294967296 ∧ r < 4294967296 ∧ y < 1099511627776
theorem twoWords {k s r y : Nat} (h : fits k s r y) :
 pack k s r y < 340282366920938463463374607431768211456 := by
 unfold fits at h
 unfold pack
 omega
theorem injective {k s r y a b c d : Nat} (h : fits k s r y) (g : fits a b c d)
 (eq : pack k s r y = pack a b c d) : k=a ∧ s=b ∧ r=c ∧ y=d := by
 unfold fits at h g
 unfold pack at eq
 omega
def joint (cap n groups width words : Nat) : Prop :=
 width ≤ cap ∧ n+words*groups ≤ cap
theorem safe (n groups width cap : Nat)
 (hg : groups ≤ n) (hn : 3*n ≤ cap) (hw : width ≤ cap) :
 joint cap n groups width 2 := by unfold joint; omega
theorem breakEven (n groups width cap : Nat) :
 joint cap n groups width 2 ↔ width ≤ cap ∧ n ≤ cap ∧ groups ≤ (cap-n)/2 := by
 unfold joint
 omega
#print axioms twoWords
#print axioms injective
#print axioms safe
#print axioms breakEven
