import Init
namespace Retry
-- Additional passes charge all row visits but reuse storage.
theorem retry (n g h w cap : Nat) (hg : g ≤ h) (hw : w ≤ cap)
 (cost : 2*n+4*h ≤ cap) :
 w ≤ cap ∧ n+n+4*max g h ≤ cap := by omega
theorem example128 :
 14464 ≤ 32388 ∧ 7095+7095+4*max 2152 2915 ≤ 32388 :=
 retry 7095 2152 2915 14464 32388 (by decide) (by decide) (by decide)
theorem example256 :
 5078 ≤ 32388 ∧ 7095+7095+4*max 2152 3581 ≤ 32388 :=
 retry 7095 2152 3581 5078 32388 (by decide) (by decide) (by decide)
#print axioms example128
#print axioms example256
end Retry
