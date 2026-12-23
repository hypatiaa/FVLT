import Init
namespace FareyTrial
def savings : List Int → List Bool → Int
| a::xs,b::bs => (if b then a else 0)+savings xs bs
| _,_ => 0
def potential (xs : List Int) := (xs.map (max 0)).sum
theorem ceiling (xs : List Int) (bs : List Bool) : savings xs bs ≤ potential xs := by
 induction xs generalizing bs with
 | nil => simp [potential,savings]
 | cons x xs ih =>
   cases bs with
   | nil =>
     have h := ih []
     simp [potential,savings] at h ⊢
     omega
   | cons b bs =>
     have h := ih bs
     cases b <;> simp [potential,savings] at h ⊢ <;> omega
#print axioms ceiling

def g822953471 : List Int := [3240, 60, 74, 70, 112, 222, 528, 190, 246, 426, 670, 376, 110, 102, 672, 698, 114, 352, 136, 78, 90, 36, 720, 888, 24, 140, 80, 134, 316, 50, 364, 448, 78, 58, 150, 304, 150, 110, 26, 150, 54, 46, 14, 16, 4, 696]
theorem fail822953471 (bs : List Bool) :
 (28687:Int) < 49680 - savings g822953471 bs := by
 have h := ceiling g822953471 bs
 have m : potential g822953471 = 13622 := by decide
 rw [m] at h
 omega
#print axioms fail822953471

def g1043189027 : List Int := [2688, 60, 96, 124, 228, 442, 698, 342, 336, 698, 620, 388, 84, 78, 620, 398, 48, 258, 120, 54, 98, 36, 842, 708, 30, 112, 74, 104, 238, 52, 276, 308, 42, 42, 126, 174, 84, 132, 66, 164, 94, 64, 26, 12, 6, 644]
theorem fail1043189027 (bs : List Bool) :
 (32298:Int) < 47842 - savings g1043189027 bs := by
 have h := ceiling g1043189027 bs
 have m : potential g1043189027 = 12934 := by decide
 rw [m] at h
 omega
#print axioms fail1043189027

def g1310728319 : List Int := [5978, 104, 160, 194, 246, 324, 492, 266, 206, 410, 542, 390, 112, 132, 546, 568, 50, 372, 156, 82, 122, 44, 796, 956, 46, 160, 64, 130, 370, 42, 344, 590, 104, 66, 268, 260, 176, 108, 58, 204, 60, 32, 38, 12, 8, 1068]
theorem fail1310728319 (bs : List Bool) :
 (36203:Int) < 74132 - savings g1310728319 bs := by
 have h := ceiling g1310728319 bs
 have m : potential g1310728319 = 17456 := by decide
 rw [m] at h
 omega
#print axioms fail1310728319
def trials : List (Nat × Nat × Nat × Nat × Nat) := [(176549213, 13287, 2849, 1217, 11122), (176549213, 13287, 2849, 1217, 11122), (368715233, 19201, 4514, 1933, 17894), (368715233, 19201, 4514, 1933, 17894), (587409617, 24236, 5245, 2074, 22962), (587409617, 24236, 5245, 2065, 23012), (822953471, 28687, 6578, 2688, 39954), (822953471, 28687, 6578, 2688, 39954), (1043189027, 32298, 6848, 2663, 38820), (1043189027, 32298, 6848, 2663, 38820), (1310728319, 36203, 7148, 2783, 61452), (1310728319, 36203, 7148, 2783, 61452)]

theorem finite :
 trials.length = 12 ∧
 (trials.all fun (x,b,n,g,_) => decide (b^2 ≤ x ∧ x < (b+1)^2 ∧ 2*n+94+4*g ≤ b)) = true ∧
 (trials.filter fun (_,b,_,_,w) => w ≤ b).length = 6 := by decide
#print axioms finite
end FareyTrial
