import Init
namespace Budget
def used : List Int → List Bool → Int
| _::xs, b::bs => (if b then 1 else 0)+used xs bs
| _,_ => 0
def saved : List Int → List Bool → Int
| x::xs, b::bs => (if b then x else 0)+saved xs bs
| _,_ => 0
def excess (xs : List Int) (t : Int) := (xs.map (fun x => max 0 (x-t))).sum
theorem estimate (xs : List Int) (bs : List Bool) (t : Int) :
 saved xs bs ≤ used xs bs*t + excess xs t := by
 induction xs generalizing bs with
 | nil => simp [saved,used,excess]
 | cons x xs ih =>
  cases bs with
  | nil =>
    have h := ih []
    simp [used,saved] at h
    simp [used,saved,excess] at h ⊢
    omega
  | cons b bs =>
    have h := ih bs
    cases b <;> simp [used,saved,excess,Int.add_mul] at h ⊢ <;> omega
#print axioms estimate
def g1123054729 : List Int := [920, 930, 974, 796, 802, 1142, 1080, 1064, 2024, 1186, 1406, 1302, 1278, 1244, 1096, 846, 942, 738, 564, 680, 704, 644, 400, 482, 594, 504, 488, 672, 646, 390, 328, 502]
theorem need12 (b : List Bool) (hk : used g1123054729 b ≤ 11) : (33512:Int) < 48008 - saved g1123054729 b := by
 have h := estimate g1123054729 b 974
 have e : excess g1123054729 974 = 3082 := by decide
 rw [e] at h
 omega
#print axioms need12
def g1437158093 : List Int := [1656, 2034, 1640, 1606, 2184, 1832, 1258, 1160, 1274, 968, 988, 1002, 1090, 756, 818, 444, 656, 582, 664, 960, 910, 562, 794, 508, 626, 406, 504, 400, 158, 264, 404, 270]
theorem need9 (b : List Bool) (hk : used g1437158093 b ≤ 8) : (37909:Int) < 52244 - saved g1437158093 b := by
 have h := estimate g1437158093 b 1258
 have e : excess g1437158093 1258 = 3420 := by decide
 rw [e] at h
 omega
#print axioms need9
