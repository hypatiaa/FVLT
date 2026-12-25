import LayerTransport

/- The listed U and V are external witnesses. Their masses and closure
   on *actual slots* remain explicit proof obligations. -/
open Finset
namespace WindCap.RowTransport
noncomputable section
open scoped Classical

abbrev X₀ : ℕ := 33017419

def selectRows (s : Finset ℕ) : Finset (Index X₀) :=
  univ.filter fun i => i.val ∈ s

structure CutData (r : ℕ) (u v : Finset ℕ) (m n : ℕ) : Prop where
  bills : (block (label X₀ 5 r 4) (selectRows u)).card = m
  slots : (block (label X₀ 4 r 1) (selectRows v)).card = n
  closed : ∀ i ∈ selectRows u, ∀ b : Slot X₀ r,
    allowed 2 i.val b.val.1 → label X₀ 4 r 1 b ∈ selectRows v

def Lower (r : ℕ) (k : ℚ) : Prop :=
  ∀ w : Bill X₀ r → Slot X₀ r → ℚ,
    (∀ a b, 0 ≤ w a b) →
    (∀ a b, w a b ≠ 0 → allowed 2 a.val.1 b.val.1) →
    (∀ a, 1 ≤ ∑ b, w a b) → k ≤ excess w

theorem lowerOfCut {r m n : ℕ} {u v : Finset ℕ} (h : CutData r u v m n) :
    Lower r ((m : ℚ) - n) := by
  intro w pos ok pay
  have bound := rowExcess (label X₀ 5 r 4) (label X₀ 4 r 1)
    (fun i j => allowed 2 i.val j.val) (selectRows u) (selectRows v)
    h.closed w pos ok pay
  rw [h.bills,h.slots] at bound
  exact bound

def U1 : Finset ℕ := ([
  3265, 3277, 3289, 3295, 3799, 3805, 3817, 3835, 3841, 3859, 3865, 3883,
  3949, 3955, 4555, 4573, 4585, 4609, 4615, 4633, 4645, 4669, 4705, 4735,
  4741, 4747, 4819, 4843, 4855, 4885, 4891, 4897, 4915, 4921, 5695, 5713,
  5719, 5731, 5755, 5767, 5773, 5785, 5797, 5809, 5815, 5905, 5911, 5917,
  6049, 6055, 6061, 6085, 6109, 6115, 6127, 6145, 6187, 6319, 6565, 6583,
  6589, 6595, 6601, 6613, 6643, 6667, 7597, 7615, 7627, 7633, 7657, 7663,
  7705, 7711, 7729, 7735, 7765, 7777, 7837, 7843, 7849, 7885, 7909, 8023,
  8029, 8035, 8041, 8065, 8077, 8095, 8113, 8131, 8143, 8149, 8155, 8173,
  8185, 8215, 8347, 8365, 8371, 8413, 8485, 8497, 8503, 8515, 8533, 8545,
  8551, 8569, 8605, 8653, 8665, 8671, 8695
  ] : List ℕ).toFinset

def V1 : Finset ℕ := ([
  583, 781, 805, 865, 913, 943, 949, 955, 985, 1003, 1027, 1105,
  1111, 1147, 1159, 1165, 1177, 1195, 1207, 1219, 1243, 1255, 1261, 1273,
  1309, 1315, 1405, 1411, 1435, 1441, 1465, 1501, 1507, 1513, 1537, 1555,
  1591, 1615, 1633, 1639, 1645, 1729, 1765, 1771, 1795, 1819, 1855, 1885,
  1891, 1903, 1909, 1915, 1921, 1927, 1945, 1969, 2005, 2041, 2047, 2065,
  2077, 2095, 2101, 2155, 2167, 2173, 2185, 2215, 2227, 2233, 2257, 2305,
  2323, 2329, 2335, 2365, 2395, 2407, 2419, 2431, 2449, 2455, 2461, 2479,
  2485, 2491, 2497, 2515, 2533, 2545, 2563, 2581, 2623, 2629, 2635, 2665,
  2701, 2737, 2755, 2761, 2773, 2785, 2815, 2821, 2827, 2839, 2845, 2881,
  2893, 2905, 2911, 2941, 2959, 2965, 2995, 3007, 3013, 3043, 3055, 3085,
  3091, 3103, 3115, 3127, 3139, 3145, 3151, 3157, 3205, 3223, 3235, 3247,
  3337, 3349, 3367, 3385, 3421, 3427, 3445, 3487, 3505, 3535, 3553, 3565,
  3589, 3595, 3619, 3649, 3655, 3685, 3715, 3745, 3763, 3883, 3895, 3901,
  3913, 3961, 3973, 3979, 3985, 4045, 4063, 4081, 4105, 4123, 4171, 4189,
  4213, 4255, 4267, 4279, 4285, 4315, 4321, 4369, 4387, 4405, 4411, 4435,
  4465, 4471, 4495, 4531, 4543, 4573, 4645, 4669, 4705, 4765, 4777, 4795,
  4807, 4873, 4939, 4945, 4981, 5005, 5017, 5029, 5035, 5065, 5137, 5155,
  5245, 5269, 5287, 5305, 5311, 5365, 5371, 5389, 5395, 5401, 5455, 5485,
  5515, 5533, 5539, 5545, 5599
  ] : List ℕ).toFinset

theorem lower1 (h : CutData 1 U1 V1 460 398) : Lower 1 62 := by
  have e : (460 : ℚ) - 398 = 62 := by norm_num
  rw [← e]
  exact lowerOfCut h

def U5 : Finset ℕ := ([
  2849, 3311, 3815, 3857, 4565, 4865, 4895, 5705, 5885, 6035, 6083, 7667,
  7685, 8195, 8555, 8585
  ] : List ℕ).toFinset

def V5 : Finset ℕ := ([
  665, 695, 1265, 1295, 1463, 1505, 1955, 2135, 2345, 2387, 2465, 2555,
  2585, 2765, 2915, 3245, 3335, 3485, 3605, 3905, 3995, 4301, 4505, 5015,
  5555
  ] : List ℕ).toFinset

theorem lower5 (h : CutData 5 U5 V5 64 45) : Lower 5 19 := by
  have e : (64 : ℚ) - 45 = 19 := by norm_num
  rw [← e]
  exact lowerOfCut h

end
end WindCap.RowTransport

#print axioms WindCap.RowTransport.lower1
#print axioms WindCap.RowTransport.lower5
