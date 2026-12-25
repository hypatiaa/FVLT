import Duet
open Finset
namespace WindCap.Family
variable {n : ℕ}
abbrev Blocks (n : ℕ) := Fin 36 → Fin n → ℤ
def total (a : Blocks n) (i : Fin 36) := ∑ j, a i j
def width (a : Blocks n) (i : Fin 36) := ∑ j, |a i j|
theorem triangle (a : Blocks n) (i : Fin 36) :
    |total a i| ≤ width a i := Finset.abs_sum_le_sum_abs _ _
theorem square (a : Blocks n) (i : Fin 36) :
    total a i ^ 2 ≤ width a i ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (triangle a i) 2
theorem blockBudget (a b c : Blocks n) (x : ℤ)
    (cap : 3 * Duet.diag (width a) (width b) (width c) ≤ x) :
    (∑ i, (total a i + total b i + total c i)^2) ≤ x := by
  apply Duet.sufficient
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by decide : (0:ℤ) ≤ 3)) cap
  unfold Duet.diag
  exact sum_le_sum fun i _ => add_le_add (add_le_add (square a i) (square b i)) (square c i)
theorem direct (a b c : Blocks n) :
    (∑ i, (total a i + total b i + total c i)^2) ≤
    ∑ i, (width a i + width b i + width c i)^2 := by
  refine (Duet.robust _ _ _).trans (sum_le_sum fun i _ => ?_)
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add (add_le_add (triangle a i) (triangle b i)) (triangle c i)) 2
theorem persistent (gap err : ℕ → ℤ) (start : 0 < gap 0)
    (step : ∀ k, 2 * gap k - err k ≤ gap (k+1))
    (cost : ∀ k, 0 < gap k → err k ≤ gap k) : ∀ k, 0 < gap k := by
  intro k
  induction k with
  | zero => exact start
  | succ k ih => have := step k; have := cost k ih; omega
#print axioms blockBudget
#print axioms direct
#print axioms persistent
end WindCap.Family
namespace WindCap.Family
theorem twoLayers (a b5 b6 tail : ℕ) (h : a < b5 + b6) :
    ¬ Nonempty (Fin (b5 + b6 + tail) ↪ Fin a) := by
  rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, Fintype.card_fin]
  omega
#print axioms twoLayers
-- Integer certificates for supplied summaries. Enumeration is external.
theorem sample420013 : (4100021809 : ℕ) ≤ 41053431589 ∧ 41053431589 ≤ 58803640057 ∧ 12192524751 ≤ 49548545295 ∧ 49548545295 ≤ 58803640057 := by decide
theorem cut420013 : ¬ Nonempty (Fin 24004268 ↪ Fin 20901731) :=
  twoLayers 20901731 14350588 6640048 3013632 (by decide)
theorem sample840026 : (15284750082 : ℕ) ≤ 139712933274 ∧ 139712933274 ≤ 235214560226 ∧ 53904906516 ≤ 177572528196 ∧ 177572528196 ≤ 235214560226 := by decide
theorem cut840026 : ¬ Nonempty (Fin 144326188 ↪ Fin 104075232) :=
  twoLayers 104075232 74519852 57372608 12433728 (by decide)
theorem sample1680052 : (81308806659 : ℕ) ≤ 609946293595 ∧ 609946293595 ≤ 940858240902 ∧ 241073151729 ≤ 856954939365 ∧ 856954939365 ≤ 940858240902 := by decide
theorem cut1680052 : ¬ Nonempty (Fin 733516892 ↪ Fin 495016388) :=
  twoLayers 495016388 354466620 256840224 122210048 (by decide)
theorem sample3360104 : (358961935681 : ℕ) ≤ 2303102623585 ∧ 2303102623585 ≤ 3763432963606 ∧ 987380780373 ≤ 3601040938797 ∧ 3601040938797 ≤ 3763432963606 := by decide
theorem cut3360104 : ¬ Nonempty (Fin 4022258296 ↪ Fin 2247888233) :=
  twoLayers 2247888233 1733558728 1168682288 1120017280 (by decide)
theorem sample131072 : (394668720 : ℕ) ≤ 4575993040 ∧ 4575993040 ≤ 5726623062 ∧ 1633912752 ≤ 4852730712 ∧ 4852730712 ≤ 5726623062 := by decide
theorem sample262144 : (1651630537 : ℕ) ≤ 14702308181 ∧ 14702308181 ≤ 22906492246 ∧ 4431227955 ≤ 15753304803 ∧ 15753304803 ≤ 22906492246 := by decide
theorem sample524288 : (8395898255 : ℕ) ≤ 61733203131 ∧ 61733203131 ≤ 91625968982 ∧ 25492819329 ≤ 76079466993 ∧ 76079466993 ≤ 91625968982 := by decide
theorem cut524288 : ¬ Nonempty (Fin 44659552 ↪ Fin 34428811) :=
  twoLayers 34428811 25080896 14728992 4849664 (by decide)
theorem sample1048576 : (30083527243 : ℕ) ≤ 210252809303 ∧ 210252809303 ≤ 366503875926 ∧ 83614084995 ≤ 268075569555 ∧ 268075569555 ≤ 366503875926 := by decide
theorem cut1048576 : ¬ Nonempty (Fin 244678728 ↪ Fin 174365995) :=
  twoLayers 174365995 126268248 96825264 21585216 (by decide)
theorem sample2097152 : (73170342118 : ℕ) ≤ 824073928030 ∧ 824073928030 ≤ 1466015503702 ∧ 231539049468 ≤ 1142764700160 ∧ 1142764700160 ≤ 1466015503702 := by decide
theorem cut2097152 : ¬ Nonempty (Fin 1272693236 ↪ Fin 800710493) :=
  twoLayers 800710493 589465812 400480224 282747200 (by decide)
#print axioms sample3360104
#print axioms cut3360104
end WindCap.Family
