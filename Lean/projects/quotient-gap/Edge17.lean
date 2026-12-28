import Mathlib

namespace Edge17

theorem edge_ratio (i : ℤ) :
    116161 - i^4 - (i+1)^4 =
      (481 - i^2 - (i+1)^2) * (242 + i*(i+1)) := by
  ring

theorem connected_deficit (c : ℕ → ℤ)
    (pos : ∀ i : ℕ, 0 ≤ c i)
    (connected : ∀ i j : ℕ, i ≤ j → j ≤ 14 → 0 < c i → 0 < c j)
    (second : ∑ i ∈ Finset.range 15, c i * (481 - (i:ℤ)^2 - (i+1:ℤ)^2) = 1512)
    (fourth : ∑ i ∈ Finset.range 15, c i * (116161 - (i:ℤ)^4 - (i+1:ℤ)^4) = 491712) :
    False := by
  norm_num [Finset.sum_range_succ] at second fourth
  have h0 := pos 0
  have h1 := pos 1
  have h2 := pos 2
  have h3 := pos 3
  have h4 := pos 4
  have h5 := pos 5
  have h6 := pos 6
  have h7 := pos 7
  have h8 := pos 8
  have h9 := pos 9
  have h10 := pos 10
  have h11 := pos 11
  have h12 := pos 12
  have h13 := pos 13
  have h14 := pos 14
  by_cases h : 0 < c 8
  · have t9 : 1 ≤ c 9 := connected 8 9 (by decide) (by decide) h
    have t10 : 1 ≤ c 10 := connected 8 10 (by decide) (by decide) h
    have t11 : 1 ≤ c 11 := connected 8 11 (by decide) (by decide) h
    have t12 : 1 ≤ c 12 := connected 8 12 (by decide) (by decide) h
    have t13 : 1 ≤ c 13 := connected 8 13 (by decide) (by decide) h
    have t14 : 1 ≤ c 14 := connected 8 14 (by decide) (by decide) h
    linarith only [second, fourth, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h, t9, t10, t11, t12, t13, t14]
  · have z0 : c 0 ≤ 0 := le_of_not_gt (fun u => h (connected 0 8 (by decide) (by decide) u))
    have z1 : c 1 ≤ 0 := le_of_not_gt (fun u => h (connected 1 8 (by decide) (by decide) u))
    have z2 : c 2 ≤ 0 := le_of_not_gt (fun u => h (connected 2 8 (by decide) (by decide) u))
    have z3 : c 3 ≤ 0 := le_of_not_gt (fun u => h (connected 3 8 (by decide) (by decide) u))
    have z4 : c 4 ≤ 0 := le_of_not_gt (fun u => h (connected 4 8 (by decide) (by decide) u))
    have z5 : c 5 ≤ 0 := le_of_not_gt (fun u => h (connected 5 8 (by decide) (by decide) u))
    have z6 : c 6 ≤ 0 := le_of_not_gt (fun u => h (connected 6 8 (by decide) (by decide) u))
    have z7 : c 7 ≤ 0 := le_of_not_gt (fun u => h (connected 7 8 (by decide) (by decide) u))
    linarith only [second, fourth, h, z0, z1, z2, z3, z4, z5, z6, z7, h9, h10, h11, h12, h13, h14]

end Edge17

#print axioms Edge17.edge_ratio
#print axioms Edge17.connected_deficit
