import Census720720

/- Exhaustive census. These theorems additionally trust the Lean compiler. -/
namespace RouteClockAdaptive
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem route_count : allRoutes.length = 75600 := by native_decide
theorem fibre_count : groups.length = 64480 := by native_decide
theorem upper_checked : upperCheck = true := by native_decide
theorem adaptive_histogram : histogram can = [54812,9333,334,1] := by native_decide
theorem fixed_histogram : histogram fixedCan = [54812,9333,334,1] := by native_decide
theorem same_depth_checked : sameDepthCheck = true := by native_decide
theorem hard_exact : (fibre 102321).length = 5 := by native_decide

theorem optimal720720 :
    (∀ f : Nat, Can 3 (fibre f)) ∧ ¬ Can 2 (fibre 102321) :=
  optimal_of_check upper_checked

#print axioms upper_checked
#print axioms optimal720720
#print axioms same_depth_checked
end RouteClockAdaptive
