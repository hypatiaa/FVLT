import Init
namespace Residue
abbrev Rows := List (Int × Int)
def tot (v : Rows) (f : Int → Int → Int) := (v.map fun z => f z.1 z.2).sum
-- A group consists of rows whose signed residual is u modulo q.
theorem grouped (v : Rows) (m j q u : Int)
 (h : ∀ p ∈ v, ∃ k : Int, m*p.1-j*p.2 = u+q*k) :
 ∃ k : Int, m*tot v (fun a c => a*c) =
  j*tot v (fun _ c => c*c) + u*tot v (fun _ c => c) + q*k := by
 induction v with
 | nil => exact ⟨0, by simp [tot]⟩
 | cons z zs ih =>
   obtain ⟨k,hk⟩ := h z (by simp)
   obtain ⟨l,hl⟩ := ih (fun t ht => h t (by simp [ht]))
   refine ⟨k*z.2+l, ?_⟩
   have hz : m*(z.1*z.2) = j*(z.2*z.2)+u*z.2+q*(k*z.2) := by
     have e := congrArg (· * z.2) hk
     grind -lia only
   simp only [tot,List.map_cons,List.sum_cons] at hl ⊢
   grind -lia only
theorem compressed (m T j Y u C c q k r : Int)
 (group : m*T = j*Y + u*C + q*k) (sum : C=c+q*r) :
 ∃ t : Int, m*T = j*Y+u*c+q*t := by
 exact ⟨k+u*r,by grind -lia only⟩
-- For m=g*M, q=g*Q and a Bezout certificate for M,Q.
theorem spacing (M Q s t x y k : Int)
 (bez : s*M+t*Q=1) (h : M*(x-y)=Q*k) :
 ∃ z : Int, x-y=Q*z := by
 refine ⟨s*k+t*(x-y), ?_⟩
 calc
  x-y = (s*M+t*Q)*(x-y) := by rw [bez,Int.one_mul]
  _ = s*(M*(x-y))+t*Q*(x-y) := by grind -lia only
  _ = _ := by rw [h];grind -lia only
theorem unique (x y Q lo hi : Int) (hx : lo ≤ x ∧ x ≤ hi)
 (hy : lo ≤ y ∧ y ≤ hi) (short : hi-lo < Q) (step : ∃ z, x-y=Q*z) : x=y := by
 obtain ⟨z,hz⟩ := step
 have hQ : 0 ≤ Q := by omega
 by_cases z0 : z=0
 · simp [z0] at hz;omega
 rcases Int.le_total z 0 with h|h
 · have h1 := Int.mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) hQ
   rw [Int.mul_neg,Int.mul_one] at h1;omega
 · have h1 := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) hQ
   rw [Int.mul_one] at h1;omega
#print axioms grouped
#print axioms compressed
#print axioms spacing
#print axioms unique
end Residue
