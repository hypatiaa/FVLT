import Init
def F (t : Nat) : Int := ↑((t+5)/6 + (t+1)/6)
def D (t : Nat) := F t - F (t/2)
def K (t : Nat) := D (t/3) + D (t/2) - 5*D (t/6)
def mu (n : Nat) : Int :=
  let divs := (List.range (n+1)).filter fun d => d > 1 && n % d == 0
  if n%2 == 0 || n%3 == 0 || divs.any (fun d => n%(d*d) == 0) then 0
  else (-1 : Int) ^ (divs.filter fun d => !(divs.any fun e => e < d && d%e == 0)).length
def B (x : Nat) : Int :=
  let h := ((List.range (3*x+1)).filter fun a => a*a ≤ 3*x).length - 1
  let ds := (List.range (h+1)).filter fun d => mu d != 0
  (ds.map fun d =>
    let row := (ds.filter fun e => d < e && h < d*e).map fun e =>
      mu d * mu e * K ((6*x/(d*e))%72)
    row.sum * row.sum - (row.map fun a => a*a).sum).sum
set_option maxHeartbeats 3000000 in
theorem unitFails : B 65 = 132 ∧ (B 65).toNat ^ 6 > (1 : Nat)*65^7 := by
  decide +kernel
#print axioms unitFails
