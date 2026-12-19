import RoutePhase
namespace RoutePhase
noncomputable section
def weighted (z : ℂ) (w : ℕ → ℂ) (ts : List ℕ) :=
  (ts.map fun t => w t * z^t).sum

theorem split_sum (z : ℂ) (w : ℕ → ℂ) (ts : List ℕ) (b : ℕ → Bool) :
    weighted z w ts = weighted z w (ts.filter b) + weighted z w (ts.filter fun t => !(b t)) := by
  induction ts with
  | nil => simp [weighted]
  | cons t ts ih =>
    unfold weighted at *
    cases h : b t <;> simp [h,ih] <;> ring

theorem signed_remainder (z : ℂ) (w : ℕ → ℂ) (hz : z^450 = -1) :
    weighted z w times = weighted z w rest +
      weighted z (fun t => w t - w (t+450)) lows := by
  obtain ⟨hl,hh,_,he⟩ := opposites
  rw [split_sum z w times (fun t => lows.contains t),
    split_sum z w (times.filter fun t => !(lows.contains t)) (fun t => highs.contains t),he]
  change weighted z w lo + (weighted z w hi + weighted z w rest) = _
  have a : weighted z w lo = weighted z w lows := (hl.map _).sum_eq
  have b : weighted z w hi = weighted z w highs := (hh.map _).sum_eq
  have pair (xs : List ℕ) : weighted z w xs + weighted z w (xs.map (· + 450)) =
      weighted z (fun t => w t - w (t+450)) xs := by
    induction xs with
    | nil => simp [weighted]
    | cons t xs ih =>
      unfold weighted at *
      simp only [List.map_cons, List.sum_cons, pow_add,hz]
      linear_combination ih
  rw [a,b,← add_assoc,add_comm _ (weighted z w rest),← pair lows]
  rfl

theorem lower_conductor (z : ℂ) (hz : z^450 = -1) (m : ℕ) (hm : m ∣ 450)
    (f : ℕ → ℂ) :
    weighted z (fun t => f (t%m)) times = weighted z (fun t => f (t%m)) rest := by
  rw [signed_remainder z _ hz]
  have h (t : ℕ) : (t+450)%m = t%m := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hm, add_zero, Nat.mod_mod]
  simp [h,weighted,lows]

theorem gcd_pair_count :
    (lows.filter fun t => Nat.gcd t 900 == Nat.gcd (t+450) 900) = [283,289,291,319,321] := by
  decide +kernel
end
end RoutePhase
