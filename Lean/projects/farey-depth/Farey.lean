import Init
namespace Atlas
open Nat
theorem edge {a b c d : Nat} (h : b*c = a*d+1) : gcd b d = 1 := by
 apply gcd_eq_one_iff.mpr
 intro k hb hd
 have m := Nat.dvd_trans hb (Nat.dvd_mul_right b c)
 rw [h] at m
 exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right (Nat.dvd_trans hd (Nat.dvd_mul_left d a))).mpr m)

theorem triangle {a b c d : Nat} (h : b*c = a*d+1) :
 b*(a+c) = a*(b+d)+1 ∧ (b+d)*c = (a+c)*d+1 ∧
 gcd b d = 1 ∧ gcd b (b+d) = 1 ∧ gcd d (b+d) = 1 := by
 have e := edge h
 exact ⟨by grind,by grind,e,by simpa using e,by simpa [Nat.gcd_comm d b] using e⟩

theorem disjoint {x y : Nat} (N : Nat) (h : gcd x y = 1) :
 gcd (gcd N x) (gcd N y) = 1 := by
 apply gcd_eq_one_iff.mpr
 intro z a b
 exact gcd_eq_one_iff.mp h z (Nat.dvd_trans a (gcd_dvd_right _ _)) (Nat.dvd_trans b (gcd_dvd_right _ _))

theorem split {x y : Nat} (N : Nat) (h : gcd x y = 1) :
 gcd N (x*y) = gcd N x * gcd N y := by
 apply Nat.dvd_antisymm (gcd_mul_right_dvd_mul_gcd _ _ _)
 apply Nat.dvd_gcd _ (Nat.mul_dvd_mul (gcd_dvd_right _ _) (gcd_dvd_right _ _))
 obtain ⟨k,hk⟩ := gcd_dvd_left N x
 have hy := gcd_dvd_left N y
 have e := gcd_mul_right_right_of_gcd_eq_one (disjoint N (show gcd y x = 1 by rw [gcd_comm,h])) (k:=k)
 rw [← hk, gcd_eq_left hy] at e
 apply Nat.dvd_trans (b:=gcd N x * k) _ (by exact ⟨1, by simpa using hk⟩)
 apply Nat.mul_dvd_mul (Nat.dvd_refl _)
 have hh := gcd_dvd_right (gcd N y) k
 rw [← e] at hh
 exact hh

theorem product {b d : Nat} (N : Nat) (h : gcd b d = 1) :
 gcd N (b*d*(b+d)) = gcd N b * gcd N d * gcd N (b+d) := by
 have e : gcd (b+d) (b*d) = 1 := by
  rw [gcd_mul_right_right_of_gcd_eq_one (by simpa [gcd_comm d b] using h)]
  simpa using h
 rw [split N (show gcd (b*d) (b+d) = 1 by rw [gcd_comm,e]),split N h]

theorem complete {b d : Nat} (N : Nat) (h : gcd b d = 1) :
 gcd N b * gcd N d * gcd N (b+d) = N ↔ N ∣ b*d*(b+d) := by
 rw [← product N h]
 exact ⟨fun e => e ▸ gcd_dvd_right N _,gcd_eq_left⟩

theorem fan {a b c d : Nat} (h : b*c = a*d+1) (s k : Nat) :
 (b+s*d)*(a+(s+k)*c) = (a+s*c)*(b+(s+k)*d)+k := by
 have hk : k*(b*c) = k*(a*d+1) := congrArg (k*·) h
 grind
end Atlas

namespace Atlas
open Nat
theorem address {a b c d : Nat} (h : b*c = a*d+1) (s k N : Nat) :
 gcd N ((b+s*d)*(a+(s+k)*c)-(a+s*c)*(b+(s+k)*d)) = gcd N k := by
 rw [fan h];simp
theorem depth {a b c d : Nat} (h : b*c = a*d+1) (s k N p r : Nat) :
 p^r ∣ gcd N ((b+s*d)*(a+(s+k)*c)-(a+s*c)*(b+(s+k)*d)) ↔
 p^r ∣ N ∧ p^r ∣ k := by
 rw [address h]
 exact ⟨fun e => ⟨Nat.dvd_trans e (gcd_dvd_left _ _),Nat.dvd_trans e (gcd_dvd_right _ _)⟩,
 fun ⟨x,y⟩ => Nat.dvd_gcd x y⟩
theorem allRooms {N q : Nat} (h : q ∣ N) : ∃ k, gcd N k = q := ⟨q,gcd_eq_right h⟩
theorem examples : 9*9=5*16+1 ∧ gcd 900 (9*16*25)=900 ∧
 gcd 720 (9*16*25)=720 ∧ gcd 720720 (9*16*25)=720 := by decide
#print axioms triangle
#print axioms complete
#print axioms depth
#print axioms allRooms
#print axioms examples
end Atlas
namespace Atlas
theorem full720720 :
 63*47=37*80+1 ∧ 37+47=84 ∧ 63+80=143 ∧
 63*80*143=720720 ∧
 Nat.gcd 720720 63 * Nat.gcd 720720 80 * Nat.gcd 720720 143 = 720720 := by decide
theorem lower {b d N : Nat} (hb : 0 < b) (hd : 0 < d)
 (h : N ∣ b*d*(b+d)) : 4*N ≤ (b+d)^3 := by
 have le := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hb hd) (by omega : 0 < b+d)) h
 have mid : 4*(b*d) ≤ (b+d)^2 := by
  have aux : ∀ x y : Nat, 4*(x*(x+y)) ≤ (x+(x+y))^2 := by
   intro x y
   rw [show (x+(x+y))^2 = 4*(x*(x+y))+y*y by grind]
   omega
  rcases Nat.le_total b d with h'|h'
  · simpa [Nat.add_sub_of_le h'] using aux b (d-b)
  · rw [Nat.mul_comm b d,Nat.add_comm b d]
    simpa [Nat.add_sub_of_le h'] using aux d (b-d)
 calc
  _ ≤ 4*(b*d*(b+d)) := Nat.mul_le_mul_left _ le
  _ = 4*(b*d)*(b+d) := by grind
  _ ≤ (b+d)^2*(b+d) := Nat.mul_le_mul_right _ mid
  _ = _ := by grind
theorem minimal720720 {b d : Nat} (hb : 0 < b) (hd : 0 < d)
 (h : 720720 ∣ b*d*(b+d)) : 143 ≤ b+d := by
 have e := lower hb hd h
 by_cases k : b+d ≤ 142
 · have l : (b+d)^3 ≤ 142^3 := by
    simpa [Nat.pow_succ] using Nat.mul_le_mul (Nat.mul_le_mul k k) k
   omega
 · omega
#print axioms full720720
#print axioms minimal720720
end Atlas
namespace Atlas
theorem unique143 {b d : Nat} (hb : 0 < b) (hd : 0 < d)
 (s : b+d=143) (h : 720720 ∣ b*d*(b+d)) :
 (b=63 ∧ d=80) ∨ (b=80 ∧ d=63) := by
 have check : ∀ x : Fin 144, 0 < x.val → 0 < 143-x.val →
   720720 ∣ x.val*(143-x.val)*143 → x.val=63 ∨ x.val=80 := by decide
 have t := check ⟨b,by omega⟩
 simp only [show 143-b=d by omega] at t
 rw [s] at h
 have z := t hb hd h
 omega
#print axioms unique143
end Atlas
