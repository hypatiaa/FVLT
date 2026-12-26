import Divisor24
namespace Grid43
lemma seven {p : ℕ} (hp : Nat.Prime p) (h : p ∣ 1001) : 7 ≤ p := by
  by_contra! hlt
  interval_cases p <;> first | exact (by decide : ¬ Nat.Prime _) hp | exact (by decide : ¬ _ ∣ 1001) h

lemma grow {a b : ℕ} (e : primeEdge a b) (h : b ∣ 1001) : 7 * a ≤ b := by
  have eq := Nat.div_mul_cancel e.1
  have dvd : b/a ∣ b := ⟨a,eq.symm⟩
  exact (Nat.mul_le_mul_right a (seven e.2 (dvd.trans h))).trans_eq eq

theorem noFour {a b c d e : ℕ} (ab : primeEdge a b) (bc : primeEdge b c)
    (cd : primeEdge c d) (de : primeEdge d e) (h : e ∣ 1001) : False := by
  have hd := de.1.trans h
  have hc := cd.1.trans hd
  have hb := bc.1.trans hc
  have ha := Nat.pos_of_dvd_of_pos (ab.1.trans hb) (by decide)
  have he := Nat.le_of_dvd (by decide) h
  have := grow ab hb
  have := grow bc hc
  have := grow cd hd
  have := grow de h
  omega
theorem noMap1001 (f : Site → ℕ) (incl : ∀ u, f u ∣ 1001)
    (pres : ∀ u v, reduced u v = true → primeEdge (f u) (f v)) : False :=
  noFour (pres (0,0) (0,1) (by decide)) (pres (0,1) (0,2) (by decide))
    (pres (0,2) (0,3) (by decide)) (pres (0,3) (1,3) (by decide)) (incl (1,3))
#print axioms noMap1001
end Grid43
