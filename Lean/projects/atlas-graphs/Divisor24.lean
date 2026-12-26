import Grid43
namespace Grid43
def address (u : Site) : ℕ := 3 ^ u.1.val * 2 ^ u.2.val
def primeEdge (d e : ℕ) : Prop := d ∣ e ∧ Nat.Prime (e / d)
instance (d e : ℕ) : Decidable (primeEdge d e) := by unfold primeEdge; infer_instance
theorem addresses_distinct : ∀ u v : Site, address u = address v → u = v := by decide +kernel
theorem address_range : ∀ u : Site, address u ∣ 24 := by decide +kernel
theorem all_divisors : ∀ d : Fin 25, d.val ∣ 24 → ∃ u : Site, address u = d.val := by
  decide +kernel
theorem onto24 (d : ℕ) (h : d ∣ 24) : ∃ u : Site, address u = d :=
  all_divisors ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)⟩ h
theorem divisors24 : ∀ u v : Site, reduced u v = true ↔ primeEdge (address u) (address v) := by
  intro u v
  rw [exactGrid]
  revert u v
  decide +kernel
theorem inBoth (u : Site) : address u ∣ 720 ∧ address u ∣ 720720 :=
  ⟨dvd_trans (address_range u) (by decide), dvd_trans (address_range u) (by decide)⟩
#print axioms addresses_distinct
#print axioms onto24
#print axioms divisors24
#print axioms inBoth
end Grid43
