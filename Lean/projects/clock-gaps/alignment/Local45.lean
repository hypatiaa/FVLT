import D45.Core
open Finset
namespace Local45

def clean (p t s a : ℕ) := ∀ x ∈ ({0,t,s,s+t} : Finset ℕ), ¬p ∣ a+x

theorem localChoice (p t s : ℕ) (h : 5 ≤ p ∨ (p = 3 ∧ (3 ∣ t ∨ 3 ∣ s))) :
    ∃ a, clean p t s a := by
  rcases h with h|⟨rfl,h⟩
  · have : NeZero p := ⟨by omega⟩
    let A := ({0,t,s,s+t} : Finset ℕ)
    have ha : A.card ≤ 4 := by
      unfold A
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
    have hb : (A.image fun (x : ℕ) => -(x : ZMod p)).card < (univ : Finset (ZMod p)).card := by
      rw [card_univ,ZMod.card]
      exact lt_of_le_of_lt (card_image_le.trans ha) h
    obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card hb
    refine ⟨z.val, fun x hx hd => hz (mem_image.mpr ⟨x,hx,?_⟩)⟩
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_add,ZMod.natCast_zmod_val] at he
    exact (eq_neg_iff_add_eq_zero.mpr he).symm
  · by_cases b : 3 ∣ 1+t ∨ 3 ∣ 1+s ∨ 3 ∣ 1+(s+t)
    · refine ⟨2, ?_⟩
      simp only [clean,mem_insert,mem_singleton]
      intro x hx
      omega
    · refine ⟨1, ?_⟩
      simp only [clean,mem_insert,mem_singleton]
      intro x hx
      omega

theorem joint (P : Finset ℕ) (t s : ℕ) (h3 : 3 ∣ t ∨ 3 ∣ s)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p) : ∃ a, ∀ p ∈ P, clean p t s a := by
  induction P using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p S hnot ih =>
    have hS : ∀ q ∈ S, Nat.Prime q ∧ 3 ≤ q := fun q hq => hp q (mem_insert_of_mem hq)
    obtain ⟨pr,lo⟩ := hp p (mem_insert_self _ _)
    have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) pr
    obtain ⟨a,ha⟩ := localChoice p t s (by omega)
    obtain ⟨b,hb⟩ := ih hS
    have co : p.Coprime (∏ q ∈ S, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes pr (hS q hq).1).mpr (by rintro rfl; contradiction)
    obtain ⟨z,za,zb⟩ := Nat.chineseRemainder co a b
    refine ⟨z, ?_⟩
    intro q hq x hx hd
    rcases mem_insert.mp hq with rfl|h
    · exact ha x hx (((za.add_right x).dvd_iff (dvd_refl _)).mp hd)
    · exact hb q h x hx (((zb.add_right x).dvd_iff (dvd_prod_of_mem (fun i => i) h)).mp hd)
end Local45
