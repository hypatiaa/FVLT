import Mathlib

open SimpleGraph

namespace HubQuotientSeparation

section CartesianProduct

variable {V W : Type*}

/-- Cartesian product (box product) G □ H of two simple graphs. -/
def boxProd (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := (G.Adj x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2)
  symm := ⟨by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ (⟨h, rfl⟩ | ⟨rfl, h⟩)
    · exact Or.inl ⟨G.symm.symm _ _ h, rfl⟩
    · exact Or.inr ⟨rfl, H.symm.symm _ _ h⟩⟩
  loopless := ⟨by
    rintro ⟨u, v⟩ (⟨h, _⟩ | ⟨_, h⟩)
    · exact G.loopless.irrefl u h
    · exact H.loopless.irrefl v h⟩

/-- Horizontal and vertical slice homomorphisms into G □ H. -/
def sliceLeft (G : SimpleGraph V) (H : SimpleGraph W) (v : W) : G →g boxProd G H where
  toFun u := (u, v)
  map_rel' h := Or.inl ⟨h, rfl⟩

def sliceRight (G : SimpleGraph V) (H : SimpleGraph W) (u : V) : H →g boxProd G H where
  toFun v := (u, v)
  map_rel' h := Or.inr ⟨rfl, h⟩

lemma mem_support_append {α : Type*} {Γ : SimpleGraph α} {a b c : α}
    (w₁ : Γ.Walk a b) (w₂ : Γ.Walk b c) {x : α} (h : x ∈ (w₁.append w₂).support) :
    x ∈ w₁.support ∨ x ∈ w₂.support := by
  induction w₁ with
  | nil => exact Or.inr h
  | cons hadj w ih =>
    simp only [Walk.cons_append, Walk.support_cons, List.mem_cons] at h ⊢
    rcases h with rfl | h'
    · exact Or.inl (Or.inl rfl)
    · rcases ih w₂ h' with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2

/-- Box product of connected graphs is connected. -/
theorem boxProd_connected {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) : (boxProd G H).Connected := by
  have : Nonempty V := hG.nonempty
  have : Nonempty W := hH.nonempty
  refine ⟨fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ => ?_⟩
  obtain ⟨wG⟩ := hG u₁ u₂
  obtain ⟨wH⟩ := hH v₁ v₂
  exact ⟨(wG.map (sliceLeft G H v₁)).append (wH.map (sliceRight G H u₂))⟩

/-- A vertex x is an articulation vertex (cut vertex) of a graph Γ if there exist
    two vertices a, b ≠ x such that every walk from a to b passes through x. -/
def IsArticulation {α : Type*} (Γ : SimpleGraph α) (x : α) : Prop :=
  ∃ a b : α, a ≠ x ∧ b ≠ x ∧ ∀ w : Γ.Walk a b, x ∈ w.support

/-- 1. Every Cartesian product G □ H of connected nontrivial graphs has ZERO articulation vertices! -/
theorem boxProd_no_articulation {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) [Nontrivial V] [Nontrivial W] :
    ∀ x : V × W, ¬ IsArticulation (boxProd G H) x := by
  intro ⟨u₀, v₀⟩ ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩, h1, h2, hcut⟩
  obtain ⟨u', hu'⟩ := exists_ne u₀
  obtain ⟨v', hv'⟩ := exists_ne v₀
  have hreach_anchor : ∀ p : V × W, p ≠ (u₀, v₀) →
      ∃ w : (boxProd G H).Walk p (u', v'), (u₀, v₀) ∉ w.support := by
    intro ⟨u, v⟩ hp
    by_cases hv : v = v₀
    · have hu : u ≠ u₀ := fun h => hp (Prod.ext h hv)
      obtain ⟨wH⟩ := hH v v'
      obtain ⟨wG⟩ := hG u u'
      refine ⟨(wH.map (sliceRight G H u)).append (wG.map (sliceLeft G H v')), fun hmem => ?_⟩
      rcases mem_support_append _ _ hmem with hm1 | hm2
      · change (u₀, v₀) ∈ (Walk.map (sliceRight G H u) wH).support at hm1
        rw [Walk.support_map, List.mem_map] at hm1
        rcases hm1 with ⟨z, _, hz⟩
        exact hu (congrArg Prod.fst hz)
      · change (u₀, v₀) ∈ (Walk.map (sliceLeft G H v') wG).support at hm2
        rw [Walk.support_map, List.mem_map] at hm2
        rcases hm2 with ⟨z, _, hz⟩
        exact hv' (congrArg Prod.snd hz)
    · obtain ⟨wG⟩ := hG u u'
      obtain ⟨wH⟩ := hH v v'
      refine ⟨(wG.map (sliceLeft G H v)).append (wH.map (sliceRight G H u')), fun hmem => ?_⟩
      rcases mem_support_append _ _ hmem with hm1 | hm2
      · change (u₀, v₀) ∈ (Walk.map (sliceLeft G H v) wG).support at hm1
        rw [Walk.support_map, List.mem_map] at hm1
        rcases hm1 with ⟨z, _, hz⟩
        exact hv (congrArg Prod.snd hz)
      · change (u₀, v₀) ∈ (Walk.map (sliceRight G H u') wH).support at hm2
        rw [Walk.support_map, List.mem_map] at hm2
        rcases hm2 with ⟨z, _, hz⟩
        exact hu' (congrArg Prod.fst hz)
  obtain ⟨w₁, hw₁⟩ := hreach_anchor (u₁, v₁) h1
  obtain ⟨w₂, hw₂⟩ := hreach_anchor (u₂, v₂) h2
  have hmem := hcut (w₁.append w₂.reverse)
  rcases mem_support_append _ _ hmem with hm1 | hm2
  · exact hw₁ hm1
  · rw [Walk.support_reverse, List.mem_reverse] at hm2
    exact hw₂ hm2

/-- 2. Hub-quotient collapse: when a connected graph has no articulation vertices,
    removing the articulation set leaves a single connected component (quotient = K₁). -/
theorem hub_quotient_collapse_of_no_articulation {α : Type*} (Γ : SimpleGraph α)
    (hconn : Γ.Connected) (hno : ∀ x : α, ¬ IsArticulation Γ x) :
    (∀ x, ¬ IsArticulation Γ x) ∧
    (∀ a b : α, Γ.Reachable a b) :=
  ⟨hno, fun a b => hconn a b⟩

/-- 3. Every vertex in G □ H (connected, nontrivial) has at least 2 distinct neighbors (NO leaves!). -/
lemma connected_exists_adj {α : Type*} {Γ : SimpleGraph α} (hconn : Γ.Connected) [Nontrivial α]
    (u : α) : ∃ v : α, Γ.Adj u v := by
  obtain ⟨w, hw⟩ := exists_ne u
  obtain ⟨p⟩ := hconn u w
  cases p with
  | nil => exact absurd rfl hw
  | cons hadj _ => exact ⟨_, hadj⟩

theorem boxProd_no_leaves {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) [Nontrivial V] [Nontrivial W] (x : V × W) :
    ∃ y₁ y₂ : V × W, y₁ ≠ y₂ ∧ (boxProd G H).Adj x y₁ ∧ (boxProd G H).Adj x y₂ := by
  obtain ⟨u', hu'⟩ := connected_exists_adj hG x.1
  obtain ⟨v', hv'⟩ := connected_exists_adj hH x.2
  refine ⟨(u', x.2), (x.1, v'), ?_, Or.inl ⟨hu', rfl⟩, Or.inr ⟨rfl, hv'⟩⟩
  intro heq
  have h1 : u' = x.1 := congrArg Prod.fst heq
  exact G.ne_of_adj hu' h1.symm

/-- 4. 100% C₄-coverage: every edge of G □ H (connected, nontrivial) lies in a 4-cycle! -/
def EdgeInC4 {α : Type*} (Γ : SimpleGraph α) (x y : α) : Prop :=
  ∃ z w : α, x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
    Γ.Adj x y ∧ Γ.Adj y z ∧ Γ.Adj z w ∧ Γ.Adj w x

theorem boxProd_every_edge_in_C4 {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) [Nontrivial V] [Nontrivial W]
    {x y : V × W} (hxy : (boxProd G H).Adj x y) :
    EdgeInC4 (boxProd G H) x y := by
  rcases x with ⟨u₁, v₁⟩
  rcases y with ⟨u₂, v₂⟩
  rcases hxy with ⟨hu, rfl⟩ | ⟨rfl, hv⟩
  · obtain ⟨v', hv'⟩ := connected_exists_adj hH v₁
    have hune : u₁ ≠ u₂ := G.ne_of_adj hu
    have hvne : v₁ ≠ v' := H.ne_of_adj hv'
    refine ⟨(u₂, v'), (u₁, v'),
      fun h => hune (congrArg Prod.fst h),
      fun h => hune (congrArg Prod.fst h),
      fun h => hvne (congrArg Prod.snd h),
      fun h => hvne (congrArg Prod.snd h),
      fun h => hune (congrArg Prod.fst h).symm,
      fun h => hune (congrArg Prod.fst h).symm,
      Or.inl ⟨hu, rfl⟩, Or.inr ⟨rfl, hv'⟩, Or.inl ⟨G.symm.symm _ _ hu, rfl⟩,
      Or.inr ⟨rfl, H.symm.symm _ _ hv'⟩⟩
  · obtain ⟨u', hu'⟩ := connected_exists_adj hG u₁
    have hune : u₁ ≠ u' := G.ne_of_adj hu'
    have hvne : v₁ ≠ v₂ := H.ne_of_adj hv
    refine ⟨(u', v₂), (u', v₁),
      fun h => hvne (congrArg Prod.snd h),
      fun h => hune (congrArg Prod.fst h),
      fun h => hune (congrArg Prod.fst h),
      fun h => hune (congrArg Prod.fst h),
      fun h => hune (congrArg Prod.fst h),
      fun h => hvne (congrArg Prod.snd h).symm,
      Or.inr ⟨rfl, hv⟩, Or.inl ⟨hu', rfl⟩, Or.inr ⟨rfl, H.symm.symm _ _ hv⟩,
      Or.inl ⟨G.symm.symm _ _ hu', rfl⟩⟩

/-- 5. Composite vertex count: no nontrivial finite Cartesian product can have prime vertex count! -/
theorem boxProd_card_not_prime [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W] :
    ¬ Nat.Prime (Fintype.card (V × W)) := by
  rw [Fintype.card_prod]
  have hV : 1 < Fintype.card V := Fintype.one_lt_card
  have hW : 1 < Fintype.card W := Fintype.one_lt_card
  exact Nat.not_prime_mul (by omega) (by omega)

/-- Cartesian separation by prime order: direct41_lcc (V = 41) and its largest block (V = 17)
    cannot be isomorphic to ANY nontrivial finite Cartesian product G □ H! -/
theorem no_boxProd_iso_of_prime_card {α : Type*} [Fintype α] (hprime : Nat.Prime (Fintype.card α))
    (Γ : SimpleGraph α) {V W : Type*} [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    IsEmpty (Γ ≃g boxProd G H) := by
  refine ⟨fun e => ?_⟩
  have hcard : Fintype.card α = Fintype.card (V × W) := Fintype.card_congr e.toEquiv
  rw [hcard] at hprime
  exact boxProd_card_not_prime hprime

theorem prime_41_and_17 : Nat.Prime 41 ∧ Nat.Prime 17 := by
  constructor <;> norm_num

end CartesianProduct

section DivisorHasse

/-- Positive divisors of N as a subtype. -/
abbrev Divs (N : ℕ) := { d : ℕ // d ∣ N ∧ 0 < d }

/-- Divisor Hasse graph H(N): two divisors are adjacent iff one is a prime multiple of the other. -/
def divisorHasse (N : ℕ) : SimpleGraph (Divs N) where
  Adj x y := (∃ p, Nat.Prime p ∧ y.1 = x.1 * p) ∨ (∃ p, Nat.Prime p ∧ x.1 = y.1 * p)
  symm := ⟨by
    intro x y h
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨p, hp, heq⟩ | ⟨p, hp, heq⟩
    · have := hp.two_le; nlinarith [x.2.2]
    · have := hp.two_le; nlinarith [x.2.2]⟩

/-- Every divisor Hasse graph H(N) for N ≥ 1 is connected (every divisor walks down to 1). -/
theorem divisorHasse_connected {N : ℕ} (_hN : 0 < N) : (divisorHasse N).Connected := by
  let oneV : Divs N := ⟨1, one_dvd N, by norm_num⟩
  have : Nonempty (Divs N) := ⟨oneV⟩
  have hreach_one : ∀ d : ℕ, (hd : d ∣ N ∧ 0 < d) → (divisorHasse N).Reachable ⟨d, hd⟩ oneV := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd
      by_cases h1 : d = 1
      · have heq : (⟨d, hd⟩ : Divs N) = oneV := Subtype.ext h1
        rw [heq]
      · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
        rcases hpd with ⟨q, hq⟩
        have hq_pos : 0 < q := by
          by_contra h0
          have hq0 : q = 0 := by omega
          rw [hq0, mul_zero] at hq
          omega
        have hq_lt : q < d := by nlinarith [hp.two_le]
        have hq_dvd : q ∣ N := dvd_trans ⟨p, by rw [mul_comm, hq]⟩ hd.1
        have hadj : (divisorHasse N).Adj ⟨d, hd⟩ ⟨q, ⟨hq_dvd, hq_pos⟩⟩ :=
          Or.inr ⟨p, hp, by dsimp only; rw [hq, mul_comm]⟩
        exact Reachable.trans hadj.reachable (ih q hq_lt ⟨hq_dvd, hq_pos⟩)
  refine ⟨fun x y => Reachable.trans (hreach_one x.1 x.2) (hreach_one y.1 y.2).symm⟩

/-- Every divisor Hasse graph H(N) is bipartite (2-colored by parity of Ω(d) = cardFactors d). -/
theorem divisorHasse_bipartite (N : ℕ) :
    ∃ col : Divs N → Bool, ∀ x y, (divisorHasse N).Adj x y → col x ≠ col y := by
  refine ⟨fun x => decide (Even (ArithmeticFunction.cardFactors x.1)), fun x y hadj => ?_⟩
  have hstep : ∀ a b p : ℕ, 0 < a → Nat.Prime p → b = a * p →
      decide (Even (ArithmeticFunction.cardFactors a)) ≠
        decide (Even (ArithmeticFunction.cardFactors b)) := by
    intro a b p ha hp hb
    rw [hb, ArithmeticFunction.cardFactors_mul (by omega) hp.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp]
    by_cases he : Even (ArithmeticFunction.cardFactors a)
    · have ho : ¬ Even (ArithmeticFunction.cardFactors a + 1) := by
        rcases he with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
      simp [he, ho]
    · have he' : Even (ArithmeticFunction.cardFactors a + 1) := by
        rcases Nat.even_or_odd (ArithmeticFunction.cardFactors a) with h | ⟨k, hk⟩
        · exact absurd h he
        · exact ⟨k + 1, by omega⟩
      simp [he, he']
  rcases hadj with ⟨p, hp, h⟩ | ⟨p, hp, h⟩
  · exact hstep x.1 y.1 p x.2.2 hp h
  · exact (hstep y.1 x.1 p y.2.2 hp h).symm

/-- Exact graph isomorphism H(a) □ H(b) ≃g H(a * b) for coprime positive integers a, b. -/
def divisorHasseMulIsoSymm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    boxProd (divisorHasse a) (divisorHasse b) ≃g divisorHasse (a * b) where
  toFun y :=
    ⟨y.1.1 * y.2.1, mul_dvd_mul y.1.2.1 y.2.2.1, Nat.mul_pos y.1.2.2 y.2.2.2⟩
  invFun x :=
    (⟨Nat.gcd x.1 a, Nat.gcd_dvd_right x.1 a, Nat.gcd_pos_of_pos_right x.1 ha⟩,
     ⟨Nat.gcd x.1 b, Nat.gcd_dvd_right x.1 b, Nat.gcd_pos_of_pos_right x.1 hb⟩)
  left_inv := by
    rintro ⟨⟨u, hu, hu0⟩, ⟨v, hv, hv0⟩⟩
    have h1 : Nat.gcd (u * v) a = u := by
      have hcop_va : Nat.Coprime v a := hcop.symm.coprime_dvd_left hv
      rw [mul_comm, hcop_va.gcd_mul_left_cancel u, Nat.gcd_eq_left hu]
    have h2 : Nat.gcd (u * v) b = v := by
      have hcop_ub : Nat.Coprime u b := hcop.coprime_dvd_left hu
      rw [hcop_ub.gcd_mul_left_cancel v, Nat.gcd_eq_left hv]
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  right_inv x := by
    apply Subtype.ext
    have h1 : Nat.gcd x.1 a * Nat.gcd x.1 b = Nat.gcd x.1 (a * b) :=
      (Nat.Coprime.gcd_mul x.1 hcop).symm
    exact h1.trans (Nat.gcd_eq_left x.2.1)
  map_rel_iff' := by
    rintro ⟨⟨u₁, hu₁, hu₁0⟩, ⟨v₁, hv₁, hv₁0⟩⟩ ⟨⟨u₂, hu₂, hu₂0⟩, ⟨v₂, hv₂, hv₂0⟩⟩
    have step : ∀ {x₁ y₁ x₂ y₂ : ℕ}, x₁ ∣ a → y₁ ∣ b → x₂ ∣ a → y₂ ∣ b →
        0 < x₁ → 0 < y₁ → 0 < x₂ → 0 < y₂ →
        ((∃ p, Nat.Prime p ∧ x₂ * y₂ = (x₁ * y₁) * p) ↔
          ((∃ p, Nat.Prime p ∧ x₂ = x₁ * p) ∧ y₁ = y₂) ∨
          (x₁ = x₂ ∧ (∃ p, Nat.Prime p ∧ y₂ = y₁ * p))) := by
      intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hx₁0 hy₁0 hx₂0 hy₂0
      constructor
      · rintro ⟨p, hp, heq⟩
        have hpa_or_pb : p ∣ a ∨ p ∣ b := by
          have hpab : p ∣ a * b := dvd_trans ⟨x₁ * y₁, by linarith⟩ (mul_dvd_mul hx₂ hy₂)
          exact hp.dvd_mul.mp hpab
        rcases hpa_or_pb with hpa | hpb
        · have hcop_pb : Nat.Coprime p b := hcop.coprime_dvd_left hpa
          have hcop_x1b : Nat.Coprime x₁ b := hcop.coprime_dvd_left hx₁
          have hcop_x2b : Nat.Coprime x₂ b := hcop.coprime_dvd_left hx₂
          have hy_eq : y₁ = y₂ := by
            have h1 : y₁ ∣ y₂ := (hcop_x2b.symm.coprime_dvd_left hy₁).dvd_of_dvd_mul_left
              ⟨x₁ * p, by linarith⟩
            have h2 : y₂ ∣ y₁ := ((hcop_x1b.mul_left hcop_pb).symm.coprime_dvd_left hy₂).dvd_of_dvd_mul_left
              ⟨x₂, by linarith⟩
            exact Nat.dvd_antisymm h1 h2
          subst hy_eq
          have hx_eq : x₂ = x₁ * p :=
            Nat.eq_of_mul_eq_mul_right hy₁0 (by linarith)
          exact Or.inl ⟨⟨p, hp, hx_eq⟩, rfl⟩
        · have hcop_pa : Nat.Coprime p a := hcop.symm.coprime_dvd_left hpb
          have hcop_y1a : Nat.Coprime y₁ a := hcop.symm.coprime_dvd_left hy₁
          have hcop_y2a : Nat.Coprime y₂ a := hcop.symm.coprime_dvd_left hy₂
          have hx_eq : x₁ = x₂ := by
            have h1 : x₁ ∣ x₂ := (hcop_y2a.symm.coprime_dvd_left hx₁).dvd_of_dvd_mul_right
              ⟨y₁ * p, by linarith⟩
            have h2 : x₂ ∣ x₁ := ((hcop_y1a.mul_left hcop_pa).symm.coprime_dvd_left hx₂).dvd_of_dvd_mul_right
              ⟨y₂, by linarith⟩
            exact Nat.dvd_antisymm h1 h2
          subst hx_eq
          have hy_eq : y₂ = y₁ * p :=
            Nat.eq_of_mul_eq_mul_left hx₁0 (by linarith)
          exact Or.inr ⟨rfl, ⟨p, hp, hy_eq⟩⟩
      · rintro (⟨⟨p, hp, rfl⟩, rfl⟩ | ⟨rfl, ⟨p, hp, rfl⟩⟩)
        · exact ⟨p, hp, by ring⟩
        · exact ⟨p, hp, by ring⟩
    change (∃ p, Nat.Prime p ∧ u₂ * v₂ = (u₁ * v₁) * p) ∨ (∃ p, Nat.Prime p ∧ u₁ * v₁ = (u₂ * v₂) * p) ↔
      (((∃ p, Nat.Prime p ∧ u₂ = u₁ * p) ∨ (∃ p, Nat.Prime p ∧ u₁ = u₂ * p)) ∧ (⟨v₁, hv₁, hv₁0⟩ : Divs b) = ⟨v₂, hv₂, hv₂0⟩) ∨
      ((⟨u₁, hu₁, hu₁0⟩ : Divs a) = ⟨u₂, hu₂, hu₂0⟩ ∧ ((∃ p, Nat.Prime p ∧ v₂ = v₁ * p) ∨ (∃ p, Nat.Prime p ∧ v₁ = v₂ * p)))
    rw [Subtype.mk.injEq, Subtype.mk.injEq,
      step hu₁ hv₁ hu₂ hv₂ hu₁0 hv₁0 hu₂0 hv₂0,
      step hu₂ hv₂ hu₁ hv₁ hu₂0 hv₂0 hu₁0 hv₁0,
      eq_comm (a := v₂) (b := v₁), eq_comm (a := u₂) (b := u₁)]
    constructor
    · rintro ((⟨h, hv⟩ | ⟨hu, h⟩) | (⟨h, hv⟩ | ⟨hu, h⟩))
      · exact Or.inl ⟨Or.inl h, hv⟩
      · exact Or.inr ⟨hu, Or.inl h⟩
      · exact Or.inl ⟨Or.inr h, hv⟩
      · exact Or.inr ⟨hu, Or.inr h⟩
    · rintro (⟨h | h, hv⟩ | ⟨hu, h | h⟩)
      · exact Or.inl (Or.inl ⟨h, hv⟩)
      · exact Or.inr (Or.inl ⟨h, hv⟩)
      · exact Or.inl (Or.inr ⟨hu, h⟩)
      · exact Or.inr (Or.inr ⟨hu, h⟩)

def divisorHasseMulIso {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    divisorHasse (a * b) ≃g boxProd (divisorHasse a) (divisorHasse b) :=
  (divisorHasseMulIsoSymm ha hb hcop).symm

lemma divs_nontrivial {N : ℕ} (hN : 1 < N) : Nontrivial (Divs N) :=
  ⟨⟨⟨1, one_dvd N, by norm_num⟩, ⟨N, dvd_rfl, by omega⟩, fun h => by
    have h1 : (1 : ℕ) = N := congrArg Subtype.val h
    omega⟩⟩

/-- Transfer zero articulation vertices across a graph isomorphism. -/
lemma no_articulation_of_iso {α β : Type*} {Γ₁ : SimpleGraph α} {Γ₂ : SimpleGraph β}
    (e : Γ₁ ≃g Γ₂) (hno : ∀ y : β, ¬ IsArticulation Γ₂ y) :
    ∀ x : α, ¬ IsArticulation Γ₁ x := by
  intro x ⟨a, b, ha, hb, hcut⟩
  refine hno (e x) ⟨e a, e b, fun h => ha (e.injective h), fun h => hb (e.injective h), fun w => ?_⟩
  let w' : Γ₁.Walk a b := (w.map e.symm.toHom).copy (e.symm_apply_apply a) (e.symm_apply_apply b)
  have hmem : x ∈ w'.support := hcut w'
  rw [Walk.support_copy, Walk.support_map, List.mem_map] at hmem
  rcases hmem with ⟨z, hz, hzx⟩
  have hzx' : e.symm z = x := hzx
  have hex : e x = z := by rw [← hzx', e.apply_symm_apply]
  rw [hex]; exact hz

/-- Transfer 100% C₄-coverage across a graph isomorphism. -/
lemma edgeInC4_of_iso {α β : Type*} {Γ₁ : SimpleGraph α} {Γ₂ : SimpleGraph β}
    (e : Γ₁ ≃g Γ₂) (hc4 : ∀ {u v : β}, Γ₂.Adj u v → EdgeInC4 Γ₂ u v)
    {x y : α} (hxy : Γ₁.Adj x y) : EdgeInC4 Γ₁ x y := by
  obtain ⟨z, w, h1, h2, h3, h4, h5, h6, a1, a2, a3, a4⟩ := hc4 ((e.map_rel_iff).mpr hxy)
  refine ⟨e.symm z, e.symm w, fun h => h1 (congrArg e h),
    fun h => h2 (by rw [h, e.apply_symm_apply]),
    fun h => h3 (by rw [h, e.apply_symm_apply]),
    fun h => h4 (by rw [h, e.apply_symm_apply]),
    fun h => h5 (by rw [h, e.apply_symm_apply]),
    fun h => h6 (e.symm.injective h),
    hxy, (e.map_rel_iff).mp (by simpa using a2),
    (e.map_rel_iff).mp (by simpa using a3),
    (e.map_rel_iff).mp (by simpa using a4)⟩

/-- Main divisor-Hasse theorem: for ANY coprime a, b > 1, H(a*b) is connected, bipartite,
    has ZERO articulation vertices (hence hub quotient = K₁), and 100% C₄-coverage! -/
theorem divisorHasse_coprime_properties {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hcop : Nat.Coprime a b) :
    (divisorHasse (a * b)).Connected ∧
    (∀ x, ¬ IsArticulation (divisorHasse (a * b)) x) ∧
    (∀ {x y}, (divisorHasse (a * b)).Adj x y → EdgeInC4 (divisorHasse (a * b)) x y) ∧
    (∃ col : Divs (a * b) → Bool, ∀ x y, (divisorHasse (a * b)).Adj x y → col x ≠ col y) := by
  have : Nontrivial (Divs a) := divs_nontrivial ha
  have : Nontrivial (Divs b) := divs_nontrivial hb
  have hGa := divisorHasse_connected (by omega : 0 < a)
  have hGb := divisorHasse_connected (by omega : 0 < b)
  let e := divisorHasseMulIso (by omega : 0 < a) (by omega : 0 < b) hcop
  refine ⟨divisorHasse_connected (Nat.mul_pos (by omega) (by omega)),
    no_articulation_of_iso e (boxProd_no_articulation hGa hGb),
    fun hxy => edgeInC4_of_iso e (fun h => boxProd_every_edge_in_C4 hGa hGb h) hxy,
    divisorHasse_bipartite (a * b)⟩

/-- Instantiations for N = 720, 1001, and 720720! -/
theorem divisorHasse_720_properties :
    (divisorHasse 720).Connected ∧
    (∀ x, ¬ IsArticulation (divisorHasse 720) x) ∧
    (∀ {x y}, (divisorHasse 720).Adj x y → EdgeInC4 (divisorHasse 720) x y) ∧
    (∃ col : Divs 720 → Bool, ∀ x y, (divisorHasse 720).Adj x y → col x ≠ col y) := by
  simpa using divisorHasse_coprime_properties (a := 16) (b := 45) (by norm_num) (by norm_num) (by decide)

theorem divisorHasse_1001_properties :
    (divisorHasse 1001).Connected ∧
    (∀ x, ¬ IsArticulation (divisorHasse 1001) x) ∧
    (∀ {x y}, (divisorHasse 1001).Adj x y → EdgeInC4 (divisorHasse 1001) x y) ∧
    (∃ col : Divs 1001 → Bool, ∀ x y, (divisorHasse 1001).Adj x y → col x ≠ col y) := by
  simpa using divisorHasse_coprime_properties (a := 7) (b := 143) (by norm_num) (by norm_num) (by decide)

theorem divisorHasse_720720_properties :
    (divisorHasse 720720).Connected ∧
    (∀ x, ¬ IsArticulation (divisorHasse 720720) x) ∧
    (∀ {x y}, (divisorHasse 720720).Adj x y → EdgeInC4 (divisorHasse 720720) x y) ∧
    (∃ col : Divs 720720 → Bool, ∀ x y, (divisorHasse 720720).Adj x y → col x ≠ col y) := by
  simpa using divisorHasse_coprime_properties (a := 720) (b := 1001) (by norm_num) (by norm_num) (by decide)

#print axioms boxProd_no_articulation
#print axioms boxProd_no_leaves
#print axioms boxProd_every_edge_in_C4
#print axioms boxProd_card_not_prime
#print axioms no_boxProd_iso_of_prime_card
#print axioms prime_41_and_17
#print axioms divisorHasse_coprime_properties
#print axioms divisorHasse_720_properties
#print axioms divisorHasse_1001_properties
#print axioms divisorHasse_720720_properties

end DivisorHasse

end HubQuotientSeparation
