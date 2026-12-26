import Mathlib

namespace DirectedDiamondProduct

/-- Simple asymmetric (orientation-strict) directed graph; includes every DAG and Hasse diagram. -/
structure Digraph (α : Type*) where
  Rel : α → α → Prop
  irrefl : ∀ x, ¬ Rel x x
  asymm : ∀ x y, Rel x y → ¬ Rel y x

/-- Directed Cartesian product G □→ H. -/
def boxDag {V W : Type*} (G : Digraph V) (H : Digraph W) : Digraph (V × W) where
  Rel x y := (G.Rel x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ H.Rel x.2 y.2)
  irrefl := by
    rintro ⟨u, v⟩ (⟨h, _⟩ | ⟨_, h⟩)
    · exact G.irrefl u h
    · exact H.irrefl v h
  asymm := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ (⟨h1, rfl⟩ | ⟨rfl, h1⟩) (⟨h2, heq⟩ | ⟨heq, h2⟩)
    · exact G.asymm u₁ u₂ h1 h2
    · have hu : u₂ = u₁ := heq; exact G.irrefl u₁ (hu ▸ h1)
    · have hv : v₂ = v₁ := heq; exact H.irrefl v₁ (hv ▸ h1)
    · exact H.asymm v₁ v₂ h1 h2

/-- Underlying undirected adjacency of a digraph. -/
def UndirAdj {α : Type*} (D : Digraph α) (x y : α) : Prop :=
  D.Rel x y ∨ D.Rel y x

/-- Raw directed diamond: a → b, a → c, b → d, c → d with pairwise distinct vertices. -/
def IsDirectedDiamond {α : Type*} (D : Digraph α) (a b c d : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  D.Rel a b ∧ D.Rel a c ∧ D.Rel b d ∧ D.Rel c d

/-- Induced directed diamond (chord-free square): a directed diamond with no a–d or b–c edge. -/
def IsInducedDiamond {α : Type*} (D : Digraph α) (a b c d : α) : Prop :=
  IsDirectedDiamond D a b c d ∧ ¬ UndirAdj D a d ∧ ¬ UndirAdj D b c

/-- 1. Unique orthogonal diamond completion in ANY directed Cartesian product G □→ H:
    given a = (u, v) with horizontal edge a → (u', v) and vertical edge a → (u, v'),
    d = (u', v') is the UNIQUE common out-neighbor of (u', v) and (u, v') in G □→ H,
    and it forms an INDUCED directed diamond! -/
theorem boxDag_unique_orthogonal_completion {V W : Type*} (G : Digraph V) (H : Digraph W)
    {u u' : V} {v v' : W} (hu : G.Rel u u') (hv : H.Rel v v') :
    IsInducedDiamond (boxDag G H) (u, v) (u', v) (u, v') (u', v') ∧
    ∀ d : V × W, (boxDag G H).Rel (u', v) d → (boxDag G H).Rel (u, v') d → d = (u', v') := by
  have hune : u ≠ u' := fun h => G.irrefl u (h ▸ hu)
  have hvne : v ≠ v' := fun h => H.irrefl v (h ▸ hv)
  have huniq : ∀ d : V × W,
      (boxDag G H).Rel (u', v) d → (boxDag G H).Rel (u, v') d → d = (u', v') := by
    rintro ⟨du, dv⟩ (⟨h1, rfl⟩ | ⟨rfl, h1⟩) (⟨h2, hdv⟩ | ⟨hdu, h2⟩)
    · exfalso; exact hvne hdv.symm
    · exfalso; exact H.asymm v v' hv h2
    · exact Prod.ext rfl hdv.symm
    · exfalso; exact hune hdu
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_,
      Or.inl ⟨hu, rfl⟩, Or.inr ⟨rfl, hv⟩, Or.inr ⟨rfl, hv⟩, Or.inl ⟨hu, rfl⟩⟩, ?_, ?_⟩, huniq⟩
  · intro h; exact hune (congrArg Prod.fst h)
  · intro h; exact hvne (congrArg Prod.snd h)
  · intro h; exact hune (congrArg Prod.fst h)
  · intro h; exact hune (congrArg Prod.fst h).symm
  · intro h; exact hvne (congrArg Prod.snd h)
  · intro h; exact hune (congrArg Prod.fst h)
  · rintro ((⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩))
    · exact hvne h
    · exact hune h
    · exact hvne h.symm
    · exact hune h.symm
  · rintro ((⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩))
    · exact hvne h
    · exact hune h.symm
    · exact hvne h.symm
    · exact hune h

/-- 2. 100% induced-diamond edge coverage in G □→ H whenever every vertex of G and H
    has at least one incident directed edge (in-edge or out-edge). -/
def EdgeInInducedDiamond {α : Type*} (D : Digraph α) (x y : α) : Prop :=
  ∃ a b c d : α, IsInducedDiamond D a b c d ∧
    ((x = a ∧ y = b) ∨ (x = a ∧ y = c) ∨ (x = b ∧ y = d) ∨ (x = c ∧ y = d))

theorem boxDag_every_edge_in_induced_diamond {V W : Type*} (G : Digraph V) (H : Digraph W)
    (hG : ∀ u : V, (∃ u', G.Rel u u') ∨ (∃ u', G.Rel u' u))
    (hH : ∀ v : W, (∃ v', H.Rel v v') ∨ (∃ v', H.Rel v' v))
    {x y : V × W} (hxy : (boxDag G H).Rel x y) :
    EdgeInInducedDiamond (boxDag G H) x y := by
  rcases x with ⟨u₁, v₁⟩
  rcases y with ⟨u₂, v₂⟩
  rcases hxy with ⟨hu, rfl⟩ | ⟨rfl, hv⟩
  · rcases hH v₁ with ⟨v', hv'⟩ | ⟨v', hv'⟩
    · exact ⟨(u₁, v₁), (u₂, v₁), (u₁, v'), (u₂, v'),
        (boxDag_unique_orthogonal_completion G H hu hv').1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(u₁, v'), (u₂, v'), (u₁, v₁), (u₂, v₁),
        (boxDag_unique_orthogonal_completion G H hu hv').1, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  · rcases hG u₁ with ⟨u', hu'⟩ | ⟨u', hu'⟩
    · exact ⟨(u₁, v₁), (u', v₁), (u₁, v₂), (u', v₂),
        (boxDag_unique_orthogonal_completion G H hu' hv).1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨(u', v₁), (u₁, v₁), (u', v₂), (u₁, v₂),
        (boxDag_unique_orthogonal_completion G H hu' hv).1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

/-- 3. Divisor Hasse DAG H→(N): oriented upward d → d*p for prime p. -/
abbrev Divs (N : ℕ) := { d : ℕ // d ∣ N ∧ 0 < d }

def divisorHasseDag (N : ℕ) : Digraph (Divs N) where
  Rel x y := ∃ p : ℕ, Nat.Prime p ∧ y.1 = x.1 * p
  irrefl := by
    rintro x ⟨p, hp, h⟩
    have := hp.two_le
    nlinarith [x.2.2]
  asymm := by
    rintro x y ⟨p, hp, h1⟩ ⟨q, hq, h2⟩
    have := hp.two_le; have := hq.two_le
    nlinarith [x.2.2, y.2.2, h1, h2]

/-- In ANY divisor Hasse DAG H→(N):
    (a) EVERY directed diamond is strictly INDUCED (zero a–d or b–c chords!),
    (b) EVERY pair of distinct out-neighbors (b, c) of a has AT MOST ONE common out-neighbor d
        (ruling out K_{2,2}/multi-completion obstructions like extract42's 21 induced multi-completions!). -/
theorem divisorHasseDag_diamond_induced_and_unique (N : ℕ) {a b c d : Divs N}
    (h : IsDirectedDiamond (divisorHasseDag N) a b c d) :
    IsInducedDiamond (divisorHasseDag N) a b c d ∧
    ∀ d' : Divs N, (divisorHasseDag N).Rel b d' → (divisorHasseDag N).Rel c d' → d' = d := by
  have h_orig := h
  obtain ⟨_, _, _, hbc, _, _, ⟨p, hp, hbp⟩, ⟨q, hq, hcq⟩, ⟨r, hr, hdr⟩, ⟨s, hs, hds⟩⟩ := h
  have hpq : p ≠ q := fun heq => hbc (Subtype.ext (by rw [hbp, hcq, heq]))
  have hpr : p * r = q * s := by
    have h1 : a.1 * (p * r) = a.1 * (q * s) := by
      calc a.1 * (p * r) = (a.1 * p) * r := by ring
        _ = d.1 := by rw [← hbp, ← hdr]
        _ = (a.1 * q) * s := by rw [hds, hcq]
        _ = a.1 * (q * s) := by ring
    exact Nat.eq_of_mul_eq_mul_left a.2.2 h1
  have hrq : r = q := by
    have hq_dvd : q ∣ p * r := ⟨s, hpr⟩
    rcases hq.dvd_mul.mp hq_dvd with hqp | hqr
    · exfalso; exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm
    · exact ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr).symm
  have hd_val : d.1 = a.1 * p * q := by rw [hdr, hbp, hrq]
  have hno_ad : ¬ UndirAdj (divisorHasseDag N) a d := by
    rintro (⟨t, ht, hdt⟩ | ⟨t, ht, hat⟩)
    · have ht_eq : t = p * q := by
        have : a.1 * t = a.1 * (p * q) := by
          calc a.1 * t = d.1 := hdt.symm
            _ = a.1 * p * q := hd_val
            _ = a.1 * (p * q) := by ring
        exact Nat.eq_of_mul_eq_mul_left a.2.2 this
      exact Nat.not_prime_mul (Nat.ne_of_gt hp.one_lt) (Nat.ne_of_gt hq.one_lt) (ht_eq ▸ ht)
    · have := hp.two_le; have := hq.two_le; have := ht.two_le
      nlinarith [a.2.2, hd_val, hat]
  have hno_bc : ¬ UndirAdj (divisorHasseDag N) b c := by
    rintro (⟨t, ht, hct⟩ | ⟨t, ht, hbt⟩)
    · have hq_eq : q = p * t := Nat.eq_of_mul_eq_mul_left a.2.2 (by
        calc a.1 * q = c.1 := hcq.symm
          _ = b.1 * t := hct
          _ = (a.1 * p) * t := by rw [hbp]
          _ = a.1 * (p * t) := by ring)
      exact Nat.not_prime_mul (Nat.ne_of_gt hp.one_lt) (Nat.ne_of_gt ht.one_lt) (hq_eq ▸ hq)
    · have hp_eq : p = q * t := Nat.eq_of_mul_eq_mul_left a.2.2 (by
        calc a.1 * p = b.1 := hbp.symm
          _ = c.1 * t := hbt
          _ = (a.1 * q) * t := by rw [hcq]
          _ = a.1 * (q * t) := by ring)
      exact Nat.not_prime_mul (Nat.ne_of_gt hq.one_lt) (Nat.ne_of_gt ht.one_lt) (hp_eq ▸ hp)
  refine ⟨⟨h_orig, hno_ad, hno_bc⟩, fun d' ⟨r', hr', hdr'⟩ ⟨s', hs', hds'⟩ => ?_⟩
  have hpr' : p * r' = q * s' := by
    have h1 : a.1 * (p * r') = a.1 * (q * s') := by
      calc a.1 * (p * r') = (a.1 * p) * r' := by ring
        _ = d'.1 := by rw [← hbp, ← hdr']
        _ = (a.1 * q) * s' := by rw [hds', hcq]
        _ = a.1 * (q * s') := by ring
    exact Nat.eq_of_mul_eq_mul_left a.2.2 h1
  have hr'q : r' = q := by
    have hq_dvd : q ∣ p * r' := ⟨s', hpr'⟩
    rcases hq.dvd_mul.mp hq_dvd with hqp | hqr'
    · exfalso; exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm
    · exact ((Nat.prime_dvd_prime_iff_eq hq hr').mp hqr').symm
  exact Subtype.ext (by rw [hdr', hbp, hr'q, ← hd_val])

/-- Digraph isomorphism (directed). -/
structure DigraphIso {α β : Type*} (D₁ : Digraph α) (D₂ : Digraph β) where
  toEquiv : α ≃ β
  map_rel_iff : ∀ x y, D₂.Rel (toEquiv x) (toEquiv y) ↔ D₁.Rel x y

/-- Exact directed product isomorphism H→(a) □→ H→(b) ≃ H→(a * b) for coprime a, b > 0. -/
def divisorHasseDagMulIso {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    DigraphIso (boxDag (divisorHasseDag a) (divisorHasseDag b)) (divisorHasseDag (a * b)) where
  toEquiv := {
    toFun := fun y => ⟨y.1.1 * y.2.1, mul_dvd_mul y.1.2.1 y.2.2.1, Nat.mul_pos y.1.2.2 y.2.2.2⟩
    invFun := fun x =>
      (⟨Nat.gcd x.1 a, Nat.gcd_dvd_right x.1 a, Nat.gcd_pos_of_pos_right x.1 ha⟩,
       ⟨Nat.gcd x.1 b, Nat.gcd_dvd_right x.1 b, Nat.gcd_pos_of_pos_right x.1 hb⟩)
    left_inv := by
      rintro ⟨⟨u, hu, hu0⟩, ⟨v, hv, hv0⟩⟩
      have h1 : Nat.gcd (u * v) a = u := by
        rw [mul_comm, (hcop.symm.coprime_dvd_left hv).gcd_mul_left_cancel u, Nat.gcd_eq_left hu]
      have h2 : Nat.gcd (u * v) b = v := by
        rw [(hcop.coprime_dvd_left hu).gcd_mul_left_cancel v, Nat.gcd_eq_left hv]
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    right_inv := fun x => Subtype.ext ((Nat.Coprime.gcd_mul x.1 hcop).symm.trans (Nat.gcd_eq_left x.2.1))
  }
  map_rel_iff := by
    rintro ⟨⟨u₁, hu₁, hu₁0⟩, ⟨v₁, hv₁, hv₁0⟩⟩ ⟨⟨u₂, hu₂, hu₂0⟩, ⟨v₂, hv₂, hv₂0⟩⟩
    change (∃ p, Nat.Prime p ∧ u₂ * v₂ = (u₁ * v₁) * p) ↔
      ((∃ p, Nat.Prime p ∧ u₂ = u₁ * p) ∧ (⟨v₁, hv₁, hv₁0⟩ : Divs b) = ⟨v₂, hv₂, hv₂0⟩) ∨
      ((⟨u₁, hu₁, hu₁0⟩ : Divs a) = ⟨u₂, hu₂, hu₂0⟩ ∧ (∃ p, Nat.Prime p ∧ v₂ = v₁ * p))
    rw [Subtype.mk.injEq, Subtype.mk.injEq]
    constructor
    · rintro ⟨p, hp, heq⟩
      have hpab : p ∣ a * b := dvd_trans ⟨u₁ * v₁, by linarith⟩ (mul_dvd_mul hu₂ hv₂)
      rcases hp.dvd_mul.mp hpab with hpa | hpb
      · have hcop_pb : Nat.Coprime p b := hcop.coprime_dvd_left hpa
        have hcop_u1b : Nat.Coprime u₁ b := hcop.coprime_dvd_left hu₁
        have hcop_u2b : Nat.Coprime u₂ b := hcop.coprime_dvd_left hu₂
        have hv_eq : v₁ = v₂ := by
          have h1 : v₁ ∣ v₂ := (hcop_u2b.symm.coprime_dvd_left hv₁).dvd_of_dvd_mul_left ⟨u₁ * p, by linarith⟩
          have h2 : v₂ ∣ v₁ := ((hcop_u1b.mul_left hcop_pb).symm.coprime_dvd_left hv₂).dvd_of_dvd_mul_left ⟨u₂, by linarith⟩
          exact Nat.dvd_antisymm h1 h2
        subst hv_eq
        exact Or.inl ⟨⟨p, hp, Nat.eq_of_mul_eq_mul_right hv₁0 (by linarith)⟩, rfl⟩
      · have hcop_pa : Nat.Coprime p a := hcop.symm.coprime_dvd_left hpb
        have hcop_v1a : Nat.Coprime v₁ a := hcop.symm.coprime_dvd_left hv₁
        have hcop_v2a : Nat.Coprime v₂ a := hcop.symm.coprime_dvd_left hv₂
        have hu_eq : u₁ = u₂ := by
          have h1 : u₁ ∣ u₂ := (hcop_v2a.symm.coprime_dvd_left hu₁).dvd_of_dvd_mul_right ⟨v₁ * p, by linarith⟩
          have h2 : u₂ ∣ u₁ := ((hcop_v1a.mul_left hcop_pa).symm.coprime_dvd_left hu₂).dvd_of_dvd_mul_right ⟨v₂, by linarith⟩
          exact Nat.dvd_antisymm h1 h2
        subst hu_eq
        exact Or.inr ⟨rfl, ⟨p, hp, Nat.eq_of_mul_eq_mul_left hu₁0 (by linarith)⟩⟩
    · rintro (⟨⟨p, hp, rfl⟩, rfl⟩ | ⟨rfl, ⟨p, hp, rfl⟩⟩)
      · exact ⟨p, hp, by ring⟩
      · exact ⟨p, hp, by ring⟩

lemma divisorHasseDag_incident {N : ℕ} (hN : 1 < N) (x : Divs N) :
    (∃ y, (divisorHasseDag N).Rel x y) ∨ (∃ y, (divisorHasseDag N).Rel y x) := by
  by_cases h1 : x.1 = 1
  · obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
    exact Or.inl ⟨⟨p, hpN, hp.pos⟩, ⟨p, hp, by simp [h1]⟩⟩
  · obtain ⟨p, hp, q, hq⟩ := Nat.exists_prime_and_dvd h1
    have hq_pos : 0 < q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      have := x.2.2; omega
    have hqN : q ∣ N := dvd_trans ⟨p, by rw [mul_comm, hq]⟩ x.2.1
    exact Or.inr ⟨⟨q, hqN, hq_pos⟩, ⟨p, hp, by dsimp only; rw [hq, mul_comm]⟩⟩

lemma edgeInInducedDiamond_of_iso {α β : Type*} {D₁ : Digraph α} {D₂ : Digraph β}
    (e : DigraphIso D₁ D₂)
    (hcov : ∀ {u v : α}, D₁.Rel u v → EdgeInInducedDiamond D₁ u v)
    {x y : β} (hxy : D₂.Rel x y) : EdgeInInducedDiamond D₂ x y := by
  have hxy' : D₁.Rel (e.toEquiv.symm x) (e.toEquiv.symm y) := by
    rw [← e.map_rel_iff, e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply]; exact hxy
  obtain ⟨a, b, c, d, ⟨⟨h1,h2,h3,h4,h5,h6,r1,r2,r3,r4⟩, nad, nbc⟩, hpos⟩ := hcov hxy'
  refine ⟨e.toEquiv a, e.toEquiv b, e.toEquiv c, e.toEquiv d,
    ⟨⟨fun h => h1 (e.toEquiv.injective h), fun h => h2 (e.toEquiv.injective h),
      fun h => h3 (e.toEquiv.injective h), fun h => h4 (e.toEquiv.injective h),
      fun h => h5 (e.toEquiv.injective h), fun h => h6 (e.toEquiv.injective h),
      (e.map_rel_iff a b).mpr r1, (e.map_rel_iff a c).mpr r2,
      (e.map_rel_iff b d).mpr r3, (e.map_rel_iff c d).mpr r4⟩,
     fun h => nad (h.imp (e.map_rel_iff a d).mp (e.map_rel_iff d a).mp),
     fun h => nbc (h.imp (e.map_rel_iff b c).mp (e.map_rel_iff c b).mp)⟩, ?_⟩
  rcases hpos with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inl ⟨by rw [← hx, e.toEquiv.apply_symm_apply], by rw [← hy, e.toEquiv.apply_symm_apply]⟩
  · exact Or.inr (Or.inl ⟨by rw [← hx, e.toEquiv.apply_symm_apply], by rw [← hy, e.toEquiv.apply_symm_apply]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by rw [← hx, e.toEquiv.apply_symm_apply], by rw [← hy, e.toEquiv.apply_symm_apply]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by rw [← hx, e.toEquiv.apply_symm_apply], by rw [← hy, e.toEquiv.apply_symm_apply]⟩))

/-- 4. Complete directed-diamond product theorem for H→(a * b) (coprime a, b > 1):
    100% induced-diamond edge coverage, 0 chorded diamonds, and unique diamond completion! -/
theorem divisorHasseDag_coprime_diamond_criterion {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hcop : Nat.Coprime a b) :
    (∀ {x y}, (divisorHasseDag (a * b)).Rel x y → EdgeInInducedDiamond (divisorHasseDag (a * b)) x y) ∧
    (∀ {u v w z}, IsDirectedDiamond (divisorHasseDag (a * b)) u v w z →
      IsInducedDiamond (divisorHasseDag (a * b)) u v w z ∧
      ∀ z', (divisorHasseDag (a * b)).Rel v z' → (divisorHasseDag (a * b)).Rel w z' → z' = z) := by
  let e := divisorHasseDagMulIso (by omega : 0 < a) (by omega : 0 < b) hcop
  refine ⟨fun hxy => edgeInInducedDiamond_of_iso e
      (fun h => boxDag_every_edge_in_induced_diamond (divisorHasseDag a) (divisorHasseDag b)
        (divisorHasseDag_incident ha) (divisorHasseDag_incident hb) h) hxy,
    fun hd => divisorHasseDag_diamond_induced_and_unique (a * b) hd⟩

theorem divisorHasseDag_720_criterion :
    (∀ {x y}, (divisorHasseDag 720).Rel x y → EdgeInInducedDiamond (divisorHasseDag 720) x y) ∧
    (∀ {u v w z}, IsDirectedDiamond (divisorHasseDag 720) u v w z →
      IsInducedDiamond (divisorHasseDag 720) u v w z ∧
      ∀ z', (divisorHasseDag 720).Rel v z' → (divisorHasseDag 720).Rel w z' → z' = z) := by
  simpa using divisorHasseDag_coprime_diamond_criterion (a := 16) (b := 45) (by norm_num) (by norm_num) (by decide)

theorem divisorHasseDag_1001_criterion :
    (∀ {x y}, (divisorHasseDag 1001).Rel x y → EdgeInInducedDiamond (divisorHasseDag 1001) x y) ∧
    (∀ {u v w z}, IsDirectedDiamond (divisorHasseDag 1001) u v w z →
      IsInducedDiamond (divisorHasseDag 1001) u v w z ∧
      ∀ z', (divisorHasseDag 1001).Rel v z' → (divisorHasseDag 1001).Rel w z' → z' = z) := by
  simpa using divisorHasseDag_coprime_diamond_criterion (a := 7) (b := 143) (by norm_num) (by norm_num) (by decide)

theorem divisorHasseDag_720720_criterion :
    (∀ {x y}, (divisorHasseDag 720720).Rel x y → EdgeInInducedDiamond (divisorHasseDag 720720) x y) ∧
    (∀ {u v w z}, IsDirectedDiamond (divisorHasseDag 720720) u v w z →
      IsInducedDiamond (divisorHasseDag 720720) u v w z ∧
      ∀ z', (divisorHasseDag 720720).Rel v z' → (divisorHasseDag 720720).Rel w z' → z' = z) := by
  simpa using divisorHasseDag_coprime_diamond_criterion (a := 720) (b := 1001) (by norm_num) (by norm_num) (by decide)

/-- 5. Positive subproduct model P_3 □→ P_2 (6 vertices, 7 directed edges, 100% induced-diamond covered),
    realized inside extract42.log in both LayerBalance and WindCap! -/
def dirPath (n : ℕ) : Digraph (Fin n) where
  Rel i j := i.1 + 1 = j.1
  irrefl := fun i h => by omega
  asymm := fun i j h1 h2 => by omega

theorem positive_subproduct_P3_box_P2 :
    (∀ {x y}, (boxDag (dirPath 3) (dirPath 2)).Rel x y →
      EdgeInInducedDiamond (boxDag (dirPath 3) (dirPath 2)) x y) ∧
    IsInducedDiamond (boxDag (dirPath 3) (dirPath 2)) (0, 0) (1, 0) (0, 1) (1, 1) ∧
    IsInducedDiamond (boxDag (dirPath 3) (dirPath 2)) (1, 0) (2, 0) (1, 1) (2, 1) := by
  have h3 : ∀ i : Fin 3, (∃ j, (dirPath 3).Rel i j) ∨ (∃ j, (dirPath 3).Rel j i) := by
    intro i; fin_cases i
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inl ⟨2, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
  have h2 : ∀ i : Fin 2, (∃ j, (dirPath 2).Rel i j) ∨ (∃ j, (dirPath 2).Rel j i) := by
    intro i; fin_cases i
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr ⟨0, rfl⟩
  refine ⟨fun hxy => boxDag_every_edge_in_induced_diamond (dirPath 3) (dirPath 2) h3 h2 hxy,
    (boxDag_unique_orthogonal_completion (dirPath 3) (dirPath 2) (u := 0) (u' := 1) (v := 0) (v' := 1) rfl rfl).1,
    (boxDag_unique_orthogonal_completion (dirPath 3) (dirPath 2) (u := 1) (u' := 2) (v := 0) (v' := 1) rfl rfl).1⟩

#print axioms boxDag_unique_orthogonal_completion
#print axioms boxDag_every_edge_in_induced_diamond
#print axioms divisorHasseDag_diamond_induced_and_unique
#print axioms divisorHasseDag_coprime_diamond_criterion
#print axioms divisorHasseDag_720_criterion
#print axioms divisorHasseDag_1001_criterion
#print axioms divisorHasseDag_720720_criterion
#print axioms positive_subproduct_P3_box_P2

end DirectedDiamondProduct
