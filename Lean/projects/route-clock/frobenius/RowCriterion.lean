import Frobenius900
noncomputable section
namespace RouteFrobenius
open Matrix
variable {K I J L : Type*} [Field K] [Fintype J] [Fintype L]

theorem rank_zero_row (t : Matrix (Fin 1) J K) (B : Matrix J L K) :
    (t*B).rank = 0 ↔ LinearMap.range B.mulVecLin ≤ LinearMap.ker t.mulVecLin := by
  rw [Matrix.rank,Matrix.mulVecLin_mul,LinearMap.range_comp,Submodule.finrank_eq_zero,
    ← le_bot_iff, Submodule.map_le_iff_le_comap, LinearMap.ker]

theorem test_span (B C : Matrix J L K)
    (h : ∀ t : Matrix (Fin 1) J K, (t*B).rank = (t*C).rank) :
    LinearMap.range B.mulVecLin ≤ LinearMap.range C.mulVecLin := by
  classical
  intro v hv
  by_contra hn
  obtain ⟨f,hv',hf⟩ := Submodule.exists_le_ker_of_notMem hn
  let g : (J → K) →ₗ[K] (Fin 1 → K) := LinearMap.pi fun _ => f
  let t := LinearMap.toMatrix' g
  have ht : t.mulVecLin = g := by
    change Matrix.toLin' (LinearMap.toMatrix' g) = g
    rw [Matrix.toLin'_toMatrix']
  have hc : (t*C).rank = 0 := by
    rw [rank_zero_row,ht]
    intro x hx
    rw [LinearMap.mem_ker]
    funext i
    exact LinearMap.mem_ker.mp (hf hx)
  rw [← h t,rank_zero_row,ht] at hc
  exact hv' (congrFun (LinearMap.mem_ker.mp (hc hv)) 0)

theorem row_criterion (σ : K ≃+* K) (B : Matrix J L K) :
    (∀ t : Matrix (Fin 1) J K, (t.map σ * B).rank = (t*B).rank) ↔
      LinearMap.range B.mulVecLin = LinearMap.range (B.map σ).mulVecLin := by
  constructor
  · intro h
    have e (u : Matrix (Fin 1) J K) : (u*B).rank = (u*B.map σ).rank := by
      let t := u.map σ.symm
      have ht : t.map σ = u := by ext; simp [t]
      have hr := rank_map σ (t*B)
      rw [Matrix.map_mul,ht] at hr
      have he := h t
      rw [ht] at he
      exact he.trans hr.symm
    exact le_antisymm (test_span B _ e) (test_span _ B fun t => (e t).symm)
  · intro h t
    have e := rank_map σ (t*B)
    rw [Matrix.map_mul] at e
    rw [← e]
    unfold Matrix.rank
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_comp, h]

theorem all_probes (σ : K ≃+* K) (B : Matrix J L K)
    (h : ∀ t : Matrix (Fin 1) J K, (t.map σ * B).rank = (t*B).rank)
    (T : Matrix I J K) : (T.map σ * B).rank = (T*B).rank := by
  have e := rank_map σ (T*B)
  rw [Matrix.map_mul] at e
  rw [← e]
  unfold Matrix.rank
  rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_comp, (row_criterion σ B).mp h]

theorem frobenius_criterion (p : ℕ) [ExpChar K p] [PerfectRing K p] (B : Matrix J L K) :
    (∀ t : Matrix (Fin 1) J K, (t.map (fun x => x^p) * B).rank = (t*B).rank) ↔
      LinearMap.range B.mulVecLin = LinearMap.range (B.map (fun x => x^p)).mulVecLin :=
  row_criterion (frobeniusEquiv K p) B
end RouteFrobenius
