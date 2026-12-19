import ChainWitness
import ChainContrast

noncomputable section
namespace SignedCut.Scales.Sieve.Gram.Example
open SignedCut.Scales.Dilation
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem contrast_witness :
    let a := A 2 7 2
    let S := dot 3 a (model 7 2)
    let E := energy 3 a
    271 / 100 * E < S ∧ S < 277 / 100 * E := by
  have b := chain_interval 7 2 3 (1/4) (-212/1000) (111/1000)
    (-394/1000) (91/1000) (by norm_num)
  have e (t : ℕ) : model 7 2 t = L 7 2 t - K 7 2 t := rfl
  dsimp only
  constructor
  · apply lt_of_lt_of_le _ b.1
    norm_num [cost,energy,diff,trend,dot,Finset.sum_range_succ,e,a0,l0,k0,a1,l1,k1,a2,l2,k2]
  · apply lt_of_le_of_lt b.2
    norm_num [cost,energy,diff,trend,dot,Finset.sum_range_succ,e,a0,l0,k0,a1,l1,k1,a2,l2,k2]
end SignedCut.Scales.Sieve.Gram.Example
