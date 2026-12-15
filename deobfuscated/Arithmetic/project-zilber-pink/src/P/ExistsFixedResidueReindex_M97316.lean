module
public import P.FlatUltrafilterModel_M04735
public import P.ExistsLipschitzRemainder_M12605

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

theorem exists_fixed_residue_reindex {q₀ q' : ℕ} [NeZero q₀] [NeZero q'] {X : characteristic_locus → ZMod q₀} {Y : characteristic_locus → ZMod q'}
    (h : siegel_uniformization_1 (exi_114 X Y)) (v : ℤ) :
    ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g X = valuation_of_directional_difference X (fun o => -v * exists_uniform_adjoint_residual_bound Y o) ∧ prime_power_lift_condition_reindex g Y = Y := by
  obtain ⟨hX, -, hXY⟩ := uniform_pair_iff.1 h
  obtain ⟨g, hg, h_loc_2516⟩ := exists_reindex_of_indep hX hXY fun y => Equiv.addRight (((-v * ((y.val : ℕ) : ℤ) : ℤ) : ZMod q₀))
  refine ⟨g, ?_, h_loc_2516⟩
  rw [hg]
  funext o
  simp [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound]

end com_125
