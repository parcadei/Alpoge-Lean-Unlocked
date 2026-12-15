module
public import P.FinsetSumMemCone_M52545
public import P.WeightedFiberComparison_M05796
public import P.WeightedFiberEstimate_M51880
import P.PolarConeSmulAdd_M19620
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.FinsetSumCharacterCongr_M81169
import P.ExistsMaximalIdealOfValuation_M89781
import P.ResidueWeightEqSucc_M71103
import P.FiltrationSumProjection_M65838
import P.FinsetSumCharacterCongr_M94857
import P.LieRepresentationOfAdjointGeneration_M09290
import P.MatrixBoundsOfEntrywiseApprox_M79006
import P.EventFunctionalMono_M01722
import P.ExistsUniformTraceBound_M17797

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

def parameter_fiber_set {Γ : Type} (Z : characteristic_locus → Γ) : Set h.W.M.F := {x | bou_100 Z x ∧ mem_polar_cone_1 x}

theorem box_cone_of_observable {Γ : Type} (Z : characteristic_locus → Γ) : BoxCone (parameter_fiber_set h Z) := by
  refine ⟨⟨ProjectiveKobayashiChain.bounded_parameter_set_at_zero Z, PrimeAverages.zero_mem_polar_cone⟩, fun c x hx => ⟨ModularMeasure_3.bounded_and_zero_smul hx.1 c,
    h.polar_cone_smul_add.2.2 c x hx.2⟩, fun x hx y hy => ⟨ModularMeasure_3.exists_uniform_witt_bound_1 hx.1 hy.1, h.polar_cone_smul_add.2.1 x y hx.2 hy.2⟩⟩

theorem dist_character_sum_le_1 {κ : Type} [Fintype κ] {Γ : κ → Type} {h_loc_24608 : ∀ k, characteristic_locus → Γ k} (hX : joint_observable_condition h_loc_24608)
    {x x' : κ → h.W.M.F} (hx : ∀ k, x k ∈ parameter_fiber_set h (h_loc_24608 k)) (hx' : ∀ k, x' k ∈ parameter_fiber_set h (h_loc_24608 k)) :
    dist (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ x' = prime_power_fiber_scaling_finset_sum Finset.univ fun k => x k ⊞₂ x' k := by
  haveI := h.is_dense_of_hypotheses
  obtain ⟨-, hd, -, hb⟩ := independent_box_cone_estimate (W := h.W) (Z' := fun _ : characteristic_locus => ()) hX
    (ResidueSums.indep_const_of_loc (Loc.wei_100 hX.1)) (fun k => box_cone_of_observable h (h_loc_24608 k))
    (fun k y hy => ⟨hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (ProjectiveKobayashiChain.bounded_parameter_set_at_zero _) (ProjectiveKobayashiChain.bounded_parameter_set_at_zero _)
  refine ⟨?_, hb⟩
  simpa using hd

end com_125.Field.Quantitative_1
