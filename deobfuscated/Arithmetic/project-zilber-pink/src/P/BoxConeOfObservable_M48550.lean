module
public import P.FinsetSumMemCone_M52545
public import P.DistResidueMapLe_M30227
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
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
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (A : DenseRationalPlaceSystem)

def parameter_fiber_set {Γ : Type} (Z : characteristic_locus → Γ) : Set A.M.F := {x | bou_100 Z x ∧ x.mul_volume_ball_le_lintegral_of_circle_average = 0}

theorem box_cone_of_observable {Γ : Type} (Z : characteristic_locus → Γ) : BoxCone (parameter_fiber_set A Z) := by
  refine ⟨⟨ProjectiveKobayashiChain.bounded_parameter_set_at_zero Z, Mri_100.projection_eq_zero_of_galois⟩, fun c x hx => ⟨ModularMeasure_3.bounded_and_zero_smul hx.1 c, ?_⟩,
    fun x hx y hy => ⟨ModularMeasure_3.exists_uniform_witt_bound_1 hx.1 hy.1, ?_⟩⟩
  · rw [Mri_100.residue_weight_eq_succ, hx.2, mul_zero]
  · rw [Mri_100.filtration_sum_projection, hx.2, hy.2, add_zero]

theorem dist_character_sum_le_1 {κ : Type} [Fintype κ] {Γ : κ → Type} {h_loc_24608 : ∀ k, characteristic_locus → Γ k} (hX : joint_observable_condition h_loc_24608)
    {x x' : κ → A.M.F} (hx : ∀ k, x k ∈ parameter_fiber_set A (h_loc_24608 k)) (hx' : ∀ k, x' k ∈ parameter_fiber_set A (h_loc_24608 k)) :
    dist (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ x' = prime_power_fiber_scaling_finset_sum Finset.univ fun k => x k ⊞₂ x' k := by
  obtain ⟨-, hd, -, hb⟩ := independent_box_cone_estimate (W := A.toNormalizedMeasureAction) (Z' := fun _ : characteristic_locus => ()) hX
    (ResidueSums.indep_const_of_loc (Loc.wei_100 hX.1)) (fun k => box_cone_of_observable A (h_loc_24608 k))
    (fun k y hy => ⟨mem_polar_cone_of_action_eq_zero hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (ProjectiveKobayashiChain.bounded_parameter_set_at_zero _) (ProjectiveKobayashiChain.bounded_parameter_set_at_zero _)
  refine ⟨?_, hb⟩
  simpa using hd

end com_125
