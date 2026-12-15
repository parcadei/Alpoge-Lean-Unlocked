module
public import P.PolynomialTransformDegreeBound_M51897
public import P.ProjectiveCombinationIndexBound_M59165
public import P.ProjectiveFiberAtZero_M22403

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.ring_lift_compatible
open Ari_102 Ari_102.weighted_atlas_transform Ari_102.PrimeLocalAnalysis MetricCone

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {F G : K[X]} {𝔟 : SaturatedSiegelFamilyData M}

theorem rational_map_model_bound (hFG : IsCoprime F G) (hδ : 1 ≤ polynomial_pair_index F G) (h_loc_701 : 𝔟.polynomial_measure_principle) (s : OnePoint K) (z : M.F) :
    (finite_place_order s (polynomial_pair_index F G) (projective_polynomial_combination (rational_map_apply F G s) F G) : ℝ) * 𝔟.estimate_of_single_depth_weight (projective_point_matrix (rational_map_apply F G s)) z ≤
      (transform_model_data F G (polynomial_pair_index F G) 𝔟).estimate_of_single_depth_weight (projective_point_matrix s)
        ((finite_place_order s (polynomial_pair_index F G) (projective_polynomial_combination (rational_map_apply F G s) F G) : ℝ≥0) • z) := by
  exact CharacteristicPolynomial.projective_combination_index_bound_1
    (fun _ _ _ hFG hδ h_loc_701 hψ z => HeightOneIntegrability.projective_combination_order_at_zero hFG hδ h_loc_701 hψ z) hFG hδ h_loc_701 s z

end ExtendedRiemannHypothesis_1.ring_lift_compatible
