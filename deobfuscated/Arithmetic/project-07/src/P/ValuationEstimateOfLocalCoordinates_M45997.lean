module

public import P.InfAffineRelationsDepthOne_M35792
public import P.PrimrecCoordinateEqZero_M42804

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition

open MetricCone
namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)
@[reducible] def valuation_estimate_of_local_coordinates : EquivariantCone R where
  X := S.X
  smul_box_add g x y := Subtype.ext (S.projective_action_add g x.1 y.1)
  smul_comm_1 g t x := Subtype.ext (S.projective_action_smul g t x.1)
  bilinear_form_smul_invariant_1 g x y := S.projective_action_preserves_form g x.1 y.1
  D := S.D
  degree_nonneg_of_rank_zero := S.degree_nonneg_of_rank_zero
  density_shift_smul := S.density_shift_smul
  functional_smul := S.functional_smul
  lower_semicontinuous_functional := S.lower_semicontinuous_functional
  bdd := S.derivation_coordinate_valuation
  clip := S.prime_weight_bound_of_uniform_estimate
  clip_mem_bdd a x := S.comparison_mem_double_radius a x.1 x.2
  distance_nonincreasing := S.distance_nonincreasing
  weight_transform_le := S.weight_transform_le
  tendsto_approx_self := S.tendsto_approx_self
  bdd_smul _ t _ h := DifferentialComparisonFamily.smul h t
  κ := S.κ
  quadratic_bound := S.quadratic_bound
  K := S.K
  exists_comb_eq := S.exists_comb_eq
  restrict_weights_to_embedding := S.restrict_weights_to_embedding
  smul_kernel_eq := S.smul_kernel_eq
  kernel_eq_of_local_equiv := S.kernel_eq_of_local_equiv
  distinct_residue_family_estimate := S.distinct_residue_family_estimate
  functional_single_family_le := S.functional_single_family_le
  B 𝔭 := (S.exists_alg_closed_valuation_extension 𝔭).B
  ν 𝔭 := (S.exists_alg_closed_valuation_extension 𝔭).ν
  modular_matrix_entry 𝔭 := (S.exists_alg_closed_valuation_extension 𝔭).modular_matrix_entry
  map_smul_1 _ g x h := (S.exists_bihomogeneous_coordinates h).map_smul_1 g x
  dist_map_le_1 _ x y h := (S.exists_bihomogeneous_coordinates h).dist_map_le_1 x y
  dist_origin _ x h := (S.exists_bihomogeneous_coordinates h).dist_origin x
  busemann_function_condition _ x h := (S.exists_bihomogeneous_coordinates h).busemann_function_condition x
  busemann_basepoint_eq_zero _ x h := (S.exists_bihomogeneous_coordinates h).busemann_basepoint_eq_zero x
  bound_smul _ t x p h := (S.exists_bihomogeneous_coordinates h).bound_smul t x p
  pairing_smul_invariant _ g x p h := (S.exists_bihomogeneous_coordinates h).pairing_smul_invariant g x p
  abs_sub_le_mul_dist _ x y p q h := (S.exists_bihomogeneous_coordinates h).abs_sub_le_mul_dist x y p q
  pairing_le_busemann _ x z h := (S.exists_bihomogeneous_coordinates h).pairing_le_busemann x z
  dist_sq_le _ x p h := (S.exists_bihomogeneous_coordinates h).dist_sq_le x p
  col := S.weighted_depth_sum_formula
  valuation_dist_of_prime_selection := S.valuation_dist_of_prime_selection
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
