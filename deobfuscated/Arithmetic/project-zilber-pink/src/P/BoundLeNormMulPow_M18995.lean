module

public import P.CanonicalDeterminantEquations_M61107
public import P.ProjectiveImageCriterion_M17294
import P.FieldRangeLeOfRatiosGenerate_M07370
import P.ResidueDerivationIndependentSum_M37072

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.Pri_101
open number_field_zeta_condition

private theorem nonempty_eventual_residue_model (h : exponent_growth_condition) (R : UltrafilterScale) : Nonempty (EventualResidueModel canonical_determinant_equations R) := by
  obtain ⟨A⟩ := nonempty_dense_rational_places h.some
  obtain ⟨C, hC⟩ := (nonempty_subspace_degree A).some.exists_uniform_box_bounds_1
  obtain ⟨S, -, -, hS⟩ := exists_residue_data_block_normal _ hC (θ := 1 / 2) le_rfl (by norm_num) R
  exact ⟨{ S with exact := hS, normal := hS.mono fun _ h _ _ _ E a hE => h.normal E a hE }⟩

theorem bound_le_norm_mul_pow (h : exponent_growth_condition) : determinant_product_condition_2 canonical_determinant_equations :=
  finite_condition_of_residue_models fun R _ => nonempty_eventual_residue_model h R

end Ari_102.Pri_101
