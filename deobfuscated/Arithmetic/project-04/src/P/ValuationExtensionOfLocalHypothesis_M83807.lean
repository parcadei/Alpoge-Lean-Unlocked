import P.DifferentiablePointGermSlice_M92350

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

open ContinuousAnalysis in
theorem valuation_extension_of_local_hypothesis : differentiability_transfer_condition := fun bounded_complexity_polynomial_locus sh _ _ _ _ hU =>
  ⟨slice_discriminant_ae_ne_zero bounded_complexity_polynomial_locus hU, fun _ ha => ⟨radial_contraction_slice sh hU ha, slice_rank_invariant sh hU ha, fun _ => differentiable_point_germ_slice sh hU ha,
    fun _ => differentiable_function_slice sh hU ha, fun _ => separated_basis_slice sh hU ha, le_slice_density, slice_density_le⟩⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
