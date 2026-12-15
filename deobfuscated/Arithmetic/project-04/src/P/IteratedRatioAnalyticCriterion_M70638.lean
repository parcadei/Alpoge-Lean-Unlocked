import P.IterateGrowthBounds_M33989
import P.AlgebraicRelationOfCofiniteSpecializat_M50877
set_option autoImplicit false

namespace UniformPoints_1.ValuationTheory.W

theorem iterated_ratio_analytic_criterion (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (aev_100 : UniformBounds_1.coordinate_ratio_analyticity_and_matrix_ode) : UniformPoints_1.W.stabilizer_index_and_conjugate_bounds := fun _ _ _ _ _ _ fg _ _ _ _ _ δ ⟨_, _, _, d, m⟩ =>
  ⟨fun R a t h x _ => (differential_bound_of_height_bound exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd aev_100 fg d δ fun j n => (h _ (h _ (a _ (m j n))).2).1).1 R t h x,
    fun β exi_122 evr_100 a => (differential_bound_of_height_bound exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd aev_100 fg d δ fun j n => a _ (m j n)).2 β exi_122 evr_100⟩

end UniformPoints_1.ValuationTheory.W
