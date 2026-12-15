import P.ValuationGrowthOfAuxiliaryBounds_M81417
import P.RationalMatrixBoundZero_M80526

namespace ProjectiveVarieties_1

theorem torsion_card_le_degree_pow : Torsion_1 := fun a ha => (valuation_growth_of_auxiliary_bounds ha (rational_matrix_bound_zero a ha)).1

theorem projective_dedekind_condition : shafarevich_finiteness_condition_1 := torsion_card_le_degree_pow 1 one_pos

theorem valuation_polynomial_base_case (a : ℕ) (ha : 0 < a) : valuation_growth_condition_1 a 0 := (valuation_growth_of_auxiliary_bounds ha (rational_matrix_bound_zero a ha)).2

end ProjectiveVarieties_1
