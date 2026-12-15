import P.RationalMatrixBoundZeroOfPos_M38390
import P.TorsionCardLeDegreePow_M89992

namespace ProjectiveTorsion
theorem torsion_card_le_degree_pow : ProjectiveVarieties_1.Torsion_1 := ProjectiveVarieties_1.torsion_card_le_degree_pow
theorem projective_dedekind_condition : ProjectiveVarieties_1.shafarevich_finiteness_condition_1 := ProjectiveVarieties_1.projective_dedekind_condition
theorem projective_valuation_zero : ∀ a : ℕ, 0 < a → ProjectiveVarieties_1.valuation_growth_condition_1 a 0 := ProjectiveVarieties_1.valuation_polynomial_base_case
theorem valuation_growth_of_auxiliary_bounds : ∀ a b : ℕ, 0 < a → ProjectiveVarieties_1.rational_matrix_bound a b → (ProjectiveVarieties_1.shafarevich_finiteness_3 a b ∧ ProjectiveVarieties_1.Szpiro_1 a b) ∧ ProjectiveVarieties_1.valuation_growth_condition_1 a b := fun _ _ => ProjectiveVarieties_1.valuation_growth_of_auxiliary_bounds
end ProjectiveTorsion
