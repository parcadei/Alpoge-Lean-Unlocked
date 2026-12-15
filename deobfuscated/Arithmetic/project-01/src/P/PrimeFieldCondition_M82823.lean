import P.ExistsRingMapsWithNilpotentImages_M58304
import P.EventualLinearChangeHeightCriterion_M46262
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100 GeneratedFunctionAlgebra arithmetic_point_condition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def prime_field_condition_15 : Prop := ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 0 R₀ ∧
  ∀ Y ScaleDominates : ℕ, 2 ≤ Y → 0 < ScaleDominates → ScaleDominates ≤ 2 ^ Y → ∃ l : ℕ, l.Prime ∧ Y < l ∧ l ≤ Y ^ c ∧ ¬ l ∣ ScaleDominates
def prime_place_condition_8 : Prop := ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 0 R₀ ∧
  ∀ (k : Type) [Field k] [NumberField k], Real.log |(NumberField.discr k : ℝ)| ≤
  (Module.finrank ℚ k : ℝ) ^ c * ∑ p ∈ (NumberField.discr k).natAbs.primeFactors, Real.log p

end SiegelGeometry.weighted_degree_sequence_condition
