module
public import P.PadicComplexValuation_M36468
public import P.ProjectiveGeneratorsTrdegBound_M88508
import P.PermutationTripleEncoding_M58545
import P.ExistsCommonCoordinateIndexing_M38536

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

theorem parameter_count_le [V : Val] {𝓛 : FiniteAdditiveEncoding} {x c s α : ℕ} (hψ : 𝓛.LaurentSeriesSpecialization) (hn : 𝓛.finite_family_bound_1 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
    (h5 : 10 ^ 8 ≤ 𝓛.T) (abv_100 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.has_scaled_derivative_denominators + 1) + (c + 1) * (card 𝓛.integer_index + 1)) * 𝓛.T ^ 5 ≤ x) (h_loc_9582 : x ≤ 2 ^ 𝓛.T)
    (PolarizedPeriodData : Fin (𝓛.H + 1) → (modular_matrix_space 𝓛.T → 𝓛.IterateGrowthBounds ⊕ Bool × 𝓛.AuxiliaryHypotheses → F) → DifferentialHeightData) (hB : ∀ c, differential_height_functional_condition s α (PolarizedPeriodData c)) :
    differential_height_family_condition (20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
             10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.integer_index + (𝓛.l + 2) * card 𝓛.finite_family_3))
      (3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * α) fun (P : AdmissibleIndexSplitting 𝓛 x) (y : modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) =>
      P.gram_form_eq_quadratic_of_sum (fun a => 𝓛.indexed_lattice_pair y (a.1, .inr a.2)) (fun c z a b => PolarizedPeriodData c (polynomial_matrix_induction_step z a b)) (𝓛.mat_110 0 y) (𝓛.mat_110 1 y) := by
  have hc : con_103.additive_encoding_relation 𝓛 x (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) :=
    differential_height_family_condition.mono (V := Val.aeval_zero_of_universal_vanishing) (derivative_index_count_bound hψ hn hb h5 abv_100 h7 h_loc_9582) le_rfl le_rfl fun _ _ => by
      simp only [con_103.exists_residual_coordinates]
  exact (con_103.index_cardinality_bound_1 hc hn hb hB).mono (con_103.auxiliary_index_card_le h5 abv_100 h7)
    (con_103.linear_add_quadratic_le (A := 𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.has_scaled_derivative_denominators + 1)) h5 h7) fun _ _ => rfl

end
end Ari_102.PolynomialEliminationData
