module

public import P.PadicComplexValuation_M36468
import P.ResidualIndependenceFactorization_M76314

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

theorem sum_good_multiplicities {𝓛 : FiniteAdditiveEncoding} {x : ℕ} (P : AdmissibleIndexSplitting 𝓛 x) (hψ : 𝓛.LaurentSeriesSpecialization) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (E : (𝓛.differential_family_bound → F) → DifferentialHeightData)
    (w : modular_matrix_space 𝓛.T × (𝓛.integer_index ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction) → BoundedLatticePairs (𝓛.l + 1)) :
    ∑ κ, algebraic_independent_of_adjoin_eq_top (P.good κ) * (P.exists_bounded_multiplicities κ).val E w =
      P.gram_form_eq_quadratic_of_sum (fun a => w (a.1, .inr a.2)) (fun _ z a b => 𝓛.one_le_valuation_of_integral_ratios (indexed_height_data E) z * algebraic_independent_of_adjoin_eq_top (a = b))
        (fun g p => w (g, .inl p.1) (Fin.cons 0 p.2)) fun g p => w (g, .inl p.1) (Fin.cons 1 p.2) := by
  rw [AdmissibleIndexSplitting.gram_form_eq_quadratic_of_sum, exists_branched_fibers_and_pullback, @sum_fun_sum_equiv Val.aeval_zero_of_universal_vanishing]
  refine sum_congr rfl fun κ _ => ?_
  by_cases h : P.good κ
  · rw [← SplitIndexSystem.split_index_orbit_sum (P.ok κ h) (SplitIndexSystem.finite_relation_data_of_height_bound (P.ok κ h) hψ hb) E κ, indicator_eq_one_of_true h, one_mul]
    simp only [Sum.elim_inl, indicator_eq_one_of_true h, one_mul]
  · simp only [Sum.elim_inl, indicator_eq_zero_of_not h, zero_mul, sum_const_zero]

end
end Ari_102.PolynomialEliminationData
