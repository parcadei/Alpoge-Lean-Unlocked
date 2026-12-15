import P.ModelLiftingPrinciples_M77279
import P.UniformBoundOfGaloisMeasure_M93742
import P.HasTrdegOverRatOfNumberField_M98780
import P.BombieriLangConditionHolds_M31601
import P.DerivationVanishesOnBaseField_M11986

namespace w_arith.polynomial_submodule_integrality_condition
open AbcStatement_1 w_arith.V w_arith.V.SchemeSetting_1 w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1

theorem valuation_growth_of_auxiliary_bounds : ValuationGrowthHypotheses where
  is_algebraic_of_is_integral_adjoin := bombieri_lang_height_hypothesis.absolute_value_valuation_transfer bombieri_lang_height_hypothesis.valuation_polynomial_spec bombieri_lang_height_hypothesis.valued_field_criterion_3 bombieri_lang_height_hypothesis.invariant_complex_weight
  closure := bombieri_lang_height_hypothesis.exists_derivation_extension_to_algebraic_closure
  dual := FieldExtensionData.finite_type_field_condition
  monic := EffectiveForm_1.Field.archimedean_bound_holds
  count := AffineRatioCover.projective_height_formula_and_nonneg
  trdeg := has_trdeg_over_rat_of_number_field
  basis := bombieri_lang_condition_holds_1
  evaluation := bombieri_lang_conjecture_holds_2

theorem explicit_inequalities_and_arithmetic_geometry (p : ModelLiftingPrinciples) : ExplicitInequalities_1 :=
  explicit_inequalities_of_lifting MonotoneChainCompleteness.bound_index MinimalPolynomialBounds.bound_index log_derivative_unit_det_criterion.model_lifting_principles_1 MonotoneChainCompleteness.arithmetic_bounds_of_common_scale MonotoneChainCompleteness.ArithmeticValuations.valuation_base_change_laws valuation_growth_of_auxiliary_bounds p
    computable_field_condition_holds computability_principle_1

theorem field_computation_bound_le_iterate_ack (g : ℕ) : field_computation_bound_1 g ≤ ack 17 (g + 5) := MinimalPolynomialBounds.iterate_jump_le_ack_2 3 g

theorem height_pair_of_analytic_frame {P : Pair} {m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (h : NumberFieldProjectiveHeights.analytic_frame_condition P m k u f) (i : Fin N) : height_pair_condition P m k (f i) := fun O b hO hx =>
  have ⟨I, h₁, h₂, h₃⟩ := h O b (fun q => hO.1 q) hx
  ⟨u ∘ I, h₁, h₂ i, h₃⟩

theorem height_pair_of_regular {P : Pair} {m k : ℕ} {f : P.K} (h : P.is_regular_differential m k f) :
    height_pair_condition P m k f :=
  have ⟨_, _, _, _, _, _, _, hu⟩ := NumberFieldProjectiveHeights.exists_height_pair_and_matrix_convexity P m k 1 (fun _ => f) fun _ => h
  height_pair_of_analytic_frame hu 0

end w_arith.polynomial_submodule_integrality_condition
