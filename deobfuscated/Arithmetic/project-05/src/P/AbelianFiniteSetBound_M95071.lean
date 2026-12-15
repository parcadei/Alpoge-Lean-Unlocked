import P.ExistsEdgeRepresentatives_M67939
import P.NumberFieldCompatibility_M25140
import P.EffectiveFormBoundMono_M78026
import P.ExistsCountableCompatibleExtension_M38419
import P.DerivationsAgreeOnBasis_M35973
import P.HomogeneousAdditionBaseChange_M40829
import P.LinearSubstitutionEval_M22872
import P.NumberFieldPolynomialValuation_M38301
import P.ExistsSmallSeparatingSet_M25617
import P.ExistsFiniteExtensionContainingCoordin_M19263
import P.BaseBoundPrimePowerWindow_M10401
import P.Frames_M61224
import P.AevalSmulOfIsHomogeneous_M09742
import P.ExistsLinearEquationsForSpan_M24892
import P.PlaneCurveAtInfinity_M21385

namespace w_arith.NatBounds.LogCotangent_1

open w_arith w_arith.V w_arith.V.EffectiveForm_1 w_arith.VojtaEffective_1 Corollaries_1.LogCotangent_1

def iterated_jump_genus_bound (g : ℕ) : ℕ := 3 * w_arith.V.EffectiveForm_1.jump_1^[4] vojtaConst_1 (dimension_degree_bound g)

def support_size_bound (g d : ℕ) : ℕ :=
  faltings_coset_bound (w_arith.V.EffectiveForm_1.jump_1^[4] vojtaConst_1) (dimension_degree_bound g) d +
    w_arith.V.EffectiveForm_1.jump_1^[4] vojtaConst_1 (dimension_degree_bound g) * dimension_degree_bound g * d

theorem polynomial_bound_specialization : polynomial_growth_bounds_1 iterated_jump_genus_bound support_size_bound :=
  number_field_compatibility intermediate_field_condition_holds_7 _ _ effective_faltings_coset_bound_four_jumps

theorem polynomial_bounds_of_dimension_degree : polynomial_height_growth (fun g => iterated_jump_genus_bound (dimension_degree_bound g) * dimension_degree_bound g ^ 4)
    fun g d => support_size_bound (dimension_degree_bound g) d + iterated_jump_genus_bound (dimension_degree_bound g) * dimension_degree_bound g ^ 5 * d :=
  base_condition_of_degree_bounds _ _ polynomial_bound_specialization

theorem intermediate_field_polynomial_bound_19 : valuation_comparison_condition_1 :=
  number_field_polynomial_valuation galois_product_coefficient valuation_subgroup_exists (finite_place_comparison_1 variety_base_change_add_hom) local_valuation_condition_holds

theorem number_field_polynomial_bound_59 : valuation_approximation_condition_1 := valuation_approximation_1 (place_normalization_condition_3 number_field_polynomial_theorem_1)

theorem abelian_finite_set_bound : subgroup_locus_finite_coset_cover :=
  finite_index_polynomial_reduction_holds _ (nonarchimedean_condition_of_polynomials (intermediate_number_field_condition_holds_2 derivation_vanishes_holds) intermediate_field_polynomial_bound_19 local_degree_bound_2 valuation_subgroup_exists
    exists_finite_extension_containing_coordinates number_field_polynomial_bound_59) intermediate_field_condition_holds_7

end w_arith.NatBounds.LogCotangent_1
