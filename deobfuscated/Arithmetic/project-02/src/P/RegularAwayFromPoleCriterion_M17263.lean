import P.ModelLiftingPrinciples_M74058
import P.ExistsCommonNumberField_M01291

namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor
open PolynomialLinearAlgebra_1 Module valuation_operator_compatibility.LocalGermData

theorem regular_away_from_pole_criterion : number_field_absolute_value_bound :=
  have pull := DifferentialExactness.projective_matrix_criterion Genus_1.OppositeUnipotentFactorization.eli_100
  model_lifting_principles_1.absolute_value_compatibility_4 DifferentialExactness.marked_subalgebra_family_of_reduction
    (model_lifting_principles_1.absolute_value_condition_49 pull DifferentialExactness.local_absolute_value_bound_holds_1 model_lifting_principles_1.field_condition_13 model_lifting_principles_1.clear)
    (model_lifting_principles_1.archimedean_bound_11 pull DifferentialExactness.laurent_series_evaluation_holds DifferentialExactness.laurent_series_parameter_eq DifferentialExactness.matrix_valuation_estimate model_lifting_principles_1.clear)

theorem field_bound_of_valuation_chain (hG : witt_homogeneous_certificate.ValuationChainHypotheses) (hE : number_field_absolute_value_condition_16) : laurent_subalgebra_height_growth := by
  intro g n d ε B hg h F E _ _ _ _ _ P σ S hd hgen hS m hm
  obtain ⟨j, hj⟩ := (hG.valuation_field_data F P.C).1 P.x
  obtain ⟨hA, I, hI, h0, -, -⟩ := hG.field_property F P j hj
  have := valuation_operator_compatibility.CartierDivisor.integer_integrality_property hG.cells F _ _ I hA h0
  obtain ⟨i, j', L, χ, -, wed_100, hk⟩ := exists_injective_series_parameters hG hE σ hj hI
  have weight_difference_bound : DifferentialExactness.laurent_subalgebra_condition g (regular_away_from_pole_algebra j') := by
    rw [L.ring, ← hgen]
    exact (model_lifting_principles_1.absolute_value_compatibility_3 hG.cells DifferentialExactness.marked_subalgebra_family_of_reduction F E _ 0 _ Fin.elim0 hA.2).1
  have key := regular_away_from_pole_criterion E g n m _ χ _ hg hm weight_difference_bound (marked_subalgebra_extension_bound DifferentialExactness.marked_subalgebra_family_of_reduction L.ring hA.2.1 hk
    (h F P j I S hd hgen ((field_condition_of_valuation_chain hG hE F P E).1 n σ).symm hj hI hS))
  rw [σ.divisor, hG.sharp_mordell_conjecture_holds E σ.C σ.x j' n m σ.y χ _ L.above hm wed_100]
  refine fun η θ hη hθ hfin => (key η θ hη hθ hfin).trans ?_
  have hr : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have h_loc_3154 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h1 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [h_loc_3154, bound, bound]
  nlinarith [mul_le_mul_of_nonneg_left hr h1]

theorem number_field_condition_of_model_lifting : ModularIndependenceHypotheses → witt_homogeneous_certificate.ValuationChainHypotheses → witt_homogeneous_certificate.ModelLiftingPrinciples → laurent_subalgebra_height_growth := fun s hG _ =>
  field_bound_of_valuation_chain hG (s.core_condition_21 hG.toValuationGrowthHypotheses (s.structural_bound hG.toValuationGrowthHypotheses))

end w_arith.SmoothCurve_1.CyclicInvariantDivisor
