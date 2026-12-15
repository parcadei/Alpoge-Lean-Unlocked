import P.AbsoluteValueCondition_M11845
import P.VandermondeNormBound_M13580
import P.ModelLiftingPrinciples_M22828
import P.ModelLiftingPrinciples_M09580
import P.GenusValuationIntegrality_M03415
import P.NumberFieldPairing_M56403
import P.ModelLiftingPrinciples_M74058
import P.ValuationApproximationOfDedekind_M03589
import P.ValuationGrowthOfAuxiliaryBounds_M16748

namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1

def sharp_mordell_conjecture_8 : Prop := ∀ s : ℕ,
  (∀ n ≤ s, sharp_mordell_rank_bound n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5))) ∧ ∀ g, 0 < g →
    (g ≤ s → mordell_bound g s (1 / (s + 1)) (ack 19 (s + 5)) ∧
      uniform_bound_with_two_nat_three_real_params g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)) ∧ ∀ n, g + n ≤ s →
    uniform_height_estimate g n s (1 / (s + 1)) (ack 19 (s + 5)) ∧ uniform_error_estimate g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

def canonical_ackermann_bounds : Prop := ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  sharp_mordell_bound_with_three_real_params g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

def divisor_ackermann_bounds : Prop := ∀ s n : ℕ,
  (2 ≤ n → n ≤ s → sharp_mordell_degree_bound 0 n s (1 / (s + 1)) (ack 16 (s + 5) + 4 * s)) ∧
    ∀ g, 0 < g → g + n ≤ s → sharp_mordell_degree_bound g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

theorem sharp_mordell_of_pairing (line : denominator_number_field_valuation_condition) (point : Genus_1.sharp_mordell_bound_with_ack) (pair : sharp_mordell_condition_1) :
    sharp_mordell_conjecture_8 := fun s =>
  ⟨fun n le => polynomial_bound_of_log_bound independence_bounds_of_model_lifting_jump weighted_level_hypotheses DenseRationalPlaceSystem.absolute_value_condition_6 (by positivity) (line s n le).2.1,
    fun g pos => ⟨fun le => ⟨field_bound_of_finset_bound independence_bounds_of_model_lifting_jump weighted_level_hypotheses pos (point s g pos le),
        height_one_bound_of_finset_bound independence_bounds_of_model_lifting_jump weighted_level_hypotheses pos ((is_local_equation_pair.finite_bound_iff_shifted _ _ _ _).1
          (DifferentialExactness.model_lifting_principles_1.top Genus_1.OppositeUnipotentFactorization.eli_100 g s _ _ pos (point s g pos le)))⟩,
      fun n le => ⟨field_bound_of_ideal_bound_1 independence_bounds_of_model_lifting_jump weighted_level_hypotheses pos (pair s g n pos le).2,
        field_family_bound_of_finset_bound independence_bounds_of_model_lifting_jump weighted_level_hypotheses pos (valuation_operator_compatibility.LocalGermData.polynomial_and_valuation_bounds.1 g n s _ _ pos (pair s g n pos le).1)⟩⟩⟩

theorem height_ackermann_bounds_iff_sharp_mordell : sharp_mordell_conjecture_8 := sharp_mordell_of_pairing PolynomialLinearAlgebra_1.vandermonde_norm_bound genus_valuation_integrality number_field_pairing

theorem canonical_ackermann_bounds_iff : canonical_ackermann_bounds := fun s g n pos le =>
  ((number_field_extension_hypotheses_holds.absolute_value_condition_95 _ _ _ 0 _).2 n).2 (((height_ackermann_bounds_iff_sharp_mordell s).2 g pos).2 n le).2

theorem divisor_ackermann_bounds_iff : divisor_ackermann_bounds := fun s n =>
  ⟨fun two le => (sharp_mordell_bounds_of_rank_bounds n two).1 s _ _ ((height_ackermann_bounds_iff_sharp_mordell s).1 n le),
    fun g pos le => absolute_value_comparison_of_valuation_growth g n s _ _ pos (((height_ackermann_bounds_iff_sharp_mordell s).2 g pos).2 n le).1⟩

end w_arith.SmoothCurve_1
