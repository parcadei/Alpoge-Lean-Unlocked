import P.WeierstrassReductionConditionHolds_M24807
import P.ArithmeticWeierstrassCondition_M46476

namespace w_arith.siegel_family_valued_extension_condition.dimension_one_bound

open Corollaries_1 w_arith.Variants_1.is_surjective_mod_prime

theorem integral_curve_property_1 : weierstrass_height_condition_10 := arithmetic_weierstrass_condition

theorem prime_condition_holds_3 : elliptic_prime_condition_3 := prime_property_of_serre_uniformity serre_uniformity_question_holds_1

theorem modular_condition_of_nonintegral_j (W : WeierstrassCurve ℚ) (p : ℕ) (hΔ : W.Δ ≠ 0)
    (hj : ¬ IsIntegral ℤ (jInv_1 W)) (hp : p.Prime) (hB : bound 1 1 < p) : weierstrass_torsion_condition_1 W p :=
  prime_curve_property_of_unit_bound W p hΔ (integral_curve_property_1.1 ℚ W hΔ hj) hp hB

end w_arith.siegel_family_valued_extension_condition.dimension_one_bound
