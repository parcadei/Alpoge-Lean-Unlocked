import P.WeierstrassProperties_M04874
import P.NumberFieldSubfieldConditionOfResidue_M13694
import P.ProjectiveMatrixDescent_M85613
import P.ModPrimeGlSubgroupAlternatives_M02597

namespace w_arith.siegel_family_valued_extension_condition.dimension_one_bound

open AbcStatement_1 Corollaries_1 Corollaries_1.WeierstrassArithmetic_3 Corollaries_1.zilber_pink_conjecture_1 w_arith.Variants_1.is_surjective_mod_prime NumberField Module Real

theorem number_field_subfield_criterion_1 : explicit_weierstrass_prime_bounds :=
  number_field_subfield_condition_of_residue weierstrass_condition_of_lseries serre_uniformity_question_of_auxiliary_result serre_uniformity_question_holds_1 sharp_szpiro_1
    invariant_line_or_contains_sl_of_dvd_card mod_prime_gl_subgroup_alternatives

theorem weierstrass_arithmetic_condition_holds : torsion_condition_of_mod_prime_surjectivity :=
  weierstrass_number_field_condition_holds weierstrass_field_bound_1 exists_modular_weight_for_selected_indices exists_weil_representation_of_prime_ge_five weierstrass_reduction_hypothesis_holds_1

theorem etale_solution_one_fiftieth (d : ℕ) : EtaleSolution d (1 / 50) (weierstrass_degree_estimate d 49) := by
  have h := explicit_etale_solution d 49
  norm_num at h ⊢
  exact h

theorem weierstrass_estimate_of_reduction (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (hΔ : W.Δ ≠ 0) (h_loc_15807 : weierstrass_curve_condition_1 W) (hp : p.Prime) (hN : weierstrass_reduction_condition_at_nat W p) (c γ d : ℕ) (A : ℝ)
    (hγ : γ = 120) (hc : c = 10 ^ 700) (hd : finrank ℚ F = d)
    (hA : A = weierstrass_degree_estimate d 49) :
    (p : ℝ) ≤ weierstrass_degree_bound_1 + 2 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
      c * (2 * (d + 50 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ :=
  weierstrass_properties_1.2.2 c γ d A (hc ▸ hγ ▸ number_field_subfield_criterion_1.2) (hA ▸ etale_solution_one_fiftieth d) F hd W p hΔ h_loc_15807 hp hN

end w_arith.siegel_family_valued_extension_condition.dimension_one_bound
