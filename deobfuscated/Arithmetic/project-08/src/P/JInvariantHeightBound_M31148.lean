import P.SharpSzpiro_M41573
import P.ExistsAuxiliaryPolynomialBounds_M10528
import P.UniformCardinalityBoundForPrimeResidue_M51623

namespace w_arith.siegel_family_valued_extension_condition.dimension_one_bound

open AbcStatement_1 Corollaries_1 Corollaries_1.WeierstrassArithmetic_3 Corollaries_1.zilber_pink_conjecture_1

theorem serre_uniformity_question_of_auxiliary_result : serre_uniformity_question_1 := weierstrass_condition_holds_1 sharp_szpiro_conjecture_holds_1

theorem serre_uniformity_question_holds_1 : torsion_basis_product_formula :=
  have hn := serre_uniformity_bound_holds sharp_szpiro_conjecture_holds_1
  weierstrass_prime_lattice_property weierstrass_reduction_condition_holds_5
    (weierstrass_integrality_property is_algebraic_of_finite_stable_set) prime_residue_arithmetic
    (weierstrass_prime_meromorphic_property
      (period_uniformization_of_szpiro_and_auxiliaries weierstrass_condition_of_lseries
        (meromorphic_uniformization_condition_holds serre_uniformity_question_of_auxiliary_result hn weierstrass_meromorphic_condition_holds_1)
        complex_period_estimate sharp_szpiro_1)
      (weierstrass_meromorphic_independence weierstrass_condition_of_lseries serre_uniformity_question_of_auxiliary_result hn meromorphic_linear_independence))

theorem j_invariant_height_bound (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0)
    (hp : p.Prime) (h3 : 3 ≤ p) (h : ¬ mod_prime_surjectivity W p) :
    arithmetic_height (jInv_1 W) ≤ 2 / (p + 1) * ht (jInv_1 W) + 80 := by
  simpa [combined_arithmetic_bound] using weierstrass_reduction_theorem F W p hΔ hp h3 h

def weierstrass_degree_estimate (d n : ℕ) : ℕ := 2 ^ 2 ^ (2500 * 2 ^ d * (n + 2))

theorem explicit_etale_solution (d n : ℕ) : EtaleSolution d (1 / (n + 1)) (weierstrass_degree_estimate d n) := w_arith.rational_abc_bound_holds d n

theorem etale_solution_one_hundredth (d : ℕ) : EtaleSolution d (1 / 100) (weierstrass_degree_estimate d 99) := by
  have h := explicit_etale_solution d 99
  norm_num at h ⊢
  exact h

def bound (d D : ℕ) : ℕ := weierstrass_degree_bound (10 ^ 700) 120 d (weierstrass_degree_estimate d 99) D

theorem exists_uniform_weierstrass_bound (hS : elliptic_number_field_condition) (hI : large_prime_weierstrass_exclusion) (hF : torsion_condition_of_mod_prime_surjectivity)
    (hE : explicit_weierstrass_prime_bounds) : curve_bound_condition bound ∧ uniform_level_bound_2 (bound 1 1) :=
  exists_auxiliary_polynomial_bounds hS hI hF hE _ etale_solution_one_hundredth

end w_arith.siegel_family_valued_extension_condition.dimension_one_bound
