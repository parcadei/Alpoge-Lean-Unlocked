import P.WeierstrassArithmeticConditionHolds_M02287
import P.SharpSzpiro_M41573
import P.NumberFieldSubfieldConditionOfResidue_M13694
import P.ModPrimeGlSubgroupAlternatives_M02597
import P.ConstantCoeffOfValuationLtOne_M37663

namespace w_arith.siegel_family_valued_extension_condition.matrix_subgroup_condition

open AbcStatement_1 Corollaries_1 Corollaries_1.SubspaceDegree Corollaries_1.WeierstrassArithmetic_3 Corollaries_1.zilber_pink_conjecture_1 Module NumberField

theorem prime_residue_property_1 : exists_reduction_lift_with_matrix_kernel :=
  prime_residue_estimate_of_bounds witt_discriminant prime_residue_condition_holds_17 combined_arithmetic_conditions.1 combined_arithmetic_conditions.2.1 combined_arithmetic_conditions.2.2.2.2.2
    finite_differential_bound prime_matrix_identity real_logarithmic_bound hecke_group_bound
    combined_arithmetic_conditions.2.2.1

theorem explicit_weierstrass_bound : weierstrass_conductor_bound (10 ^ 700) 120 :=
  (number_field_subfield_condition_of_residue weierstrass_condition_of_lseries serre_uniformity_question_holds serre_uniformity
    WeierstrassArithmetic_3.sharp_szpiro_1 invariant_line_or_contains_sl_of_dvd_card mod_prime_gl_subgroup_alternatives).2

def iterated_exponential_degree_cutoff (d : ℕ) : ℕ := 2 ^ 2 ^ (17500 * 2 ^ d)

def degreeBound_1 (B : ℕ → ℕ) (d : ℕ) : ℕ := 1000 * B (60 * d ^ 2) + iterated_exponential_degree_cutoff d ^ 600

theorem number_field_bound_monotone : Monotone iterated_exponential_degree_cutoff := fun _ _ h =>
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos h)))

theorem degree_power_le_number_field_bound (d : ℕ) : 10 ^ 30 * d ^ 7 ≤ iterated_exponential_degree_cutoff d := by
  have hd : d < 2 ^ d := Nat.lt_two_pow_self
  calc 10 ^ 30 * d ^ 7 = 10 ^ 30 * d ^ 6 * d := by ring
    _ ≤ 10 ^ 54 * d ^ 6 * 2 ^ d := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) hd.le
    _ ≤ iterated_exponential_degree_cutoff d := four_dimensional_moment_bound (by omega)

theorem degree_bound_of_period_condition (h0 : dedekind_weierstrass_reduction) (h1 : weierstrass_invariant_condition) (h2 : weierstrass_dedekind_condition_6)
    (h3 : weierstrass_reduction_condition_8) (h4 : weierstrass_lattice_condition) (h5 : frame_nonempty_of_pos) (abv_100 : bounded_power_torsion_matrix_condition)
    (h7 : inertia_moves_embedding_of_dvd_discr) (h_loc_9582 : weierstrass_local_condition_13) (B : ℕ → ℕ) (hB : elliptic_bound_condition B) :
    weierstrass_bound_spec (degreeBound_1 B) :=
  h2 (h0 serre_uniformity serre_uniformity_statement_holds invariant_line_or_contains_sl_of_dvd_card mod_prime_gl_subgroup_alternatives)
    h1 (h_loc_9582 h5 h7 abv_100 h4 (h3 prime_residue_property_1)) weierstrass_height_estimate_1
    (prime_bound_of_field_condition_1 j_height_upper_bound) explicit_weierstrass_bound
    (fun F _ _ W p hΔ hp h5 hN =>
      have hs := zilber_pink_weierstrass_height_bound F W p hp h5 hN
      ⟨hs, by simpa [combined_arithmetic_bound] using weierstrass_reduction_theorem F W p hΔ hp (by omega) hs⟩)
    iterated_exponential_degree_cutoff B number_field_bound_monotone (fun d => ⟨degree_power_le_number_field_bound d, explicit_etale_solution d⟩) hB

theorem elliptic_bound_add_twenty {B : ℕ → ℕ} (h : weierstrass_bound_spec B) :
    curve_bound_condition fun d _ => B d + 20 := fun F _ _ W p hΔ h_loc_15807 hp hB hD =>
  weierstrass_arithmetic_condition_holds F W p hΔ hp (le_trans (Nat.le_add_left _ _) hB.le) hD
    (h F W p hΔ h_loc_15807 hp (lt_of_le_of_lt (Nat.le_add_right _ _) hB))

end w_arith.siegel_family_valued_extension_condition.matrix_subgroup_condition
