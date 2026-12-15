module
public import P.EllipticPrimeBoundOfNumberFieldEstimat_M18681

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 Corollaries_1 NumberField Real Module

theorem weierstrass_real_bound_2 : weierstrass_dedekind_condition_6 := by
  intro h_loc_3740 h_le_7493 h_arg_9639 h_loc_5159 h_le_7042 h_arg_10509 h_le_7064 A B h_mono_1 hA hB F _ _ W p hΔ h_loc_15807 hp hlt
  by_contra h_loc_15676
  have hlt' : 1000 * B (60 * finrank ℚ F ^ 2) + A (finrank ℚ F) ^ 600 < p := hlt
  have exists_normalized_moment_derivative : 1 ≤ finrank ℚ F := Module.finrank_pos
  have h_loc_15004 : finrank ℚ F ≤ finrank ℚ F ^ 7 := Nat.le_self_pow (by norm_num) _
  have valuation_test_element := (hA (finrank ℚ F)).1
  have h_le_1245 : 2 * finrank ℚ F < A (finrank ℚ F) := by
    have : 10 ^ 30 * finrank ℚ F ≤ 10 ^ 30 * finrank ℚ F ^ 7 := Nat.mul_le_mul_left _ h_loc_15004
    omega
  have h_loc_21255 : A (finrank ℚ F) ≤ A (finrank ℚ F) ^ 600 :=
    le_self_pow₀ (by omega) (by norm_num)
  have h5 : 5 ≤ p := by
    have : 10 ^ 30 * 1 ≤ 10 ^ 30 * finrank ℚ F ^ 7 :=
      Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ exists_normalized_moment_derivative)
    omega
  obtain ⟨K, _, _, V, hK, h_loc_10644⟩ :=
    h_loc_3740 B hB F W p hΔ h_loc_15807 hp h5 (by omega) (by omega) h_loc_15676
  exact elliptic_prime_bound_of_number_field_estimates h_arg_9639 h_le_7493 h_loc_5159 h_le_7042 h_arg_10509 h_le_7064 h_mono_1 hA hB V p (finrank ℚ F)
    h_loc_10644 hp hK hlt'

end Corollaries_1.SubspaceDegree
