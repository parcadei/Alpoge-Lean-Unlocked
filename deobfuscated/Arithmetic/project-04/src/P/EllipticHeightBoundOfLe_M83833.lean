import P.WeierstrassBoundSpecOfEllipticBound_M08271
import P.DoubleExponentialAbsorption_M20755
import P.LevelLeLogBoundPow_M27780

namespace w_arith.siegel_family_valued_extension_condition.matrix_subgroup_condition

open Corollaries_1 Corollaries_1.SubspaceDegree w_arith.siegel_family_valued_extension_condition.analytic_function_measure_condition Module

theorem elliptic_height_bound_of_le {D D' : ℕ} (h : D ≤ D') : residue_matrix_condition_6.elliptic_height_bound_condition D (rational_height_bound_2 D') 1 :=
  fun _ _ _ hF t h0 h1 => affine_height_le_rational_height_bound_mul (hF.trans h) t h0 h1

theorem one_le_rational_height_bound (D : ℕ) : (1 : ℝ) ≤ rational_height_bound_2 D :=
  Nat.one_le_cast.2 (one_le_two.trans (two_le_rational_height_bound D))

theorem elliptic_bound_condition_modular_degree_bound : elliptic_bound_condition modular_degree_bound :=
  admissible_vector_of_uniform_bound fun _ _ _ _ _ _ _ hm h_loc_15807 hN =>
    level_le_admissible_vector_bound (one_le_rational_height_bound _) (elliptic_height_bound_of_le (Nat.mul_le_mul_left 6 hm)) h_loc_15807 hN

theorem modular_level_le_degree_bound (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (N : ℕ) (h_loc_15807 : ¬ residue_matrix_condition_6.weierstrass_curve_condition_2 W) (hN : residue_matrix_condition_6.curve_level_condition W N) : N ≤ modular_degree_bound (finrank ℚ K) := by
  have h1 : (N : ℝ) ≤ 6 * (10 ^ 1800) ^ 2 * (2 * 180 * (residue_matrix_condition_6.is_admissible_complex_vector (rational_height_bound_2 (6 * finrank ℚ K)) 1
      (finrank ℚ K) : ℝ) ^ (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2)) ^ (2 * 180 : ℝ) :=
    residue_matrix_condition_6.SemilinearNormComparison.modular_matrix_weierstrass_condition _ 1 (one_le_rational_height_bound _) K (elliptic_height_bound_of_le le_rfl) W N h_loc_15807 hN
  rw [show (2 * 180 : ℝ) = (360 : ℕ) by norm_num, Real.rpow_natCast] at h1
  refine le_trans ?_ (explicit_estimate_le_modular_degree_bound le_rfl)
  generalize residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2 = k at h1 ⊢
  exact_mod_cast h1

end w_arith.siegel_family_valued_extension_condition.matrix_subgroup_condition

theorem StrongUniformity_1 : StrongUniformity_2 :=
  w_arith.siegel_family_valued_extension_condition.matrix_subgroup_condition.strong_uniformity_of_degree_bound
    (w_arith.siegel_family_valued_extension_condition.matrix_subgroup_condition.weierstrass_bound_spec_of_elliptic_bound _ w_arith.siegel_family_valued_extension_condition.matrix_subgroup_condition.elliptic_bound_condition_modular_degree_bound)
