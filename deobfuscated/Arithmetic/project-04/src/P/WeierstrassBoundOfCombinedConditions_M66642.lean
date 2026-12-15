import Mathlib
import P.WittCoordinateLift_M28223

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6

noncomputable section

def approximation_constant : ℝ := 10 ^ 1800

def curve_height_constant : ℝ := 180

def real_scale_for_approximation_and_curve_height : Prop := real_scale_condition approximation_constant curve_height_constant

def curve_level_bound_of_weierstrass_height_1 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → witt_lift_weierstrass_height_condition A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      ¬ weierstrass_curve_condition_2 W → curve_level_condition W N →
        (N : ℝ) ≤ 6 * approximation_constant ^ 2 * (2 * curve_height_constant * (is_admissible_complex_vector A B (Module.finrank ℚ K) : ℝ) ^ (shifted_commutator_sandwich_eq_zero + 2)) ^ (2 * curve_height_constant)

theorem weierstrass_bound_of_combined_conditions (hA : weierstrass_parameter_bound_of_scale) (hIE : real_scale_for_approximation_and_curve_height) : curve_level_bound_of_weierstrass_height_1 := by
  intro A B hA1 hU K _ _ W _ N commute_adjoin_of_commute_pow hs
  exact hA A B approximation_constant curve_height_constant hA1 hU (by unfold approximation_constant; exact one_le_pow₀ (by norm_num)) (by unfold curve_height_constant; norm_num) hIE K W N commute_adjoin_of_commute_pow hs

end

end residue_matrix_condition_6
