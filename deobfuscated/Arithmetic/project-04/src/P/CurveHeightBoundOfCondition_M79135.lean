import Mathlib
import P.WittCoordinateLift_M28223
import P.WeierstrassBoundOfCombinedConditions_M66642

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6

noncomputable section

def elliptic_height_bound_condition (D : ℕ) (A : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ D → ∀ (t : F), t ≠ 0 → t ≠ 1 →
    affineHeight_1 t ≤ A * (Module.finrank ℚ F : ℝ) ^ B * (1 + number_field_height_1 F t + weierstrass_field_constant F)

def elliptic_height_condition_3 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], elliptic_height_bound_condition (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), curve_level_condition W N →
        N ≤ is_admissible_complex_vector A B (Module.finrank ℚ K) ^ shifted_commutator_sandwich_eq_zero ∨
          affineHeight_1 W.j ≤ (is_admissible_complex_vector A B (Module.finrank ℚ K) : ℝ) ^ shifted_commutator_sandwich_eq_zero * Real.log (6 * N)

def elliptic_torsion_condition_1 : Prop :=
  ∀ (A : ℝ) (B : ℕ) (c κ : ℝ), 1 ≤ A → 1 ≤ c → 1 ≤ κ → real_scale_condition c κ →
    ∀ (K : Type) [Field K] [NumberField K], elliptic_height_bound_condition (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), ¬ weierstrass_curve_condition_2 W → curve_level_condition W N →
        (N : ℝ) ≤ 6 * c ^ 2 * (2 * κ * (is_admissible_complex_vector A B (Module.finrank ℚ K) : ℝ) ^ (shifted_commutator_sandwich_eq_zero + 2)) ^ (2 * κ)

def number_field_weierstrass_condition : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], elliptic_height_bound_condition (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), ¬ weierstrass_curve_condition_2 W → curve_level_condition W N →
        (N : ℝ) ≤ 6 * approximation_constant ^ 2 * (2 * curve_height_constant * (is_admissible_complex_vector A B (Module.finrank ℚ K) : ℝ) ^ (shifted_commutator_sandwich_eq_zero + 2)) ^ (2 * curve_height_constant)

theorem curve_height_bound_of_condition {A : ℝ} {B : ℕ} (h : witt_lift_weierstrass_height_condition A B) (D : ℕ) : elliptic_height_bound_condition D A B :=
  fun F _ _ _ t h0 h1 => h F t h0 h1

theorem weierstrass_estimate_reduction (h : elliptic_height_condition_3) : curve_level_bound_of_weierstrass_height := by
  intro A B hA hU K _ _ W _ N hs
  exact h A B hA K (curve_height_bound_of_condition hU _) W N hs

theorem weierstrass_bound_reduction (h : elliptic_torsion_condition_1) : weierstrass_parameter_bound_of_scale := by
  intro A B c κ hA hU hc hκ hIE K _ _ W _ N commute_adjoin_of_commute_pow hs
  exact h A B c κ hA hc hκ hIE K (curve_height_bound_of_condition hU _) W N commute_adjoin_of_commute_pow hs

theorem weierstrass_condition_reduction (h : number_field_weierstrass_condition) : curve_level_bound_of_weierstrass_height_1 := by
  intro A B hA hU K _ _ W _ N commute_adjoin_of_commute_pow hs
  exact h A B hA K (curve_height_bound_of_condition hU _) W N commute_adjoin_of_commute_pow hs

end

end residue_matrix_condition_6
