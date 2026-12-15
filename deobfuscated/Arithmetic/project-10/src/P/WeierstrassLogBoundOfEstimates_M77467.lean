module
public import P.FinitePrimeConditionOfWeierstrass_M83014

@[expose] public section

namespace Corollaries_1

open Filter Topology

noncomputable def affine_point_height {W : WeierstrassCurve ℚ} (P : W.toAffine.Point) : ℝ :=
  limUnder atTop fun m : ℕ ↦ ((2 ^ m) • P).naiveHeight / 4 ^ m

def weierstrass_log_bound_2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    ∀ P : (W.baseChange ℚ).toAffine.Point, ¬ IsOfFinAddOrder P →
      c * Real.log |(W.Δ : ℝ)| ≤ affine_point_height P

def weierstrass_log_condition_3 : Prop := szpiro_conjecture_1 → weierstrass_log_bound_2

def weierstrass_variable_change_affine_x : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ),
    ∃ e : W.toAffine.Point ≃+ (C • W).toAffine.Point, ∃ a b : ℚ, a ≠ 0 ∧
      ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
        (h' : (C • W).toAffine.Nonsingular (a * x + b) y'),
        e (.some x y h) = .some (a * x + b) y' h'

def weierstrass_log_condition_1 : Prop :=
  ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    ∃ A B : ℤ, weierstrass_invariant A B ≠ 0 ∧ szpiro_pair_condition A B ∧
      Real.log |(W.Δ : ℝ)| ≤ Real.log |(weierstrass_invariant A B : ℝ)| + C ∧
      ∃ e : (W.baseChange ℚ).toAffine.Point ≃+ weierstrass_model A B, ∃ a b : ℚ, a ≠ 0 ∧
        ∀ (x y : ℚ) (h : (W.baseChange ℚ).toAffine.Nonsingular x y), ∃ (y' : ℚ)
          (h' : (curve_of_invariants A B).toAffine.Nonsingular (a * x + b) y'),
          e (.some x y h) = .some (a * x + b) y' h'

def weierstrass_log_condition : Prop := finite_place_order_hypothesis → weierstrass_variable_change_affine_x → weierstrass_log_condition_1

def rat_affine_log_height_difference_bound : Prop :=
  ∀ a b : ℚ, a ≠ 0 → ∃ C : ℝ, ∀ x : ℚ, |Height.logHeight₁ (a * x + b) - Height.logHeight₁ x| ≤ C

def weierstrass_log_bound_condition : Prop :=
  uniform_nontorsion_height_lower_bound → weierstrass_log_condition_1 → weierstrass_polynomial_condition_12 → rat_affine_log_height_difference_bound → weierstrass_log_bound_2

theorem weierstrass_log_bound_of_estimates (hL : weierstrass_polynomial_of_szpiro) (hS : weierstrass_log_condition)
    (hM : finite_place_order_hypothesis) (hV : weierstrass_variable_change_affine_x) (hH : weierstrass_polynomial_condition_12)
    (hA : rat_affine_log_height_difference_bound) (hC : weierstrass_log_bound_condition) : weierstrass_log_condition_3 :=
  fun h_loc_3168 ↦ hC (hL h_loc_3168) (hS hM hV) hH hA

end Corollaries_1
