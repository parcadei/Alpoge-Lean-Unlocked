import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6

open NumberField IsDedekindDomain Height Polynomial WeierstrassCurve.Affine

noncomputable section

abbrev affineHeight_1 {F : Type*} [Field F] [CharZero F] (t : F) : ℝ := absLogHeight₁ t

def weierstrass_height (F : Type*) [Field F] [NumberField F] (x : F) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 F),
    if v.valuation F x ≠ 1 ∨ v.valuation F (1 - x) ≠ 1 then (Ideal.absNorm v.asIdeal : ℝ) else 1

def number_field_height_1 (F : Type*) [Field F] [NumberField F] (t : F) : ℝ :=
  Real.log (weierstrass_height F t) / (Module.finrank ℚ F : ℝ)

def weierstrass_field_constant (F : Type*) [Field F] [NumberField F] : ℝ :=
  Real.log |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ)

def witt_lift_weierstrass_height_condition (A : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : F), t ≠ 0 → t ≠ 1 →
    affineHeight_1 t ≤ A * (Module.finrank ℚ F : ℝ) ^ B * (1 + number_field_height_1 F t + weierstrass_field_constant F)

noncomputable instance decidable_eq_algebraic_closure (K : Type) [Field K] : DecidableEq (AlgebraicClosure K) :=
  Classical.decEq _

abbrev WittCoordinateLift {K : Type} [Field K] (W : WeierstrassCurve K) : Type :=
  (W.toAffine⁄(AlgebraicClosure K)).Point

abbrev exists_independent_descent {K : Type} [Field K] (W : WeierstrassCurve K)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : WittCoordinateLift W →+ WittCoordinateLift W :=
  Point.map (W' := W.toAffine) (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K)

def curve_level_condition {K : Type} [Field K] (W : WeierstrassCurve K) (N : ℕ) : Prop :=
  ∃ T : WittCoordinateLift W, addOrderOf T = N ∧
    ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, exists_independent_descent W σ T ∈ AddSubgroup.zmultiples T

def weierstrass_curve_condition_2 {K : Type} [Field K] (W : WeierstrassCurve K) : Prop :=
  ∃ φ : WittCoordinateLift W →+ WittCoordinateLift W, (∀ n : ℤ, ∃ P : WittCoordinateLift W, φ P ≠ n • P) ∧
    ∃ a b : (AlgebraicClosure K)[X], b ≠ 0 ∧
      ∀ (x y : AlgebraicClosure K) (h : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y),
        b.eval x ≠ 0 → ∃ (y' : AlgebraicClosure K)
          (h' : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular (a.eval x / b.eval x) y'),
          φ (Point.some x y h) = Point.some (a.eval x / b.eval x) y' h'

def real_scale_condition (c κ : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
    ¬ weierstrass_curve_condition_2 W → curve_level_condition W N →
      (N : ℝ) ≤ c * ((Module.finrank ℚ K : ℝ) * (1 + affineHeight_1 W.j)) ^ κ

def is_admissible_complex_vector (A : ℝ) (B : ℕ) (d : ℕ) : ℕ := ⌈1024 * A * (6 * (d : ℝ)) ^ (B + 4)⌉₊

def shifted_commutator_sandwich_eq_zero : ℕ := 10 ^ 53

def curve_level_bound_of_weierstrass_height : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → witt_lift_weierstrass_height_condition A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      curve_level_condition W N →
        N ≤ is_admissible_complex_vector A B (Module.finrank ℚ K) ^ shifted_commutator_sandwich_eq_zero ∨
          affineHeight_1 W.j ≤ (is_admissible_complex_vector A B (Module.finrank ℚ K) : ℝ) ^ shifted_commutator_sandwich_eq_zero * Real.log (6 * N)

def weierstrass_parameter_bound_of_scale : Prop :=
  ∀ (A : ℝ) (B : ℕ) (c κ : ℝ), 1 ≤ A → witt_lift_weierstrass_height_condition A B → 1 ≤ c → 1 ≤ κ → real_scale_condition c κ →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      ¬ weierstrass_curve_condition_2 W → curve_level_condition W N →
        (N : ℝ) ≤ 6 * c ^ 2 * (2 * κ * (is_admissible_complex_vector A B (Module.finrank ℚ K) : ℝ) ^ (shifted_commutator_sandwich_eq_zero + 2)) ^ (2 * κ)

theorem weierstrass_condition_one {K : Type} [Field K] (W : WeierstrassCurve K) : curve_level_condition W 1 :=
  ⟨0, addOrderOf_zero, fun σ => by simp⟩

theorem admissible_bound_ge_thousand_twenty_four {A : ℝ} (hA : 1 ≤ A) (B : ℕ) {d : ℕ} (hd : 1 ≤ d) : 1024 ≤ is_admissible_complex_vector A B d := by
  unfold is_admissible_complex_vector
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have abv_100 : (1 : ℝ) ≤ 6 * (d : ℝ) := by linarith
  have h1 : (1 : ℝ) ≤ (6 * (d : ℝ)) ^ (B + 4) := one_le_pow₀ abv_100
  have h2 : (1024 : ℝ) ≤ 1024 * A * (6 * (d : ℝ)) ^ (B + 4) := by nlinarith
  have h3 : ((1024 : ℕ) : ℝ) ≤ (⌈1024 * A * (6 * (d : ℝ)) ^ (B + 4)⌉₊ : ℝ) :=
    le_trans (by norm_num) (le_trans h2 (Nat.le_ceil _))
  exact_mod_cast h3

end

end residue_matrix_condition_6
