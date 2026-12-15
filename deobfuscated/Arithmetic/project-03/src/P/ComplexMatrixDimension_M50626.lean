module
public import P.UniformCoordinateCondition_M46431
public import P.DegreeGrowthCondition_M60167
public import P.ContinuousPolynomialOfGenusBound_M46274
public import P.ExponentLeSumExponentOfInjective_M21468
public import P.SymplecticLevelCondition_M20477
public import P.MatrixGroupCondition_M75400
public import P.FiniteMatrixCondition_M62944
public import P.WeierstrassUniformizationPoint_M60445

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex RealPolynomialCoordinates

def complex_matrix_dimension (g : ℕ) : ℕ :=
  MatrixIndependence.unimodular_lift_bound_2 g (genus_real_bound g)

def complex_matrix_condition_6 : Prop :=
  ∀ g M : ℕ, complex_matrix_dimension g ≤ M → exists_nonzero_period_frame_value g (genus_real_bound g) M

def uniform_coordinate_condition_double_level : Prop :=
  ∀ g N : ℕ, 2 ≤ N → uniform_coordinate_condition_1 g N (2 * N)

def complex_matrix_hypothesis : Prop :=
  ∀ g : ℕ, coordinate_bound_condition g 12

def complex_matrix_bound : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, MatrixIndependence.unimodular_lift_bound_2 g c ≤ M →
    exists_nonzero_period_frame_value g c M

def complex_matrix_condition_2 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∀ M : ℕ, 0 < M → 2 * N ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      matrix_congruence_condition_2 (M * N) γ → ∃ ε : Der_100 g M → ℂ, (∀ c, ε c ≠ 0) ∧
        (∀ c c', chart_compatible M N c c' → ε c = ε c') ∧
        ∀ τ, Siegel_1 τ → ∃ s : ℂ, s ≠ 0 ∧ ∀ z c,
          the_102 M (siegel_action γ τ) ((period_matrix_action γ τ)⁻¹ᵀ *ᵥ z) c =
            s * Complex.exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
              (period_matrix_action γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * the_102 M τ z c

def double_level_coordinates_of_matrix_condition : Prop :=
  complex_matrix_condition_2 → uniform_coordinate_condition_double_level

def complex_matrix_criterion_1 : Prop :=
  ∀ g M : ℕ, 0 < M → 6 ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      matrix_congruence_condition_2 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, the_102 M (siegel_action γ τ) (A *ᵥ z) c = h z * the_102 M τ z c) →
            IsUnit (siegel_action_denominator γ τ).det ∧ A = (siegel_action_denominator γ τ)⁻¹ᵀ

def complex_matrix_norm_bound : Prop :=
  finite_matrix_condition_6 → uniformization_differentiability_condition → complex_matrix_criterion_1

def exists_siegel_factor_sq_eq_det : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    matrix_congruence_condition_2 4 γ → ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ ∧ ∃ s : ℂ,
      siegel_factor_condition γ τ s ∧ s ^ 2 = (siegel_action_denominator γ τ).det

def complex_matrix_factorization_condition : Prop :=
  complex_matrix_condition_14 → siegel_factor_mul → symplectic_level_two_generation →
    representation_condition_2 → lattice_condition_1 →
      exists_siegel_factor_sq_eq_det_mul_det → exists_siegel_factor_sq_eq_det

def complex_matrix_relation_2 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    matrix_congruence_condition_2 4 γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ z : Fin g → ℂ,
      theta_phase_2 (siegel_action γ τ) 0 0 ((siegel_action_denominator γ τ)⁻¹ᵀ *ᵥ z) ^ 2 =
        (siegel_action_denominator γ τ).det *
          Complex.exp (2 * Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
            (siegel_action_denominator γ τ)⁻¹ᵀ) *ᵥ z)) *
          theta_phase_2 τ 0 0 z ^ 2

def complex_matrix_projection_condition : Prop :=
  complex_matrix_condition_14 → exists_siegel_factor_sq_eq_det → complex_matrix_relation_2

def complex_matrix_bound_condition : Prop :=
  complex_matrix_criterion_1 → complex_matrix_relation_2 →
    ∀ g M : ℕ, 0 < M → 12 ∣ M →
      ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
        matrix_congruence_condition_2 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
          ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
            (∀ z c, the_102 M (siegel_action γ τ) (A *ᵥ z) c =
              h z * the_102 M τ z c) →
              h 0 ^ 2 = (siegel_action_denominator γ τ).det

end w_arith.AbelianHeights_1
