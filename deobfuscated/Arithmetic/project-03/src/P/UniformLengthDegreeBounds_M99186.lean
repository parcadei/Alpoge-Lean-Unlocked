module
public import P.AuxiliarySizeBound_M39483
public import P.PairedThetaEvaluationApproximation_M06785
public import P.ContinuousPolynomialBound_M10795

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RealPolynomialCoordinates

open MvPolynomial

variable {g M : ℕ}

def theta_degree_condition (g M D : ℕ) : Prop :=
  ∀ I : Option (Fin g) → Der_100 g M,
    ∃ q : Polynomial (MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℚ), q.Monic ∧
      (∀ (k : ℕ) (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ),
        ((q.coeff k).coeff m).den ∣ D) ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), Siegel_1 τ →
        q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * theta_value_at_level M τ c)
            (fun c => (t : ℂ) * the_102 M τ z c))).toRingHom
          ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) *
            (period_frame_value M τ z I / (2 * Real.pi * Complex.I) ^ g)) = 0

def polynomial_level_condition_9 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → period_frame_monic_theta_relation g M

def uniform_length_degree_bounds (L : ℕ → ℕ) (D : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    0 < D g M ∧ theta_degree_condition g M (D g M)

def polynomial_level_size_condition (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → 0 < N g M ∧ number_field_degree_bound_condition g M hM (N g M)

def polynomial_bound_of_theta_degree : Prop :=
  ∀ g M D : ℕ, 0 < D → theta_degree_condition g M D → scaled_theta_derivative_monic_relation g M D

def polynomial_level_degree_bound (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → scaled_period_frame_eq_of_paired_theta_eq g M

def polynomial_level_growth_condition (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → continuous_on_theta_coordinate_expression g M

def polynomial_level_support_bound (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → exists_separating_frame_at_theta_pair g M

def polynomial_level_coefficient_bound (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → coordinate_continuity_condition g M

def polynomial_level_uniformity (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → exists_bihomogeneous_rank_relation g M

def coordinate_continuity_of_level_bounds : Prop :=
  rational_representation_of_continuous_root → power_denominator_representation → rank_relation_ideal_is_prime → theta_coordinate_nonvanishing_exists →
    matrix_function_bound_1 → zero_locus_subset_closure_of_nonvanishing → mv_polynomial_degree_condition_4 →
    ∀ g M : ℕ, 0 < M → 4 ∣ M → period_frame_monic_theta_relation g M → scaled_period_frame_eq_of_paired_theta_eq g M →
      continuous_on_theta_coordinate_expression g M → exists_separating_frame_at_theta_pair g M →
        coordinate_continuity_condition g M

def continuous_polynomial_condition_of_elimination : Prop :=
  mv_polynomial_elimination_hypothesis → ∀ g M : ℕ, 0 < M → scaled_period_frame_eq_of_paired_theta_eq g M → mem_paired_locus_of_rank_relations g M →
    nearby_realization_of_paired_theta_evaluation g M → continuous_on_theta_coordinate_expression g M

end w_arith.AbelianHeights_1.RealPolynomialCoordinates
