module
public import P.PolynomialRelationCondition_M49949

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

variable {g : ℕ}

def period_frame_value (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → Der_100 g M) : ℂ :=
  (Matrix.of fun s t : Option (Fin g) =>
    t.elim (the_102 M τ z (I s)) fun j =>
      fderiv ℂ (fun w => the_102 M τ w (I s)) z (Pi.single j 1)).det

def paired_coordinate_locus (g M : ℕ) : Set (Der_100 g M ⊕ Der_100 g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ ∧ ∃ (z : Fin g → ℂ) (s r : ℂ),
    x = Sum.elim (s • period_coordinate_value M τ) (r • fun c => the_102 M τ z c)}

def rank_relation_ideal (g M : ℕ) : Ideal (MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) :=
  vanishingIdeal ℂ (paired_coordinate_locus g M)

def period_frame_polynomial_span_condition : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (rank_relation_ideal g M),
      (∃ T : Finset (Der_100 g M), admissible_rank_indices M T ∧
        eval (fun c => x (Sum.inl c)) (rank_condition_polynomial_1 T) ≠ 0) →
      (∃ c : Der_100 g M, x (Sum.inr c) ≠ 0) → x ∈ paired_coordinate_locus g M

def mv_polynomial_elimination_hypothesis : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : upper_triangular_indices g → ℂ, ‖t‖ < ε → Siegel_1 (upper_triangular_deformation τ t)) ∧
    ∀ c : Der_100 g M,
      ContDiffOn ℂ 1 (fun p : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) =>
        the_102 M (upper_triangular_deformation τ p.1) p.2 c) (Metric.ball 0 ε ×ˢ Set.univ)

def period_polynomial_span_condition : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → period_matrix_bound_2 c τ →
      ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → Der_100 g M, period_frame_value M τ z I ≠ 0

def period_frame_nonvanishing_at_multiples : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → Der_100 g M, period_frame_value M τ z I ≠ 0

def period_frame_interpolation_condition : Prop :=
  siegel_transform_action_laws → multivariate_polynomial_condition_70 → polynomial_factor_condition_6 → mv_polynomial_elimination_hypothesis →
    period_polynomial_span_condition → period_frame_nonvanishing_at_multiples

def polynomial_pullback_condition : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (paired_coordinate_locus g M),
      (∃ T : Finset (Der_100 g M), admissible_rank_indices M T ∧
        eval (fun c => x (Sum.inl c)) (rank_condition_polynomial_1 T) ≠ 0) →
      (∃ c : Der_100 g M, x (Sum.inr c) ≠ 0) → x ∈ paired_coordinate_locus g M

def period_frame_vanishing_condition : Prop :=
  siegel_transform_action_laws → multivariate_polynomial_condition_70 → polynomial_factor_condition_6 → mv_polynomial_elimination_hypothesis →
    multivariate_polynomial_relation_14 → exists_nonzero_level_two_theta_value → polynomial_pullback_condition

def period_polynomial_degree_condition : Prop :=
  ∀ g M : ℕ, (rank_relation_ideal g M).IsPrime

def polynomial_divisibility_condition : Prop :=
  mv_polynomial_elimination_hypothesis → period_polynomial_degree_condition

def exists_nonzero_relation_mod_rank_ideal : Prop :=
  ∀ (g M : ℕ)
    (q : Fin (g * (g + 1) / 2 + g + 3) → MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + g + 3)) ℂ, R ≠ 0 ∧ aeval q R ∈ rank_relation_ideal g M

def polynomial_multiplicity_condition : Prop :=
  period_polynomial_degree_condition → exists_nonzero_relation_mod_rank_ideal → mv_polynomial_relation_condition_1 →
    period_frame_nonvanishing_at_multiples → polynomial_relation_condition_8 → mv_polynomial_elimination_hypothesis → polynomial_pullback_condition →
      smooth_map_condition_2 → nonvanishing_locus_dense_in_zero_locus → differential_continuity_condition_26 →
        continuous_differential_condition_5 → period_frame_polynomial_span_condition

end w_arith.AbelianHeights_1
