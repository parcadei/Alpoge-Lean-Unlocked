module
public import P.PolynomialRelationCondition_M49949
public import P.PeriodRelationIdeal_M99757
public import P.EliminationOfContinuousPolynomials_M21670

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

def theta_frame_locus (g M : ℕ) : Set (Der_100 g M ⊕ Frame g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ ∧ ∃ s : ℂ,
    x = Sum.elim (fun c => s * theta_value_at_level M τ c) (fun f => s ^ matrix_size_bound_3 g * derivation_divergence M τ f)}

def frame_relation_ideal (g M : ℕ) : Ideal (MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ) :=
  vanishingIdeal ℂ (theta_frame_locus g M)

def polynomial_relation_condition_54 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : upper_triangular_indices g → ℂ, ‖t‖ < ε → Siegel_1 (upper_triangular_deformation τ t)) ∧
    ∀ f : Frame g M,
      ContDiffOn ℂ 1 (fun t => derivation_divergence M (upper_triangular_deformation τ t) f) (Metric.ball 0 ε)

def polynomial_auxiliary_condition_4 : Prop :=
  ∀ g M : ℕ, (frame_relation_ideal g M).IsPrime

def polynomial_complexity_condition_4 : Prop :=
  polynomial_relation_condition_8 → polynomial_relation_condition_54 → polynomial_auxiliary_condition_4

def uniform_growth_condition_2 : Prop :=
  ∀ (g M : ℕ) (q : Fin (g * (g + 1) / 2 + 2) → MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + 2)) ℂ, R ≠ 0 ∧ aeval q R ∈ frame_relation_ideal g M

def polynomial_family_condition_9 : Prop :=
  period_relation_integral_continuity_condition → uniform_growth_condition_2

def polynomial_evaluation_condition_16 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (theta_frame_locus g M),
      (∃ T : Finset (Der_100 g M), admissible_rank_indices M T ∧
        eval (fun c => x (Sum.inl c)) (rank_condition_polynomial_1 T) ≠ 0) → x ∈ theta_frame_locus g M

def polynomial_degree_condition_118 : Prop :=
  siegel_transform_action_laws → multivariate_polynomial_condition_70 → elimination_polynomial_continuity_condition → polynomial_relation_condition_8 →
    polynomial_relation_condition_54 → multivariate_polynomial_relation_14 → polynomial_evaluation_condition_16

def theta_frame_locus_of_rank_witness : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (frame_relation_ideal g M),
      (∃ T : Finset (Der_100 g M), admissible_rank_indices M T ∧
        eval (fun c => x (Sum.inl c)) (rank_condition_polynomial_1 T) ≠ 0) → x ∈ theta_frame_locus g M

def polynomial_family_condition_4 : Prop :=
  polynomial_auxiliary_condition_4 → uniform_growth_condition_2 → mv_polynomial_relation_condition_1 →
    polynomial_relation_condition_8 → polynomial_relation_condition_54 → polynomial_evaluation_condition_16 → smooth_map_condition_2 →
      nonvanishing_locus_dense_in_zero_locus → differential_continuity_condition_26 → continuous_differential_condition_5 → theta_frame_locus_of_rank_witness

def polynomial_locus_condition_2 : Prop :=
  theta_frame_locus_of_rank_witness → mv_polynomial_degree_condition_4 → generic_period_frame_parametrization

end w_arith.AbelianHeights_1
