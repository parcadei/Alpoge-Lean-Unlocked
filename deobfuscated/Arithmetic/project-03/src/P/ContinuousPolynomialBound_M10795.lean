module
public import P.AuxiliarySizeBound_M39483
public import P.PairedThetaEvaluationApproximation_M06785
public import P.PeriodFrameValue_M35908
public import P.PolynomialRelationCondition_M49949

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RealPolynomialCoordinates

open MvPolynomial Matrix

def scaled_period_frame_eq_of_paired_theta_eq (g M : ℕ) : Prop :=
  ∀ (I : Option (Fin g) → Der_100 g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
    (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), Siegel_1 τ₁ → Siegel_1 τ₂ →
    paired_theta_evaluation M τ₁ z₁ s₁ t₁ = paired_theta_evaluation M τ₂ z₂ s₂ t₂ →
    s₁ ^ 2 * t₁ ^ (g + 1) * period_frame_value M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * period_frame_value M τ₂ z₂ I

def continuous_on_theta_coordinate_expression (g M : ℕ) : Prop :=
  ∀ I : Option (Fin g) → Der_100 g M, ContinuousOn (theta_coordinate_expression M I) (derivation_coordinate_locus_1 g M)

def exists_separating_frame_at_theta_pair (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel_1 τ →
    (∃ c, the_102 M τ z₀ c ≠ 0) →
    ∃ (d : ℕ) (𝒢 : SeparatingPolynomialData_1 (Der_100 g M ⊕ Der_100 g M) d)
      (h : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ),
      𝒢.BoundedIntegralFrame (rank_relation_ideal g M) h ∧
      (∀ x ∈ zeroLocus ℂ (rank_relation_ideal g M), eval x h ≠ 0 → x ∈ derivation_coordinate_locus_1 g M) ∧
      eval (𝒢.exists_embedding_tensor_retraction (theta_coordinate_pair_1 M τ z₀)) 𝒢.scaled_ball_mean_le_integral ≠ 0

def coordinate_continuity_condition (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (I : Option (Fin g) → Der_100 g M) (b : Der_100 g M),
      theta_value_at_level M τ b ≠ 0 → (∃ z, period_frame_value M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) (d e : ℕ),
        is_bihomogeneous A d e ∧ is_bihomogeneous B d e ∧ derivation_rank_relation M I b A B ∧
          ∃ z, eval (theta_coordinate_pair_1 M τ z) B ≠ 0 ∧ period_frame_value M τ z I ≠ 0

def exists_bihomogeneous_rank_relation (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (I : Option (Fin g) → Der_100 g M) (b : Der_100 g M),
      theta_value_at_level M τ b ≠ 0 → (∃ z, period_frame_value M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) (d e : ℕ),
        (∀ m, A.coeff m ∈ coefficient_field M) ∧ (∀ m, B.coeff m ∈ coefficient_field M) ∧
        is_bihomogeneous A d e ∧ is_bihomogeneous B d e ∧ derivation_rank_relation M I b A B ∧
          ∃ z, eval (theta_coordinate_pair_1 M τ z) B ≠ 0 ∧ period_frame_value M τ z I ≠ 0

def mem_paired_locus_of_rank_relations (g M : ℕ) : Prop :=
  ∀ x ∈ zeroLocus ℂ (rank_relation_ideal g M),
    (∃ T : Finset (Der_100 g M), admissible_rank_indices M T ∧
      eval (fun c => x (Sum.inl c)) (rank_condition_polynomial_1 T) ≠ 0) →
    (∃ c : Der_100 g M, x (Sum.inr c) ≠ 0) → x ∈ paired_coordinate_locus g M

def nearby_realization_of_paired_theta_evaluation (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel_1 τ →
    (∃ c, the_102 M τ z₀ c ≠ 0) →
    ∀ ε : ℝ, 0 < ε → ∃ O ∈ nhds (theta_coordinate_pair_1 M τ z₀),
      ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), Siegel_1 τ' →
        paired_theta_evaluation M τ' z s r ∈ O →
        ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), Siegel_1 τ'' ∧
          paired_theta_evaluation M τ'' z' s' r' = paired_theta_evaluation M τ' z s r ∧
          (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
          ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def continuous_level_condition (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∃ f : Frame g M, derivation_divergence M τ f ≠ 0

def analytic_polynomial_condition_2 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → Der_100 g M, period_frame_value M τ z I ≠ 0

def exists_symplectic_transform_with_period_bound (g : ℕ) (c : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, period_matrix_bound_2 c (siegel_transform γ τ)

def continuous_polynomial_bound_1 (c : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < c g ∧ exists_symplectic_transform_with_period_bound g (c g)

def uniform_continuity_degree_bound (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → 0 < N g M ∧ scaled_theta_derivative_monic_relation g M (N g M)

end w_arith.AbelianHeights_1.RealPolynomialCoordinates
