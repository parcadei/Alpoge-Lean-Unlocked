module
public import P.AuxiliarySizeBound_M39483
public import P.PolynomialRelationOfMatrixConditions_M47655
public import P.PeriodFrameValue_M35908
public import P.PolynomialRelationCondition_M49949
public import P.MultivariatePolynomialCondition_M84517
public import P.ContinuousPolynomialBound_M10795

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RealPolynomialCoordinates

open MvPolynomial Matrix

variable {g M : ℕ}

def polynomial_dimension_condition_3 (g M : ℕ) : Prop :=
  ∀ x ∈ closure (paired_coordinate_locus g M),
    (∃ T : Finset (Der_100 g M), admissible_rank_indices M T ∧
      eval (fun c => x (Sum.inl c)) (rank_condition_polynomial_1 T) ≠ 0) →
    (∃ c : Der_100 g M, x (Sum.inr c) ≠ 0) → x ∈ paired_coordinate_locus g M

def exists_nonzero_period_frame_value (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → period_matrix_bound_2 c τ →
    ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → Der_100 g M, period_frame_value M τ z I ≠ 0

def rank_polynomial_exponential_decay (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → period_matrix_bound_2 c τ →
      (∃ c' : Der_100 g M, δ ≤ ‖theta_value_at_level M τ c'‖) ∧
      (∀ c' : Der_100 g M, ‖theta_value_at_level M τ c'‖ ≤ C) ∧
      ∀ T : Finset (Der_100 g M), admissible_rank_indices M T →
        ‖eval (period_coordinate_value M τ) (rank_condition_polynomial_1 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def uniform_rank_condition (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → Siegel_1 τ' →
    (∀ p q, theta_data_equivalent 2 τ τ' (scaled_period_vector τ M p q) (scaled_period_vector τ' M p q)) →
      ∀ z, ∃ z', theta_data_equivalent 2 τ τ' z z'

def polynomial_complexity_condition_9 (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → Siegel_1 τ' → period_matrix_relation_2 M τ τ' →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      matrix_congruence_condition_2 (M * 2) γ ∧ τ' = siegel_action γ τ

def indexed_polynomial_condition (g M : ℕ) : Prop :=
  ∀ τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ₁ → Siegel_1 τ₂ → period_matrix_relation_2 M τ₁ τ₂ →
    ∀ z, ∃ z', theta_data_equivalent M τ₁ τ₂ z z'

def degree_growth_condition_4 (k : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < k g ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ y : Der_100 g 2 → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (Der_100 g 2) ℂ, G.IsHomogeneous (k g) →
        (∀ z, eval (theta_coordinates 2 τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • theta_coordinates 2 τ z

def polynomial_bound_condition_6 (m : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g N k : ℕ, 0 < N → 2 ∣ N → 0 < k → 0 < m g N k ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (Der_100 g N) ℂ), Siegel_1 τ →
      G.IsHomogeneous k →
      (∀ p q, eval (theta_coordinates N τ (scaled_period_vector τ (m g N k) p q)) G = 0) →
        ∀ z, eval (theta_coordinates N τ z) G = 0

def uniform_degree_bound (K : ℕ → ℕ → ℕ) : Prop :=
  ∀ g N : ℕ, 2 ≤ N → 0 < K g N ∧ ∀ M : ℕ, 0 < M → K g N ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      matrix_congruence_condition_2 (M * N) γ → ∃ ε : Der_100 g M → ℂ,
        (∀ c c', chart_compatible M N c c' → ε c = ε c') ∧
        ∀ τ, Siegel_1 τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, the_102 M (siegel_action γ τ) (A *ᵥ z) c = h z * ε c * the_102 M τ z c

def uniform_coefficient_bound (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → mem_paired_locus_of_rank_relations g M

def uniform_elimination_bound (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → indexed_polynomial_condition g M

def degree_growth_condition_5 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → positive_level_condition g M hM

def combined_polynomial_bound (L B B' : ℕ → ℕ) (g : ℕ) : ℕ :=
  L g * (2 * max (B g) 1) * (4 * max (B' g) 1)

def degree_parameter_lcm (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ) (g : ℕ) : ℕ :=
  Nat.lcm (2 * m g 2 (k g)) (K g 2)

def combined_polynomial_bound_3 (L L' : ℕ → ℕ) (g : ℕ) : ℕ :=
  2 * Nat.lcm 4 (Nat.lcm (L g) (L' g))

def polynomial_derivation_condition : Prop :=
  uniform_degree_bound fun _ N => 2 * N

def polynomial_growth_condition_11 : Prop :=
  differential_continuity_condition_8 → uniformization_differentiability_condition → multivariate_polynomial_condition_2 →
    exists_double_period_translation_1 → exists_congruent_symplectic_siegel_action → exists_compatible_nonzero_theta_chart →
    ∀ (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ), degree_growth_condition_4 k →
      polynomial_bound_condition_6 m → uniform_degree_bound K →
      ∀ g M : ℕ, 0 < M → 2 * m g 2 (k g) ∣ M → K g 2 ∣ M → indexed_polynomial_condition g M

def analytic_polynomial_bound_of_eventual_rank : Prop :=
  siegel_transform_action_laws → polynomial_factor_condition_6 → mv_polynomial_elimination_hypothesis →
    ∀ (g : ℕ) (c : ℝ) (B : ℕ), 0 < c → exists_symplectic_transform_with_period_bound g c →
      (∀ M : ℕ, B ≤ M → exists_nonzero_period_frame_value g c M) →
      ∀ M : ℕ, 0 < M → 2 * max B 1 ∣ M → analytic_polynomial_condition_2 g M

def polynomial_dimension_of_eventual_growth : Prop :=
  siegel_transform_action_laws → polynomial_factor_condition_6 → mv_polynomial_elimination_hypothesis →
    exists_nonzero_level_two_theta_value →
    ∀ (g : ℕ) (c : ℝ) (B : ℕ), 0 < c → exists_symplectic_transform_with_period_bound g c →
      (∀ M : ℕ, B ≤ M → rank_polynomial_exponential_decay g c M) →
      ∀ M : ℕ, 0 < M → 4 * max B 1 ∣ M → polynomial_dimension_condition_3 g M

def polynomial_level_of_dimension_and_bound : Prop :=
  period_polynomial_degree_condition → exists_nonzero_relation_mod_rank_ideal → polynomial_relation_condition_8 → mv_polynomial_elimination_hypothesis →
    smooth_map_condition_2 → nonvanishing_locus_dense_in_zero_locus → differential_continuity_condition_26 →
    continuous_differential_condition_5 →
    ∀ g M : ℕ, 0 < M → continuous_level_condition g M → analytic_polynomial_condition_2 g M →
      polynomial_dimension_condition_3 g M → mem_paired_locus_of_rank_relations g M

def positive_level_of_indexed_polynomials : Prop :=
  mv_polynomial_degree_condition_4 → admissible_rank_indices_map_shift → uniformization_differentiability_condition → level_coefficient_degree_condition →
    ∀ (g M : ℕ) (hM : 0 < M), 4 ∣ M → mem_paired_locus_of_rank_relations g M → indexed_polynomial_condition g M →
      level_relation_vanishing_under_aut g M hM → positive_level_condition_2 g M hM

def polynomial_estimate_condition_2 : Prop :=
  analytic_polynomial_bound_of_eventual_rank → polynomial_dimension_of_eventual_growth → polynomial_level_of_dimension_and_bound →
  exists_nonzero_relation_mod_rank_ideal →
    ∀ (L B B' : ℕ → ℕ) (c : ℕ → ℝ),
      (∀ g, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → continuous_level_condition g M) →
      continuous_polynomial_bound_1 c →
      (∀ g M : ℕ, B g ≤ M → exists_nonzero_period_frame_value g (c g) M) →
      (∀ g M : ℕ, B' g ≤ M → rank_polynomial_exponential_decay g (c g) M) →
      uniform_coefficient_bound (combined_polynomial_bound L B B')

def polynomial_complexity_condition_1 : Prop :=
  positive_level_of_indexed_polynomials → number_field_measure_condition → uniform_model_arithmetic_height_condition → uniformization_differentiability_condition →
    ∀ L L' : ℕ → ℕ, uniform_coefficient_bound L → uniform_elimination_bound L' →
      degree_growth_condition_5 (combined_polynomial_bound_3 L L')

end w_arith.AbelianHeights_1.RealPolynomialCoordinates
