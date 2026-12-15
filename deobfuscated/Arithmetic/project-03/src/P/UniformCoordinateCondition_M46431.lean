module
public import P.AuxiliarySizeBound_M39483
public import P.PairedThetaEvaluation_M38560
public import P.ContinuousMatrixCondition_M37677
public import P.PrimeResidueCondition_M38174
public import P.ThetaMultiplierSqMulDetEqOne_M46673
public import P.WeierstrassUniformizationPoint_M60445
public import P.PolynomialRelationCondition_M49949
public import P.ContinuousPolynomialBound_M10795

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RealPolynomialCoordinates

open MvPolynomial Matrix

def paired_coordinate_map_injective_fderiv (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel_1 τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : upper_triangular_indices g → ℂ, ‖t‖ < ε → Siegel_1 (upper_triangular_deformation τ t)) ∧
    ContDiffOn ℂ 1 (paired_coordinate_map M τ) (Metric.ball 0 ε ×ˢ Set.univ) ∧
    Function.Injective (fderiv ℂ (paired_coordinate_map M τ) (0, z₀, 1, 1))

def theta_relation_condition_1 (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel_1 τ →
    (∃ c, the_102 M τ z₀ c ≠ 0) →
    ∀ U ∈ nhds ((0, z₀, 1, 1) : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ),
      ∃ O ∈ nhds (theta_coordinate_pair_1 M τ z₀),
        zeroLocus ℂ (rank_relation_ideal g M) ∩ O ⊆ paired_coordinate_map M τ '' U

def theta_coordinate_condition (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel_1 τ →
    (∃ c, the_102 M τ z₀ c ≠ 0) →
    ∃ K : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ), IsCompact K ∧
      (∀ p ∈ K, Siegel_1 p.1) ∧ ∃ O ∈ nhds (theta_coordinate_pair_1 M τ z₀),
        ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), Siegel_1 τ' →
          paired_theta_evaluation M τ' z s r ∈ O →
          ∃ p ∈ K, paired_theta_evaluation M p.1 p.2.1 p.2.2.1 p.2.2.2 = paired_theta_evaluation M τ' z s r

def paired_theta_eval_local_lifting (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel_1 τ →
    (∃ c, the_102 M τ z₀ c ≠ 0) →
    ∀ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ, Siegel_1 p.1 →
      paired_theta_evaluation M p.1 p.2.1 p.2.2.1 p.2.2.2 = theta_coordinate_pair_1 M τ z₀ →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ q in nhds p, Siegel_1 q.1 →
        ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), Siegel_1 τ'' ∧
          paired_theta_evaluation M τ'' z' s' r' = paired_theta_evaluation M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
          (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
          ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def uniform_continuity_bound (g : ℕ) (c : ℝ) (M₁ : ℕ) : Prop :=
  ∀ M : ℕ, M₁ ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → period_matrix_bound_2 c τ →
      (∃ c' : Der_100 g M, δ ≤ ‖theta_value_at_level M τ c'‖) ∧
      (∀ c' : Der_100 g M, ‖theta_value_at_level M τ c'‖ ≤ C) ∧
      ∀ T : Finset (Der_100 g M), admissible_rank_indices M T →
        ‖eval (period_coordinate_value M τ) (rank_condition_polynomial_1 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def bounded_continuous_polynomial_condition (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → Siegel_1 τ' →
      (∀ p q, theta_data_equivalent N τ τ' (scaled_period_vector τ M p q) (scaled_period_vector τ' M p q)) →
        ∀ z, ∃ z', theta_data_equivalent N τ τ' z z'

def theta_level_change_condition (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      matrix_congruence_condition_2 (M * N) γ → ∃ ε : Der_100 g M → ℂ,
        (∀ c c', chart_compatible M N c c' → ε c = ε c') ∧
        ∀ τ, Siegel_1 τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, the_102 M (siegel_action γ τ) (A *ᵥ z) c = h z * ε c * the_102 M τ z c

def uniform_coordinate_condition_1 (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      matrix_congruence_condition_2 (M * N) γ →
      ∃ (ε : Der_100 g M → ℂ) (A : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
        (h : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ),
        (∀ c c', chart_compatible M N c c' → ε c = ε c') ∧ ContinuousOn A {τ | Siegel_1 τ} ∧
        ContinuousOn h {x | Siegel_1 x.1} ∧
        ∀ τ, Siegel_1 τ → ∀ z, h (τ, z) ≠ 0 ∧
          ∀ c, the_102 M (siegel_action γ τ) (A τ *ᵥ z) c =
            h (τ, z) * ε c * the_102 M τ z c

def coordinate_bound_condition (g K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      matrix_congruence_condition_2 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, the_102 M (siegel_action γ τ) (A *ᵥ z) c = h z * the_102 M τ z c) →
            h 0 ^ 2 * A.det = 1

def continuous_polynomial_condition_8 : Prop :=
  (∀ g M : ℕ, genus_level_field_condition g M) →
    ∀ g M : ℕ, 0 < M → coordinate_continuity_condition g M → exists_bihomogeneous_rank_relation g M

def polynomial_continuity_hypothesis : Prop :=
  (∀ (g M : ℕ) (hM : 0 < M), intermediate_field_level_condition g M hM) → theta_number_field_extension_condition_1 → number_field_subfield_condition_1 →
    intermediate_field_polynomial_condition_4 → theta_coordinate_nonvanishing_exists → theta_intermediate_field_condition_1 → primitive_root_embedding_coprime_power →
    complex_embeddings_conjugate_by_ring_aut → mv_polynomial_degree_condition_4 →
    ∀ (g M : ℕ) (hM : 0 < M), 4 ∣ M → exists_bihomogeneous_rank_relation g M → genus_measure_bound g M →
      analytic_polynomial_condition_2 g M → siegel_coefficient_evaluation_identity g M hM

def continuous_evaluation_condition_4 : Prop :=
  mv_polynomial_degree_condition_4 → rank_relation_ideal_is_prime → exists_bounded_integral_frame_at_point →
    ∀ g M : ℕ, 0 < M → 4 ∣ M → paired_coordinate_map_injective_fderiv g M → theta_relation_condition_1 g M →
      exists_separating_frame_at_theta_pair g M

def polynomial_family_condition_3 : Prop :=
  mv_polynomial_elimination_hypothesis → ∀ g M : ℕ, 0 < M → continuous_level_condition g M →
    analytic_polynomial_condition_2 g M → paired_coordinate_map_injective_fderiv g M

def polynomial_continuity_condition : Prop :=
  mv_polynomial_degree_condition_4 → ∀ g M : ℕ, 0 < M → 4 ∣ M → mem_paired_locus_of_rank_relations g M →
    nearby_realization_of_paired_theta_evaluation g M → theta_relation_condition_1 g M

def polynomial_continuity_bound : Prop :=
  continuous_matrix_condition_2 → ∀ g M : ℕ, 0 < M → theta_coordinate_condition g M →
    paired_theta_eval_local_lifting g M → nearby_realization_of_paired_theta_evaluation g M

def continuous_polynomial_transfer : Prop :=
  continuous_matrix_condition_2 → matrix_group_generation_condition → uniformization_differentiability_condition →
    ∀ (g : ℕ) (c : ℝ), 0 < c → exists_symplectic_transform_with_period_bound g c → ∀ M₁ : ℕ, uniform_continuity_bound g c M₁ →
      ∀ M : ℕ, 0 < M → 4 ∣ M → M₁ ≤ M → theta_coordinate_condition g M

def polynomial_continuity_condition_10 : Prop :=
  differential_continuity_condition_8 → exists_differentiable_theta_data_lift → theta_lift_period_increment_constant → affine_of_constant_period_increments → theta_equiv_implies_scaled_period_shift →
    differential_approximation → exists_compatible_nonzero_theta_value →
    ∀ g K K₂ : ℕ, 0 < K → 0 < K₂ → bounded_continuous_polynomial_condition g 2 K →
      uniform_coordinate_condition_1 g 2 K₂ →
      ∀ M : ℕ, 0 < M → 2 * K * K₂ ∣ M → paired_theta_eval_local_lifting g M

def continuous_polynomial_family_condition : Prop :=
  differential_continuity_condition_8 → exists_differentiable_theta_data_lift → theta_lift_period_increment_constant → affine_of_constant_period_increments → theta_equiv_implies_scaled_period_shift →
    differential_approximation → exists_compatible_nonzero_theta_value → theta_coordinates_ne_zero →
    ∀ g K₁ K₂ K₃ : ℕ, 0 < K₁ → 0 < K₂ → 0 < K₃ → bounded_continuous_polynomial_condition g 2 K₁ →
      theta_level_change_condition g 2 K₂ → coordinate_bound_condition g K₃ →
      ∀ M : ℕ, 0 < M → 2 * K₁ * K₂ * K₃ ∣ M → scaled_period_frame_eq_of_paired_theta_eq g M

end w_arith.AbelianHeights_1.RealPolynomialCoordinates
