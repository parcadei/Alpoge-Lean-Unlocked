module
public import P.AuxiliarySizeBound_M39483
public import P.PolynomialRelationCondition_M49949
public import P.ThetaFrameLocus_M78757
public import P.DetMapIntCastReal_M03278
public import P.ContinuousPolynomialBound_M10795

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RealPolynomialCoordinates

open Matrix Complex MvPolynomial

variable {g M : ℕ}

def polynomial_constant_bound (C : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < C g ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ ∏ i, integral_matrix_transform_1 Y U i i ≤ C g * Y.det

def genus_bound_constant (g : ℕ) : ℝ :=
  (4 / 3 : ℝ) ^ (g * (g - 1) / 2)

def genus_bound_constant_polynomial_bound : Prop :=
  polynomial_constant_bound genus_bound_constant

def polynomial_constant_bound_1 (c : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < c g ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      let Y' := (U.map (Int.cast : ℤ → ℝ))ᵀ * Y * U.map (Int.cast : ℤ → ℝ)
      (∀ i j, i ≤ j → Y' i i ≤ Y' j j) ∧ (∀ i j, i < j → 2 * |Y' i j| ≤ Y' i i) ∧
        ∀ m : Fin g → ℝ, c g * ∑ i, Y' i i * m i ^ 2 ≤ m ⬝ᵥ Y' *ᵥ m

def genus_growth_bound_1 (C : ℕ → ℝ) (g : ℕ) : ℝ :=
  1 / (C g * (g.factorial * g + 1))

def genus_growth_preserves_polynomial_bound : Prop :=
  ∀ C : ℕ → ℝ, polynomial_constant_bound C → polynomial_constant_bound_1 (genus_growth_bound_1 C)

def continuous_polynomial_bound_of_representation : Prop :=
  ∀ c : ℕ → ℝ, siegel_transform_action_laws → polynomial_constant_bound_1 c → exists_siegel_transform_max_im_det →
    continuous_polynomial_bound_1 fun g => min (c g) (1 / 2)

def polynomial_growth_constant (g : ℕ) (c : ℝ) : ℝ :=
  ∑' m : Fin g → ℤ, (∑ i, (m i : ℝ) ^ 2) *
    Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (m i : ℝ) ^ 2))

def polynomial_degree_threshold (g : ℕ) (c : ℝ) : ℕ :=
  ⌊4 * g / c ^ 2 + 4 * (Fintype.card (Option (upper_triangular_indices g)) + 1) *
    ((2 * g + 3) * (2 * Real.exp (Real.pi * c ^ 2 / 2) / (Real.pi * c ^ 2 / 2) ^ 2) *
      polynomial_growth_constant g c) + 1⌋₊ + 1

def polynomial_threshold_condition_1 (M₁ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, M₁ g c ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → period_matrix_bound_2 c τ →
      ∃ f : Frame g M, derivation_divergence M τ f ≠ 0

def polynomial_uniformity : Prop :=
  polynomial_threshold_condition_1 polynomial_degree_threshold

def exists_frame_nonzero_divergence_at_multiples (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∃ f : Frame g M, derivation_divergence M τ f ≠ 0

def global_frame_nonvanishing_reduction : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), siegel_transform_action_laws → continuous_polynomial_bound_1 c →
    polynomial_threshold_condition_1 M₁ → exists_nonzero_divergence_siegel_transform →
      exists_frame_nonzero_divergence_at_multiples fun g => 2 * max (M₁ g (c g)) 1

def polynomial_growth_constant_1 (g : ℕ) (c : ℝ) : ℝ :=
  ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 4 * ∑ i, (n i : ℝ) ^ 2))

def polynomial_cutoff (g : ℕ) (c : ℝ) : ℕ :=
  ⌊2 * polynomial_growth_constant_1 g c / (Real.pi * c ^ 2 / 4)⌋₊ + 2

def polynomial_count_bound_1 (M₁ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, M₁ g c ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → period_matrix_bound_2 c τ →
      (∃ c' : Der_100 g M, δ ≤ ‖theta_value_at_level M τ c'‖) ∧
      (∀ c' : Der_100 g M, ‖theta_value_at_level M τ c'‖ ≤ C) ∧
      ∀ T : Finset (Der_100 g M), admissible_rank_indices M T →
        ‖eval (period_coordinate_value M τ) (rank_condition_polynomial_1 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def theta_decay_at_explicit_cutoff : Prop :=
  polynomial_count_bound_1 polynomial_cutoff

def sequence_growth_condition_1 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ closure (derivation_coordinate_locus g M),
      (∃ T : Finset (Der_100 g M), admissible_rank_indices M T ∧ eval x (rank_condition_polynomial_1 T) ≠ 0) →
        x ∈ derivation_coordinate_locus g M

def theta_image_closure_reduction : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), siegel_transform_action_laws → continuous_polynomial_bound_1 c →
    polynomial_factor_condition_6 → polynomial_relation_condition_8 → polynomial_count_bound_1 M₁ →
      sequence_growth_condition_1 fun g => 2 * max (M₁ g (c g)) 1

def derivation_locus_level_cutoff (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ zeroLocus ℂ (theta_relation_ideal g M),
      (∃ T : Finset (Der_100 g M), admissible_rank_indices M T ∧ eval x (rank_condition_polynomial_1 T) ≠ 0) →
        x ∈ derivation_coordinate_locus g M

def polynomial_degree_bound_of_product_scales : Prop :=
  ∀ L₁ L₂ : ℕ → ℕ, theta_relation_ideal_is_prime → polynomial_relation_elimination_condition → exists_frame_nonzero_divergence_at_multiples L₁ →
    polynomial_relation_condition_8 → sequence_growth_condition_1 L₂ → smooth_map_condition_2 →
      nonvanishing_locus_dense_in_zero_locus → differential_continuity_condition_26 → continuous_differential_condition_5 →
        derivation_locus_level_cutoff fun g => L₁ g * L₂ g

def degree_bound_condition_2 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ closure (theta_frame_locus g M),
      (∃ T : Finset (Der_100 g M), admissible_rank_indices M T ∧
        eval (fun c => x (Sum.inl c)) (rank_condition_polynomial_1 T) ≠ 0) → x ∈ theta_frame_locus g M

def multivariate_degree_condition_25 : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), siegel_transform_action_laws → continuous_polynomial_bound_1 c →
    elimination_polynomial_continuity_condition → polynomial_relation_condition_8 → polynomial_relation_condition_54 → polynomial_count_bound_1 M₁ →
      degree_bound_condition_2 fun g => 2 * (M₁ g (c g) + 1)

def length_bound_condition (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ zeroLocus ℂ (frame_relation_ideal g M),
      (∃ T : Finset (Der_100 g M), admissible_rank_indices M T ∧
        eval (fun c => x (Sum.inl c)) (rank_condition_polynomial_1 T) ≠ 0) → x ∈ theta_frame_locus g M

def multivariate_coefficient_condition_5 : Prop :=
  ∀ L₁ L₂ : ℕ → ℕ, polynomial_auxiliary_condition_4 → uniform_growth_condition_2 →
    exists_frame_nonzero_divergence_at_multiples L₁ → polynomial_relation_condition_8 → polynomial_relation_condition_54 →
      degree_bound_condition_2 L₂ → smooth_map_condition_2 → nonvanishing_locus_dense_in_zero_locus →
        differential_continuity_condition_26 → continuous_differential_condition_5 → length_bound_condition fun g => L₁ g * L₂ g

def scaled_theta_realization_condition (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∃ h : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ,
      (∃ τ, Siegel_1 τ ∧ eval (period_frame_coordinates M τ) h ≠ 0) ∧
      ∀ x : Der_100 g M ⊕ Frame g M → ℂ,
        (∀ G : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ,
          (∀ τ, Siegel_1 τ → eval (period_frame_coordinates M τ) G = 0) → eval x G = 0) →
        eval x h ≠ 0 → ∃ τ, Siegel_1 τ ∧ ∃ s : ℂ,
          x = Sum.elim (fun c => s * theta_value_at_level M τ c)
            (fun f => s ^ matrix_size_bound_3 g * derivation_divergence M τ f)

def multivariate_elimination_condition_2 : Prop :=
  ∀ L : ℕ → ℕ, length_bound_condition L → mv_polynomial_degree_condition_4 →
    scaled_theta_realization_condition fun g => 4 * L g

def shifted_gaussian_tail_cutoff (K : ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    period_matrix_bound_2 c τ → ∀ κ : ℝ, K g c ≤ κ → ∀ ρ : Fin g → ℝ, (∀ j, |ρ j| ≤ 1 / (2 * κ)) →
      Summable (fun d : Fin g → ℤ => Real.exp (-(Real.pi * κ *
        ((fun j => (d j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d j : ℝ) + ρ j)))) ∧
      2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, Real.exp (-(Real.pi * κ *
        ((fun j => (d.1 j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d.1 j : ℝ) + ρ j))) <
        Real.exp (-(Real.pi * κ * (ρ ⬝ᵥ τ.map Complex.im *ᵥ ρ)))

def polynomial_bound_constant_2 (g : ℕ) (c : ℝ) : ℝ :=
  (2 * g + 1) / c ^ 2

def polynomial_bound_condition_11 : Prop :=
  shifted_gaussian_tail_cutoff polynomial_bound_constant_2

def initial_threshold_condition (N₀ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ a b : ℕ, N₀ g c ≤ a → N₀ g c ≤ b →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → period_matrix_bound_2 c τ →
      ∀ F : (Fin g → ℂ) → ℂ, theta_transformation_law_2 (a + b) τ F → F ∈ intermediate_field_span a b τ

def initial_threshold_of_polynomial_size_bound : Prop :=
  ∀ K : ℕ → ℝ → ℝ, polynomial_elimination_condition_66 → mv_polynomial_filtration_condition → polynomial_specialization_condition_117 →
    shifted_gaussian_tail_cutoff K → initial_threshold_condition fun g c => ⌈2 * K g c⌉₊ + 1

def uniform_polynomial_threshold (N₀ : ℕ → ℕ) : Prop :=
  ∀ g a b : ℕ, N₀ g ≤ a → N₀ g ≤ b → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ F : (Fin g → ℂ) → ℂ, theta_transformation_law_2 (a + b) τ F → F ∈ intermediate_field_span a b τ

def polynomial_estimate_condition_1 : Prop :=
  ∀ (c : ℕ → ℝ) (N₀ : ℕ → ℝ → ℕ), siegel_transform_action_laws → continuous_polynomial_bound_1 c →
    initial_threshold_condition N₀ → theta_transformation_law_iff_siegel_transform_1 →
      uniform_polynomial_threshold fun g => max (N₀ g (c g)) 1

end w_arith.AbelianHeights_1.RealPolynomialCoordinates
