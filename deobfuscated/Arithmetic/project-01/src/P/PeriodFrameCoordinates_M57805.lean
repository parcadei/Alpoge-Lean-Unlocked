module
public import P.ComplexLatticeVector_M94780
public import P.DerivationLatticeCoordinate_M41247
public import P.SiegelTransformActionLaws_M48005

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

def theta_characteristic_value (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, exp (Real.pi * I * ((fun j => (n j : ℂ) + α j) ⬝ᵥ τ *ᵥ
      fun j => (n j : ℂ) + α j) +
    2 * Real.pi * I * ((fun j => (n j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)))

def period_frame_coordinates (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Der_100 g M ⊕ Frame g M → ℂ :=
  Sum.elim (theta_value_at_level M τ) (derivation_divergence M τ)

def frame_index_degree (g M : ℕ) : Der_100 g M ⊕ Frame g M → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => matrix_size_bound_3 g)

def polynomial_elimination_condition_22 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ → ∃ h : ℂ, h ^ 2 = (-(I • τ)).det ∧
    ∀ ξ : Fin g → ℝ,
      ∫ x : Fin g → ℝ, exp (Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ)) -
          2 * Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ fun j => (ξ j : ℂ))) =
        h⁻¹ * exp (-(Real.pi * I * ((fun j => (ξ j : ℂ)) ⬝ᵥ τ⁻¹ *ᵥ fun j => (ξ j : ℂ))))

def polynomial_degree_condition_45 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ → ∀ α β : Fin g → ℝ,
    theta_characteristic_value τ α β = ∑' m : Fin g → ℤ, ∫ x : Fin g → ℝ,
      exp (Real.pi * I * ((fun j => (x j : ℂ) + α j) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ) + α j) +
        2 * Real.pi * I * ((fun j => (x j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)) -
        2 * Real.pi * I * ((fun j => (m j : ℂ)) ⬝ᵥ fun j => (x j : ℂ)))

def theta_characteristic_inversion_formula : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ → ∃ h : ℂ, h ^ 2 = (-(I • τ)).det ∧
    ∀ α β : Fin g → ℝ, theta_characteristic_value (-τ⁻¹) α β =
      h * exp (2 * Real.pi * I * (α ⬝ᵥ β : ℝ)) * theta_characteristic_value τ β (-α)

def polynomial_coefficient_condition_22 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ → ∀ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm →
    ∀ α β : Fin g → ℝ, theta_characteristic_value (τ + B.map (Int.cast : ℤ → ℂ)) α β =
      exp (-(Real.pi * I * ((α ⬝ᵥ B.map (Int.cast : ℤ → ℝ) *ᵥ α : ℝ) +
          (α ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))) *
        theta_characteristic_value τ α (β + B.map (Int.cast : ℤ → ℝ) *ᵥ α + fun j => (B j j : ℝ) / 2)

def theta_characteristic_change_of_basis : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ → ∀ U : Matrix (Fin g) (Fin g) ℤ,
    IsUnit U.det → ∀ α β : Fin g → ℝ,
      theta_characteristic_value (U.map (Int.cast : ℤ → ℂ) * τ * (U.map (Int.cast : ℤ → ℂ))ᵀ) α β =
        theta_characteristic_value τ ((U.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ α) ((U.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ β)

def polynomial_expansion_condition_1 : Prop :=
  ∀ g : ℕ, (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) (k : Fin g → ℤ),
      theta_characteristic_value τ (α + fun j => (k j : ℝ)) β = theta_characteristic_value τ α β ∧
        theta_characteristic_value τ α (β + fun j => (k j : ℝ)) =
          exp (2 * Real.pi * I * (α ⬝ᵥ fun j => (k j : ℝ) : ℝ)) * theta_characteristic_value τ α β) ∧
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ), theta_characteristic_value τ (-α) (-β) = theta_characteristic_value τ α β) ∧
    ∀ (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M),
      theta_value_at_level M τ c =
        theta_characteristic_value τ (fun j => ((c.1 j : ℕ) : ℝ) / M) (fun j => ((c.2 j : ℕ) : ℝ) / M)

def integral_symplectic_generators : Prop :=
  ∀ g : ℕ, Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ} = ⊤

def theta_transformation_even_level : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : Der_100 g M ≃ Der_100 g M) (ζ : Der_100 g M → ℂ),
      (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
        ∃ h : ℂ, h ^ 2 = (period_matrix_action γ τ).det ∧
          ∀ c, theta_value_at_level M (siegel_transform γ τ) c = h * ζ c * theta_value_at_level M τ (σ c)

def period_frame_polynomial_conversion_condition : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : Der_100 g M ≃ Der_100 g M) (ζ : Der_100 g M → ℂ),
      (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
        ∃ h : ℂ, h ^ 2 = (period_matrix_action γ τ).det ∧
          (∀ c, theta_value_at_level M (siegel_transform γ τ) c = h * ζ c * theta_value_at_level M τ (σ c)) ∧
          ∀ f : Frame g M, derivation_divergence M (siegel_transform γ τ) f =
            h ^ matrix_size_bound_3 g * (∏ s, ζ (f s)) * derivation_divergence M τ (fun s => σ (f s))

def polynomial_coefficient_condition_29 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∃ L : ℕ, 0 < L ∧ ∀ C : Matrix (Fin g) (Fin g) ℤ, C.IsSymm →
    (∀ i j, (L : ℤ) ∣ C i j) → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      IsUnit (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
        Siegel_1 (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) ∧
        ∃ κ : ℂ, κ ^ 2 = (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧ ∀ c : Der_100 g M,
          theta_value_at_level M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) c = κ * theta_value_at_level M τ c

def polynomial_representation_condition_8 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∃ L : ℕ, 0 < L ∧ ∀ C : Matrix (Fin g) (Fin g) ℤ, C.IsSymm →
    (∀ i j, (L : ℤ) ∣ C i j) → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      IsUnit (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
        Siegel_1 (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) ∧
        ∃ κ : ℂ, κ ^ 2 = (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
          (∀ c : Der_100 g M,
            theta_value_at_level M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) c =
              κ * theta_value_at_level M τ c) ∧
          ∀ f : Frame g M, derivation_divergence M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) f =
            κ ^ matrix_size_bound_3 g * derivation_divergence M τ f

def polynomial_filtration_condition_1 : Prop :=
  ∀ g M : ℕ, 1 ≤ g → 2 ∣ M → 0 < M → ∀ G : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ,
    (∀ τ, Siegel_1 τ → aeval (period_frame_coordinates M τ) G = 0) →
      ∀ m τ, Siegel_1 τ →
        aeval (period_frame_coordinates M τ) (weightedHomogeneousComponent (frame_index_degree g M) m G) = 0

def polynomial_rank_condition : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∃ c : Der_100 g M, theta_value_at_level M τ c ≠ 0

def period_frame_polynomial_condition : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∃ K : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ f : Frame g M,
      ∃ c : Der_100 g M, ‖derivation_divergence M τ f‖ ≤ K * ‖theta_value_at_level M τ c‖ ^ matrix_size_bound_3 g

def polynomial_system_condition_2 : Prop := polynomial_elimination_condition_22 → polynomial_degree_condition_45 → theta_characteristic_inversion_formula

def polynomial_family_condition_30 : Prop :=
  theta_characteristic_inversion_formula → polynomial_coefficient_condition_22 → theta_characteristic_change_of_basis → polynomial_expansion_condition_1 →
    integral_symplectic_generators → siegel_transform_action_laws → theta_transformation_even_level

def polynomial_coordinate_hypothesis : Prop :=
  theta_transformation_even_level → continuous_differential_condition_2 → lattice_differential_continuity_condition → siegel_transform_action_laws →
    polynomial_rank_condition → period_frame_polynomial_conversion_condition

def polynomial_sum_condition : Prop :=
  theta_characteristic_inversion_formula → polynomial_coefficient_condition_22 → polynomial_expansion_condition_1 → polynomial_coefficient_condition_29

def polynomial_evaluation_condition_49 : Prop :=
  polynomial_coefficient_condition_29 → continuous_differential_condition_2 → lattice_differential_continuity_condition → polynomial_rank_condition →
    polynomial_representation_condition_8

def polynomial_specialization_condition_17 : Prop := polynomial_representation_condition_8 → polynomial_filtration_condition_1

def polynomial_growth_hypothesis_1 : Prop :=
  period_frame_polynomial_conversion_condition → siegel_transform_action_laws → multivariate_polynomial_condition_70 → exponential_gaussian_polynomial_estimate →
    lattice_differential_continuity_condition → period_frame_polynomial_condition

end w_arith.AbelianHeights_1
