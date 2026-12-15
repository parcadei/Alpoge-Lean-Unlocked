module
public import P.PeriodRelationIdeal_M99757

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

def admissible_fourier_index {g : ℕ} (T : upper_triangular_indices g → ℤ) : Prop :=
  ∀ x : Fin g → ℝ, 0 ≤ ∑ p : upper_triangular_indices g, (T p : ℝ) * x p.1.1 * x p.1.2

def triangular_index_weight {g : ℕ} (T : upper_triangular_indices g → ℤ) : ℤ :=
  ∑ j : Fin g, T ⟨(j, j), le_refl j⟩

def symplectic_theta_transformation_law : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : Der_100 g M ≃ Der_100 g M) (ζ : Der_100 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (Der_100 g M), admissible_rank_indices M T → admissible_rank_indices M (T.map σ.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
        ∃ h : ℂ, h ^ 2 = (period_matrix_action γ τ).det ∧
          ∀ c, theta_value_at_level M (siegel_transform γ τ) c = h * ζ c * theta_value_at_level M τ (σ c)

def elimination_polynomial_continuity_condition : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : Der_100 g M ≃ Der_100 g M) (ζ : Der_100 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (Der_100 g M), admissible_rank_indices M T → admissible_rank_indices M (T.map σ.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
        ∃ h : ℂ, h ^ 2 = (period_matrix_action γ τ).det ∧
          (∀ c, theta_value_at_level M (siegel_transform γ τ) c = h * ζ c * theta_value_at_level M τ (σ c)) ∧
          ∀ f : Frame g M, derivation_divergence M (siegel_transform γ τ) f =
            h ^ matrix_size_bound_3 g * (∏ s, ζ (f s)) * derivation_divergence M τ (fun s => σ (f s))

def continuous_polynomial_condition_21 : Prop :=
  symplectic_theta_transformation_law → continuous_differential_condition_2 → lattice_differential_continuity_condition → siegel_transform_action_laws →
    polynomial_rank_condition → elimination_polynomial_continuity_condition

def det_im_siegel_transform : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ((siegel_transform γ τ).map Complex.im).det =
        (τ.map Complex.im).det / ‖(period_matrix_action γ τ).det‖ ^ 2

def card_admissible_fourier_indices_bound : Prop :=
  ∀ g : ℕ, ∃ C : ℝ, ∀ X : ℝ, 0 ≤ X → ∃ s : Finset (upper_triangular_indices g → ℤ),
    (∀ T, admissible_fourier_index T → (triangular_index_weight T : ℝ) ≤ X → T ∈ s) ∧
      (s.card : ℝ) ≤ (C * X + 1) ^ (g * (g + 1) / 2)

def theta_vanishing_of_fourier_support : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ L : ℕ, 0 < L → ∃ ρ : ℝ,
    ∀ (k : ℕ) (G : MvPolynomial (Der_100 g M) ℂ), 1 ≤ k → G.IsHomogeneous k →
    (∀ (σ : Der_100 g M ≃ Der_100 g M) (ζ : Der_100 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) → ∃ a : (upper_triangular_indices g → ℤ) → ℂ,
        (∀ T, a T ≠ 0 → admissible_fourier_index T ∧ ρ * k ≤ triangular_index_weight T) ∧
        ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
          HasSum (fun T : upper_triangular_indices g → ℤ => a T *
              exp (2 * Real.pi * I * (∑ p : upper_triangular_indices g, (T p : ℂ) * τ p.1.1 p.1.2) /
                (L : ℕ)))
            (eval (fun c => ζ c * theta_value_at_level M τ (σ c)) G)) →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → eval (theta_value_at_level M τ) G = 0

def period_frame_aeval_eq_zero : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ L : ℕ, 0 < L → ∃ ρ : ℝ,
    ∀ (k : ℕ) (G : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ), 1 ≤ k →
    G.IsWeightedHomogeneous (frame_index_degree g M) k →
    (∀ (σ : Der_100 g M ≃ Der_100 g M) (ζ : Der_100 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) → ∃ a : (upper_triangular_indices g → ℤ) → ℂ,
        (∀ T, a T ≠ 0 → admissible_fourier_index T ∧ ρ * k ≤ triangular_index_weight T) ∧
        ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
          HasSum (fun T : upper_triangular_indices g → ℤ => a T *
              exp (2 * Real.pi * I * (∑ p : upper_triangular_indices g, (T p : ℂ) * τ p.1.1 p.1.2) /
                (L : ℕ)))
            (aeval (Sum.elim (fun c => ζ c * theta_value_at_level M τ (σ c))
              (fun f => (∏ s, ζ (f s)) * derivation_divergence M τ (fun s => σ (f s)))) G)) →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → aeval (period_frame_coordinates M τ) G = 0

def continuous_polynomial_family_2 : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (Der_100 g M) ℂ),
    (∀ G ∈ s, G.IsHomogeneous k) →
    LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} =>
      eval (theta_value_at_level M τ.1) G.1) →
    (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

def continuous_polynomial_bound_5 : Prop :=
  theta_characteristic_inversion_formula → polynomial_coefficient_condition_22 → theta_characteristic_change_of_basis → polynomial_expansion_condition_1 →
    integral_symplectic_generators → siegel_transform_action_laws → symplectic_theta_transformation_law

def continuous_polynomial_hypothesis : Prop :=
  elimination_polynomial_continuity_condition → siegel_transform_action_laws → det_im_siegel_transform → mv_polynomial_degree_condition_6 →
    exists_siegel_transform_max_im_det → multivariate_polynomial_condition_70 → exponential_gaussian_polynomial_estimate → differential_chart_condition → lattice_differential_continuity_condition →
      period_frame_aeval_eq_zero

def continuous_polynomial_condition_implication : Prop := period_frame_aeval_eq_zero → theta_vanishing_of_fourier_support

def continuous_polynomial_lift : Prop :=
  exists_period_frame_fourier_expansion → card_admissible_fourier_indices_bound → period_frame_aeval_eq_zero → period_relation_integral_continuity_condition

def continuous_polynomial_extension : Prop :=
  exists_period_frame_fourier_expansion → card_admissible_fourier_indices_bound → theta_vanishing_of_fourier_support → continuous_polynomial_family_2

def continuous_polynomial_approximation : Prop := continuous_polynomial_family_2 → polynomial_relation_elimination_condition

theorem elimination_of_continuous_polynomials (hF : exists_period_frame_fourier_expansion) (hC : card_admissible_fourier_indices_bound)
    (hV : period_frame_aeval_eq_zero) (hN : continuous_polynomial_condition_implication) (hB : continuous_polynomial_extension)
    (h : continuous_polynomial_approximation) : polynomial_relation_elimination_condition :=
  h (hB hF hC (hN hV))

theorem integral_of_continuous_polynomials (hF : exists_period_frame_fourier_expansion) (hC : card_admissible_fourier_indices_bound)
    (hV : period_frame_aeval_eq_zero) (h : continuous_polynomial_lift) : period_relation_integral_continuity_condition :=
  h hF hC hV

def twisted_period_family {g M : ℕ} (σ : Der_100 g M ≃ Der_100 g M)
    (ζ : Der_100 g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Der_100 g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => ζ c * theta_value_at_level M τ (σ c))
    (fun f => (∏ s, ζ (f s)) * derivation_divergence M τ (fun s => σ (f s)))

def period_growth_condition_2 (g L : ℕ) (t : ℝ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∃ a : (upper_triangular_indices g → ℤ) → ℂ, (∀ T, a T ≠ 0 → admissible_fourier_index T ∧ t ≤ triangular_index_weight T) ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      HasSum (fun T : upper_triangular_indices g → ℤ => a T *
          exp (2 * Real.pi * I * (∑ p : upper_triangular_indices g, (T p : ℂ) * τ p.1.1 p.1.2) / L)) (F τ)

def weighted_period_norm {g : ℕ} (k : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : ℝ :=
  ‖F τ‖ * (τ.map Complex.im).det ^ ((k : ℝ) / 4)

def weighted_theta_eval_transformation : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∀ (σ : Der_100 g M ≃ Der_100 g M) (ζ : Der_100 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      ∃ (σ' : Der_100 g M ≃ Der_100 g M) (ζ' : Der_100 g M → ℂ),
        (∀ c, ζ' c ^ (8 * M ^ 2) = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
          ∃ h : ℂ, h ^ 2 = (period_matrix_action γ τ).det ∧
            ∀ (k : ℕ) (G : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ),
              G.IsWeightedHomogeneous (frame_index_degree g M) k →
              aeval (twisted_period_family σ ζ (siegel_transform γ τ)) G =
                h ^ k * aeval (twisted_period_family σ' ζ' τ) G

def continuous_evaluation_property_1 : Prop :=
  ∀ (g M : ℕ) (σ : Der_100 g M ≃ Der_100 g M) (ζ : Der_100 g M → ℂ)
    (G : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ),
    ContinuousOn (fun τ => aeval (twisted_period_family σ ζ τ) G) {τ | Siegel_1 τ}

def exists_weighted_siegel_norm_maximum : Prop :=
  ∀ (g : ℕ) (c a : ℝ) (ι : Type) [Finite ι] [Nonempty ι]
    (F : ι → Matrix (Fin g) (Fin g) ℂ → ℂ), 0 < c → 0 ≤ a →
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ∃ γ ∈ symplecticGroup (Fin g) ℤ, period_matrix_bound_2 c (siegel_transform γ τ)) →
    (∀ i, ContinuousOn (F i) {τ | Siegel_1 τ}) →
    (∀ γ ∈ symplecticGroup (Fin g) ℤ, ∀ i, ∃ j, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ‖F i (siegel_transform γ τ)‖ * ((siegel_transform γ τ).map Complex.im).det ^ a =
        ‖F j τ‖ * (τ.map Complex.im).det ^ a) →
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ →
      period_matrix_bound_2 c τ → R ≤ ∑ j, (τ j j).im → ‖F i τ‖ * (τ.map Complex.im).det ^ a ≤ ε) →
    ∃ i, ∃ τ₀ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ₀ ∧ period_matrix_bound_2 c τ₀ ∧
      ∀ j (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ →
        ‖F j τ‖ * (τ.map Complex.im).det ^ a ≤ ‖F i τ₀‖ * (τ₀.map Complex.im).det ^ a

def vanishing_at_weighted_period_norm_maximum : Prop :=
  ∀ (g L : ℕ) (c : ℝ), 0 < L → 0 < c → ∃ ρ₀ : ℝ, ∀ (k : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ₀ : Matrix (Fin g) (Fin g) ℂ), 1 ≤ k → period_growth_condition_2 g L (ρ₀ * k) F → Siegel_1 τ₀ →
    period_matrix_bound_2 c τ₀ →
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → weighted_period_norm k F τ ≤ weighted_period_norm k F τ₀) →
    F τ₀ = 0

def polynomial_radius_condition (g M L : ℕ) (ρ : ℝ) : Prop :=
  ∀ (k : ℕ) (G : MvPolynomial (Der_100 g M) ℂ), 1 ≤ k → G.IsHomogeneous k →
    (∀ (σ : Der_100 g M ≃ Der_100 g M) (ζ : Der_100 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      period_growth_condition_2 g L (ρ * k) (fun τ => eval (fun c => ζ c * theta_value_at_level M τ (σ c)) G)) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → eval (theta_value_at_level M τ) G = 0

def theta_decay_of_large_imaginary_trace : Prop :=
  ∀ g M L : ℕ, 2 ∣ M → 0 < M → 0 < L → ∀ ρ' : ℝ, polynomial_radius_condition g M L ρ' →
    ∃ ρ : ℝ, ∀ c : ℝ, 0 < c → ∀ (k : ℕ) (G : MvPolynomial (Der_100 (g + 1) M ⊕
      Frame (g + 1) M) ℂ), 1 ≤ k → G.IsWeightedHomogeneous (frame_index_degree (g + 1) M) k →
      (∀ (σ : Der_100 (g + 1) M ≃ Der_100 (g + 1) M)
        (ζ : Der_100 (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
        period_growth_condition_2 (g + 1) L (ρ * k) (fun τ => aeval (twisted_period_family σ ζ τ) G)) →
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (σ : Der_100 (g + 1) M ≃ Der_100 (g + 1) M)
        (ζ : Der_100 (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
        ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, Siegel_1 τ → period_matrix_bound_2 c τ →
          R ≤ ∑ j, (τ j j).im → weighted_period_norm k (fun τ => aeval (twisted_period_family σ ζ τ) G) τ ≤ ε

def continuous_polynomial_selection : Prop :=
  weighted_theta_eval_transformation → continuous_evaluation_property_1 → siegel_transform_action_laws → det_im_siegel_transform → multivariate_polynomial_condition_70 →
    exists_weighted_siegel_norm_maximum → vanishing_at_weighted_period_norm_maximum → theta_decay_of_large_imaginary_trace → period_frame_aeval_eq_zero

def continuity_bound_of_polynomial_continuity : Prop := elimination_polynomial_continuity_condition → weighted_theta_eval_transformation

def continuous_evaluation_of_continuous_derivative : Prop := derivation_divergence_regularity → complex_lattice_continuous_derivative_condition → continuous_evaluation_property_1

def continuous_polynomial_compatibility : Prop :=
  differential_chart_condition → lattice_differential_continuity_condition → exponential_gaussian_polynomial_estimate → theta_decay_of_large_imaginary_trace

theorem continuous_polynomial_matrix_criterion (blo_104 : elimination_polynomial_continuity_condition) (hG : derivation_divergence_regularity)
    (hP : complex_lattice_continuous_derivative_condition) (hA : siegel_transform_action_laws) (hI : det_im_siegel_transform)
    (hR : multivariate_polynomial_condition_70)
    (hM : exists_weighted_siegel_norm_maximum) (hL : vanishing_at_weighted_period_norm_maximum) (hS : differential_chart_condition)
    (hD : lattice_differential_continuity_condition) (h_loc_2838 : exponential_gaussian_polynomial_estimate) (h_le_1485 : continuity_bound_of_polynomial_continuity)
    (h_lt_1099 : continuous_evaluation_of_continuous_derivative) (hC : continuous_polynomial_compatibility) (h : continuous_polynomial_selection) :
    period_frame_aeval_eq_zero :=
  h (h_le_1485 blo_104) (h_lt_1099 hG hP) hA hI hR hM hL (hC hS hD h_loc_2838)

end w_arith.AbelianHeights_1
