module
public import P.ExistsEmbeddingTensorRetraction_M16399

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

def theta_mem_span_of_large_levels : Prop :=
  ∀ g : ℕ, ∃ N₀ : ℕ, ∀ a b : ℕ, N₀ ≤ a → N₀ ≤ b → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ F : (Fin g → ℂ) → ℂ, theta_transformation_law_2 (a + b) τ F → F ∈ intermediate_field_span a b τ

def polynomial_chart_condition_1 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (theta_relation_ideal g M),
      (∃ T : Finset (Der_100 g M), admissible_rank_indices M T ∧ eval x (rank_condition_polynomial_1 T) ≠ 0) →
        x ∈ derivation_coordinate_locus g M

def mv_polynomial_degree_condition_4 : Prop :=
  ∀ g M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∃ T : Finset (Der_100 g M), admissible_rank_indices M T ∧ eval (period_coordinate_value M τ) (rank_condition_polynomial_1 T) ≠ 0

def mv_polynomial_relation_condition_1 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∃ f : Frame g M, derivation_divergence M τ f ≠ 0

def siegel_transform_action_laws : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      IsUnit (period_matrix_action γ τ).det ∧ Siegel_1 (siegel_transform γ τ) ∧
        ∀ γ' ∈ symplecticGroup (Fin g) ℤ,
          siegel_transform (γ' * γ) τ = siegel_transform γ' (siegel_transform γ τ)

def mv_polynomial_degree_condition_6 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      let Y' := (U.map (Int.cast : ℤ → ℝ))ᵀ * Y * U.map (Int.cast : ℤ → ℝ)
      (∀ i j, i ≤ j → Y' i i ≤ Y' j j) ∧ (∀ i j, i < j → 2 * |Y' i j| ≤ Y' i i) ∧
        ∀ m : Fin g → ℝ, c * ∑ i, Y' i i * m i ^ 2 ≤ m ⬝ᵥ Y' *ᵥ m

def exists_siegel_transform_max_im_det : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, ∀ γ' ∈ symplecticGroup (Fin g) ℤ,
      ((siegel_transform γ' τ).map Complex.im).det ≤ ((siegel_transform γ τ).map Complex.im).det

def multivariate_polynomial_condition_70 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, period_matrix_bound_2 c (siegel_transform γ τ)

def polynomial_reduction_of_degree_and_repr : Prop :=
  siegel_transform_action_laws → mv_polynomial_degree_condition_6 → exists_siegel_transform_max_im_det → multivariate_polynomial_condition_70

def polynomial_elimination_condition_66 : Prop :=
  ∀ (g a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → Siegel_1 τ →
    ∀ u : Fin g → ℤ, theta_transformation_law_2 a τ (theta_lattice_summand_1 a τ u)

def mv_polynomial_filtration_condition : Prop :=
  ∀ (g a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → Siegel_1 τ →
    ∀ f : (Fin g → ℂ) → ℂ, theta_transformation_law_2 a τ f → f ∈ Submodule.span ℂ (Set.range (theta_lattice_summand_1 a τ))

def polynomial_specialization_condition_117 : Prop :=
  ∀ (g a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → 0 < b → Siegel_1 τ →
    ∀ (u v : Fin g → ℤ) (z : Fin g → ℂ),
      theta_lattice_summand_1 a τ u z * theta_lattice_summand_1 b τ v z =
        ∑' d : Fin g → ℤ, theta_lattice_term_1 a b τ u v d * theta_lattice_summand_1 (a + b) τ (u + v + (a : ℤ) • d) z

def shifted_gaussian_lattice_sum_tail_bound : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ K : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    period_matrix_bound_2 c τ → ∀ κ : ℝ, K ≤ κ → ∀ ρ : Fin g → ℝ, (∀ j, |ρ j| ≤ 1 / (2 * κ)) →
      Summable (fun d : Fin g → ℤ => Real.exp (-(Real.pi * κ *
        ((fun j => (d j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d j : ℝ) + ρ j)))) ∧
      2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, Real.exp (-(Real.pi * κ *
        ((fun j => (d.1 j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d.1 j : ℝ) + ρ j))) <
        Real.exp (-(Real.pi * κ * (ρ ⬝ᵥ τ.map Complex.im *ᵥ ρ)))

def theta_mem_span_of_large_levels_1 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ N₀ : ℕ, ∀ a b : ℕ, N₀ ≤ a → N₀ ≤ b →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → period_matrix_bound_2 c τ →
      ∀ F : (Fin g → ℂ) → ℂ, theta_transformation_law_2 (a + b) τ F → F ∈ intermediate_field_span a b τ

def polynomial_map_condition_1 : Prop :=
  polynomial_elimination_condition_66 → mv_polynomial_filtration_condition → polynomial_specialization_condition_117 → shifted_gaussian_lattice_sum_tail_bound → theta_mem_span_of_large_levels_1

def theta_transformation_law_iff_siegel_transform_1 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ), IsUnit A.det ∧
        ∀ a : ℕ, 0 < a → ∀ f : (Fin g → ℂ) → ℂ,
          theta_transformation_law_2 a (siegel_transform γ τ) f ↔
            theta_transformation_law_2 a τ (fun z => exp (a * q z) * f (A *ᵥ z + ε))

def polynomial_image_condition_2 : Prop :=
  siegel_transform_action_laws → multivariate_polynomial_condition_70 → theta_mem_span_of_large_levels_1 → theta_transformation_law_iff_siegel_transform_1 →
    theta_mem_span_of_large_levels

end w_arith.AbelianHeights_1
