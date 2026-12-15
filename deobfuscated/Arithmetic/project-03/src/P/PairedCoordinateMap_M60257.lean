module
public import P.PairedThetaEvaluation_M38560
public import P.SiegelTransformActionLaws_M48005

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g : ℕ}

def paired_coordinate_map (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) :
    Der_100 g M ⊕ Der_100 g M → ℂ :=
  paired_theta_evaluation M (upper_triangular_deformation τ w.1) w.2.1 w.2.2.1 w.2.2.2

def exists_bounded_integral_frame_at_point : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)), P.IsPrime →
    ∀ (h : MvPolynomial ι ℂ) (p : ι → ℂ), p ∈ zeroLocus ℂ P → eval p h ≠ 0 →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → Φ w₀ = p → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds p, zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
        ∃ (d : ℕ) (𝒢 : SeparatingPolynomialData_1 ι d), 𝒢.BoundedIntegralFrame P h ∧ eval (𝒢.exists_embedding_tensor_retraction p) 𝒢.scaled_ball_mean_le_integral ≠ 0

def polynomial_vanishing_condition_8 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel_1 τ → ∃ ε : ℝ, 0 < ε ∧
      (∀ t : upper_triangular_indices g → ℂ, ‖t‖ < ε → Siegel_1 (upper_triangular_deformation τ t)) ∧
      ContDiffOn ℂ 1 (paired_coordinate_map M τ) (Metric.ball 0 ε ×ˢ Set.univ) ∧
      Function.Injective (fderiv ℂ (paired_coordinate_map M τ) (0, z₀, 1, 1))

def polynomial_complexity_condition_11 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel_1 τ →
      (∃ c, the_102 M τ z₀ c ≠ 0) →
      ∀ U ∈ nhds ((0, z₀, 1, 1) : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ),
        ∃ O ∈ nhds (theta_coordinate_pair_1 M τ z₀),
          zeroLocus ℂ (rank_relation_ideal g M) ∩ O ⊆ paired_coordinate_map M τ '' U

def polynomial_relation_condition_17 : Prop :=
  mv_polynomial_relation_condition_1 → period_frame_nonvanishing_at_multiples → mv_polynomial_elimination_hypothesis → polynomial_vanishing_condition_8

def polynomial_height_hypothesis_2 : Prop :=
  mv_polynomial_degree_condition_4 → rank_relation_ideal_is_prime → polynomial_vanishing_condition_8 → polynomial_complexity_condition_11 →
    exists_bounded_integral_frame_at_point → exists_theta_separating_polynomial_data

end w_arith.AbelianHeights_1
