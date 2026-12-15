import P.CompactChartDensityGluing_M89898

noncomputable section

namespace w_arith.ValuedFieldExtensions_5

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 valued_extension_condition
open scoped Classical

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k) (N : ℕ)

def frame_place_condition (Q : Place_1 k K) : Prop := Q.finrank_le_sum_local_contributions 0 X.x ∧ ∃ (i j : Fin s) (l : ℕ), l ≤ N ∧ Q.val X.x = b i + l * (b j - b i)

def weighted_coordinate_height (w : ℕ) (f : Fin r → K) : ℝ := ⨆ Q : {Q : Fin r → Place_1 k K // ∀ j, frame_place_condition X b N (Q j)}, frame_local_height v X b w f Q.1

end

def ConePolynomialSystem {K : Type} [Field K] [Algebra base_field K] (X : Frame base_field K) {s : ℕ} (b : Fin s → base_field) (g N : ℕ) (V : ℝ) :
    Prop := ∃ (f : Fin g → K) (Z : Finset base_field), LinearIndependent base_field f ∧ Submodule.span base_field (.range f) = X.R 1 0 ∧
  number_field_descent fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, GeneratedFunctionAlgebra E a) →
    finrank ℚ E * V ≤ T.lie_word_functional_of_graph_condition fun v => -Real.log (weighted_coordinate_height v X b N 1 f)

def approximation_bound_of_polynomial_direction : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F base_field] [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K] (C : GaloisEquivariantPlaneData F K n), prime_matrix_condition_of_siegel_geometry base_field K = g →
    ∃ (X : Frame base_field K) (s : ℕ) (b : Fin s → base_field) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      projective_point_field_condition C g n₀ n₁ N₀ X b e A₀ ∧ ConePolynomialSystem X b g ((N₀ + 1) ^ 2) V ∧
      ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → base_field), polynomial_direction_condition_1 p b u → ∀ ε > 0,
        approximation_condition g n₀ n₁ N₀ m X b e u ε (V + ε * (C.H + 1) + A m s n' p ε)

def polynomial_height_condition_9 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ (d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A : ℝ,
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F base_field] [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K]
    (C : GaloisEquivariantPlaneData F K n), finrank ℚ F ≤ d → prime_matrix_condition_of_siegel_geometry base_field K = g → ∃ (Y : Frame base_field K) (s : ℕ) (b : Fin s → base_field) (V : ℝ),
      MarkedNodePair C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ ConePolynomialSystem Y b g ((N₀ + 1) ^ 2) V ∧ number_field_descent fun E _ _ _ =>
        ∀ (X : Frame base_field K) (R : FinitePlace F →₀ ℕ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E → C.cartier_image_condition F X.x → (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, finite_place_condition_at_indices C X g l ν ∧ 3 * ν ≤ R l) →
          LinearIndependent base_field f → Submodule.span base_field (.range f) = X.R m 0 → LocalBasisConditions C X m f γ γ' →
            compact_chart_density_gluing γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * sum_sq_norm_inner_matrix_mul_vec_eq l) + (2 * g - 2 + ε) * algebraic_dependence_over_tower F) / finrank ℚ F + ε * C.H) + A)

end w_arith.ValuedFieldExtensions_5
