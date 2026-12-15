import P.Kappa30_M50334
import P.SelfPairingEqOneOfNotIsomorphic_M09344

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField

def uniform_transform_bound_1 (complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (h_loc_6440 : InfinitePlace F → Fin q) (arithmetic_parameter_bound_3 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) →
    (∀ w i b, w (matrix_row_evaluation B (h_loc_6440 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (matrix_row_evaluation B (arithmetic_parameter_bound_3 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finite_place_weight_sum T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (complex_transform_condition N q d t u : ℝ) * packing_matrix_height B ≤ J →
    (packing_count_1 N q t : ℝ) * Real.log (finite_place_finset_weight T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight_1 ξ ≤
        J / ((u : ℝ) + 1)

def uniform_transform_bound (complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (h_loc_6440 : InfinitePlace F → Fin q) (arithmetic_parameter_bound_3 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, matrix_row_evaluation B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    finite_place_family_weight T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (matrix_row_evaluation B (h_loc_6440 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (matrix_row_evaluation B (arithmetic_parameter_bound_3 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finite_place_weight_sum T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (complex_transform_condition N q d t u : ℝ) * packing_matrix_height B ≤ J →
    (packing_count_1 N q t : ℝ) * Real.log (finite_place_finset_weight T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight_1 ξ ≤
        J / ((u : ℝ) + 1)

def number_field_independence_condition : Prop := ∀ complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, uniform_transform_bound complex_transform_condition → uniform_transform_bound_1 (kappa30_1 complex_transform_condition)

def chart_complexity_bound (complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  transformed_degree_bound_1 complex_transform_condition N q d t u + packing_count_1 N q (2 * t + 1)

def linear_independence_condition_12 : Prop := ∀ complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, uniform_transform_bound_1 complex_transform_condition → complex_transform_bound_condition (chart_complexity_bound complex_transform_condition)

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
