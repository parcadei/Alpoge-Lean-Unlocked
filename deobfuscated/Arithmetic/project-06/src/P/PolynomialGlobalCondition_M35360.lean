import P.FiniteIndexCondition_M37060
import P.AnalyticLocalSection_M93063
import P.ProjectiveImageCriterion_M60333
import P.ExplicitInequalities_M68327

noncomputable section
namespace w_arith.IndependentTriple
open Ari_102 MvPolynomial NumberField Height Module AbcStatement_1 V V.ArithmeticReduction
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)

def number_field_polynomial_constraint : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ),
  finrank ℚ F = d → 0 < A → (Function.support n).Finite →
  (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ ht (u : F) ≤ C * (1 + ∑ᶠ w, n w + Real.log |(discr F : ℝ)|) ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A
def polynomial_global_condition : Prop := embedding_approximation → finite_place_eq_norm_zpow_of_ne_zero → number_field_polynomial_constraint

def global_arithmetic_polynomial_condition : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B)
  (l D c W A : ℕ), 0 < A → ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B), finrank ℚ F = d → (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → AdmissiblePolynomialFamily Φ B s) (b' : FinitePlace F → AdmissiblePolynomialFamily Φ B s),
      (∀ j, ht (u j : F) ≤ C * (1 + ∑ f, logHeight₁ (v f) + Real.log |(discr F : ℝ)|)) ∧
      (∀ w, (a' w).BoundedAdjointLattice l c W A ∧ ∀ i, w ((a' w).tower_1 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).BoundedAdjointLattice l c W A ∧ ∀ i, w ((b' w).tower_1 𝓜 v u i) ≤ 1) ∧
      l * adelic_height (fun β => (v (𝓜.normalized_coordinate_ratio β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + 1) ≤
        place_selection_height (fun κ : AdmissiblePolynomialFamily Φ B s => κ.local_exponent_sum_sub_correction 𝓜 l D v u) a' b'
def number_field_polynomial_condition_78 : Prop :=
  etale_chart_absolute_value_condition → finite_place_eq_norm_zpow_of_ne_zero → number_field_polynomial_constraint → absolute_value_condition_44 → nat_cast_and_inv_height_le_log → global_arithmetic_polynomial_condition

def global_number_field_evaluation_condition : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    projective_ideal_condition 𝓜 I → projective_ideal_condition_1 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e M : ℕ,
    ∀ (𝒞 : Set (AdmissiblePolynomialFamily Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite → framed_exponent_bounds_1 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → AdmissiblePolynomialFamily Φ B s) (b : FinitePlace F → AdmissiblePolynomialFamily Φ B s),
          1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C' * J → graded_configuration_bound I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → eval_nested_mv_polynomial c t 𝓜.dl ≠ 0 → eval_polynomial_mv_polynomial c t ϑ 𝓜.W = 0 →
          (∀ f, eval_nested_mv_polynomial c t 𝓜.dl * v f = eval_polynomial_mv_polynomial c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower_1 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower_1 𝓜 v u i) ≤ 1) →
          d * J + M * Real.log |(discr F : ℝ)| ≤ place_selection_height (fun κ : AdmissiblePolynomialFamily Φ B s => κ.local_exponent_sum_sub_correction 𝓜 l D v u) a b →
          bounded_field_coordinates e (r * J) t
def arithmetic_polynomial_bound_51 : Prop :=
  local_taylor_congruence.exists_filtered_scaled_etale_chart → nested_polynomial_ratio_representation → etale_chart_absolute_value_condition → (number_field_goodness_criterion fun _ _ _ => True) → global_number_field_evaluation_condition

def global_arithmetic_degree_condition : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → projective_ideal_condition 𝓜 I → projective_ideal_condition_1 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e M : ℕ, ∀ d : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 ≤ ρ * J →
          graded_configuration_bound I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          eval_nested_mv_polynomial c t 𝓜.dl ≠ 0 → eval_polynomial_mv_polynomial c t ϑ 𝓜.W = 0 → (∀ f, eval_nested_mv_polynomial c t 𝓜.dl * v f = eval_polynomial_mv_polynomial c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J + M * Real.log |(discr F : ℝ)| ≤
            adelic_height (fun β => (v (𝓜.normalized_coordinate_ratio β))⁻¹) (fun β i => v (𝓜.fr β i)) a b → bounded_field_coordinates e (r * J) t
def number_field_coefficient_condition_6 : Prop :=
  framed_exponent_bounds_of_projective_ideal → global_number_field_evaluation_condition → number_field_absolute_value_condition_76 → global_arithmetic_polynomial_condition → has_negligible_height.height_approximation_condition_1 → global_arithmetic_degree_condition

def global_arithmetic_coefficient_condition : Prop := ∀ (X : FieldWithFinitelyGeneratedSubfield), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, der_108 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e M : ℕ,
      ∀ d : ℕ, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (z : FieldValuedPoint X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J + M * Real.log |(discr F : ℝ)| ≤
            adelic_height (fun β => z.val (der_108 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          bounded_field_coordinates e (c * J) fun i => z.val (X.T i)
def polynomial_height_hypothesis : Prop := ParametricPolynomialPresentation.exponent_growth_condition → global_arithmetic_degree_condition → global_arithmetic_coefficient_condition

def global_arithmetic_polynomial_condition_1 : Prop := ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.der_117 (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ (G : Finset P.K) (M : ℕ), ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : FieldValuedPoint P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        adelic_height (fun β => z.val (P.der_117 (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + M * Real.log |(discr F : ℝ)| + C
def arithmetic_evaluation_condition_1 : Prop := number_field_arithmetic_condition_7 → InjectiveCommutingContraction → global_arithmetic_coefficient_condition → global_arithmetic_polynomial_condition_1

def number_field_degree_bound_17 : Prop := global_arithmetic_polynomial_condition_1 → finite_index_condition_47
def arithmetic_polynomial_system_condition_2 : Prop := witt_homogeneous_certificate.system_height_le_adelic_and_fiber_bound → global_arithmetic_polynomial_condition_1 →
  ∃ (e B : ℕ → ℕ) (C : ℕ → ℕ → ℕ), witt_homogeneous_certificate.uniform_place_evaluation_bound True Set.univ e (fun n _ => B n) C

end w_arith.IndependentTriple
