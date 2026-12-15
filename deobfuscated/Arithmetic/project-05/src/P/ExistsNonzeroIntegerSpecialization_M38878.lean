import P.AdjointRelationOfComparison_M33215

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
def augmented_weight_submodule (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) :=
  restrictSupport K {a | weighted_monomial_index p n k τ a ≤ N}
def weighted_polynomial_submodule (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) :=
  restrictSupport K {a | weighted_monomial_index p n k τ a = N}
open Classical in
def exists_nonzero_integer_specialization (n : ℕ) (hn : 0 < n) : Pol_101 K (fun _ : augmented_variable_index ι φ s => n) →ₐ[K] Pol_101 K (fun _ : augmented_variable_index ι φ s => n) :=
  aeval fun v => if v = adjoint_relation_of_comparison n hn then 1 else X v
def algebraic_independent_rat : augmented_variable_index ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
def constant_atlas_hypotheses (n : ℕ) (hn : 0 < n) : Pol_101 K (fun _ : augmented_variable_index ι φ s => n) := X (adjoint_relation_of_comparison n hn) ^ p ^ (n - 1)
def augmented_witt_coordinates (n : ℕ) : WittCoordinateLift p (augmented_variable_index ι φ s) (Pol_101 K (fun _ : augmented_variable_index ι φ s => n))
  | Sum.inr (Sum.inl u) => 1 + augmented_witt_vector p K n
  | l => exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K l
end

def triple_packing_mul_cube (n k : ℕ) : ℕ := 3 * packing_parameter_bound_1 n k * k ^ 3

def polynomial_relation_existence_condition : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (N N' : ℕ) (F G : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)),
  (F ∈ augmented_weight_submodule p K n k τ N → G ∈ augmented_weight_submodule p K n k τ N' → weighted_atlas_transform p K n k hn τ (N + N') (F * G) = weighted_atlas_transform p K n k hn τ N F * weighted_atlas_transform p K n k hn τ N' G) ∧
  weighted_atlas_transform (ι := ι) (φ := φ) (s := s) p K n k hn τ N' 1 = X (adjoint_relation_of_comparison n hn) ^ N' ∧
  weighted_atlas_transform p K n k hn τ N (F + G) = weighted_atlas_transform p K n k hn τ N F + weighted_atlas_transform p K n k hn τ N G ∧
  (∀ c : K, weighted_atlas_transform p K n k hn τ N (c • F) = c • weighted_atlas_transform p K n k hn τ N F) ∧
  (F ∈ augmented_weight_submodule p K n k τ N → weighted_atlas_transform p K n k hn τ N F ∈ weighted_polynomial_submodule p K n k τ N) ∧
  (∀ d : ℝ, F ∈ weight_filtration_1 p _ K 1 d → weighted_atlas_transform p K n k hn τ N F ∈ weight_filtration_1 p _ K 1 (d + N / (p : ℝ) ^ (n - 1))) ∧
  (∀ d : ℝ, F ∈ weight_filtration_1 p _ K (algebraic_independent_rat (ι := ι) (φ := φ) (s := s)) d → weighted_atlas_transform p K n k hn τ N F ∈ weight_filtration_1 p _ K algebraic_independent_rat d) ∧
  (∀ E : ℕ, F ∈ weight_filtration_1 p _ K (augmented_weights n k τ) E ↔ F ∈ augmented_weight_submodule p K n k τ (p ^ (n - 1) * E)) ∧
  (G ∈ weighted_polynomial_submodule p K n k τ N → weighted_atlas_transform p K n k hn τ N (exists_nonzero_integer_specialization K n hn G) = G)

def mv_polynomial_presentation_condition : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (P : Pol_101 K (fun _ : ι => n)),
  augmented_variable_hom (s := s) (φ := φ) p K n k τ P ∈ restrictSupport K {a | a (adjoint_relation_of_comparison n hn) = 0} ∧
  augmented_variable_hom (s := s) (φ := φ) p K n k τ P ∈ weight_filtration_1 p _ K algebraic_independent_rat 0 ∧
  (∀ d e : ℝ, P ∈ weight_filtration_1 p _ K 1 d → P ∈ weight_filtration_1 p _ K (fun l => (exists_integral_lift_of_integer n k τ l : ℝ)) e →
    augmented_variable_hom (s := s) (φ := φ) p K n k τ P ∈ weight_filtration_1 p _ K (augmented_weights n k τ) (e + (n - 1) * d) ∧
    augmented_variable_hom (s := s) (φ := φ) p K n k τ P ∈ weight_filtration_1 p _ K 1 (n * d)) ∧
  ∀ U : MvPolynomial ι ℤ, augmented_variable_hom (s := s) (φ := φ) p K n k τ (disjoint_average_norm_dist_bounds p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
    disjoint_average_norm_dist_bounds p _ K (MvPolynomial.map (Int.castRingHom K) (rename (Sum.inl : ι → augmented_variable_index ι φ s) U))

def augmented_witt_lift_coeff_eval : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : κ), ∀ j < n,
  (WittVector.map (augmented_variable_hom (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ).toRingHom (padic_polynomial_atlas_3 p n ρ i)).coeff j =
    (augmented_witt_coordinate p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (weighted_degree (exists_integral_lift_of_integer n k τ) (ρ i)) *
      aeval (augmented_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) n) (hom (s := s) (exists_integral_lift_of_integer n k τ) (weighted_degree (exists_integral_lift_of_integer n k τ) (ρ i)) (ρ i))).coeff j ∧
  exists_nonzero_integer_specialization (PrimeLocalAnalysis.padic_matrix_set_transform p) n hn ((augmented_witt_lift (s := s) p n k τ ρ u (Sum.inl i)).coeff j) =
    (aeval (augmented_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) n) (hom (s := s) (exists_integral_lift_of_integer n k τ) (weighted_degree (exists_integral_lift_of_integer n k τ) (ρ i)) (ρ i))).coeff j

def augmented_witt_lift_coeff_mem_weighted_submodule : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : κ), ∀ j < n,
  (augmented_witt_lift (s := s) p n k τ ρ u (Sum.inl i)).coeff j ∈ weighted_polynomial_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (weighted_degree (exists_integral_lift_of_integer n k τ) (ρ i) * p ^ j)

def augmented_witt_filtered_product_membership : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ c ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (padic_polynomial_atlas_3 p n ρ), ∀ A ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k,
    augmented_variable_hom (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (c * A) ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (augmented_weights n k τ) (triple_packing_mul_cube n k) ∧
    weighted_polynomial_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (triple_packing_mul_cube n k) (augmented_variable_hom (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (c * A)) ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (trace_projected_ad_mul_ad k) (augmented_witt_lift (s := s) p n k τ ρ u) * weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (2 * (triple_packing_mul_cube n k : ℝ))

def integer_specialization_conversion_condition : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (transfer_of_algebraic_independent_images : ℕ), ∀ j < n,
  (augmented_witt_coordinate (ι := ι) (φ := φ) (s := s) p K n transfer_of_algebraic_independent_images).coeff j ∈ augmented_weight_submodule p K n k τ ((n - 1) * p ^ j) ⊓
    restrictSupport K {a : Mat_100 (fun _ : augmented_variable_index ι φ s => n) | ∀ v, a v ≠ 0 → v.1.1 = aeval_sum_eq_zero_iff ∧ 0 < v.1.2}

def matrix_transform_condition_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℕ), ∀ a ∈ (WittVector.wittMul p j).support, ∀ b : Fin 2,
  (∑ i ∈ Finset.range (j + 1), a (b, i) * p ^ i = p ^ j) ∧ ∀ i, j < i → a (b, i) = 0

def algebraic_dependence_condition_1 : Prop := polynomial_relation_existence_condition → mv_polynomial_presentation_condition → integer_specialization_conversion_condition → matrix_transform_condition_1 → augmented_witt_lift_coeff_eval → augmented_witt_lift_coeff_mem_weighted_submodule → augmented_witt_filtered_product_membership

def number_field_valuation_condition_174 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (p : ℕ) [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, ∀ f, (u j f).totalDegree ≤ k → g j f ≤ k → ∀ A ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k,
    augmented_variable_hom (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (padic_polynomial_transform_1 p n u g j f * A) ∈
      weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (augmented_weights n k τ) (triple_packing_mul_cube n k) ∧
    weighted_polynomial_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (triple_packing_mul_cube n k) (augmented_variable_hom (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (padic_polynomial_transform_1 p n u g j f * A)) ∈
      (Submodule.span _ {augmented_relation (s := s) p n g j f} ⊔ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (trace_projected_ad_mul_ad k) (augmented_witt_lift (s := s) p n k τ ρ u)) *
        weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (2 * (triple_packing_mul_cube n k : ℝ))

def augmented_witt_coefficient_decomposition : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (j : Fin s) (f : φ)
  (a G : ℕ), ∃ α β γ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : augmented_variable_index ι φ s => n),
    α ∈ weight_filtration_1 p _ _ 1 (2 * (a + G)) ∧ β ∈ weight_filtration_1 p _ _ 1 (2 * (a + G)) ∧ γ ∈ weight_filtration_1 p _ _ 1 (2 * (a + G)) ∧
    1 = constant_atlas_hypotheses p _ n hn ^ a * α + disjoint_average_norm_dist_bounds p _ _ (X (augmented_variable j f 0)) ^ G * β +
      ((augmented_witt_lift (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) * γ

def augmented_witt_lift_coeff_membership : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), 0 < n → 1 ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : base_or_paired_fiber_index κ φ s),
  ((augmented_witt_lift (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (MvPolynomial.map (Int.castRingHom _) (augmented_polynomial_family n k τ ρ u i)) ∧
    ((augmented_witt_lift (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (trace_projected_ad_mul_ad k) (augmented_witt_lift (s := s) p n k τ ρ u)

def height_bound_of_extension : Prop := polynomial_relation_existence_condition → mv_polynomial_presentation_condition → augmented_witt_lift_coeff_membership → number_field_valuation_condition_174

def filtered_transform_degree_constraints : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card φ ≤ k → 0 < n → n ≤ k →
  ∀ (integral_transform_congruence : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), 0 < J → ConstantTuple_1.packing_polynomial_bounds s k integral_transform_congruence J z ρ u g τ γ →
  (∀ l, 0 ≤ τ l ∧ (exists_integral_lift_of_integer n k τ l : ℝ) ≤ packing_parameter_bound_1 n k * τ l + 1 ∧ exists_integral_lift_of_integer n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, 0 ≤ γ i ∧ γ i ≤ (k : ℝ) ^ 2 / 4 ∧ (packing_parameter_bound_1 n k : ℝ) * γ i + n * k ≤ IsRelativeDerivation_1 n k γ i ∧
    n * k + IsRelativeDerivation_1 n k γ i ≤ triple_packing_mul_cube n k ∧ level_operator_weight n k * IsRelativeDerivation_1 n k γ i ≤ transform_filtered_polynomial k γ i) ∧
  4 * triple_packing_mul_cube n k + 2 * k ≤ trace_projected_ad_mul_ad k

def specialization_polynomial_degree_condition : Prop := polynomial_relation_existence_condition → mv_polynomial_presentation_condition → augmented_witt_filtered_product_membership → number_field_valuation_condition_174 → augmented_witt_coefficient_decomposition → augmented_witt_lift_coeff_membership → filtered_transform_degree_constraints → augmented_witt_lift_evaluation_condition

end w_arith.E.finsupp_integer_weight_compatibility
