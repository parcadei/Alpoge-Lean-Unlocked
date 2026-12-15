import P.PrimePolynomialReduction_M47801

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index aeval_sum_eq_zero_iff augmented_variable packing_parameter_bound_1 exists_integral_lift_of_integer trace_projected_ad_mul_ad diagonal_homeomorph level_operator_weight augmented_variable_weight transform_filtered_polynomial augmented_weights weighted_polynomial_atlas_transform augmented_variable_hom weighted_polynomial_submodule polynomial_relation_existence_condition mv_polynomial_presentation_condition integer_specialization_conversion_condition matrix_transform_condition_1 IsRelativeDerivation_1
  triple_packing_mul_cube augmented_witt_coordinate augmented_witt_coordinates exists_nonzero_integer_specialization constant_atlas_hypotheses)

section
variable (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ)
def lift_witt_polynomials (ρ : κ → MvPolynomial ι (witt_vector_ring p)) : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) :=
  fun i => eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ i)
def indexed_padic_atlas (u : ℕ → ι) (g : ℕ → ℕ) : ℕ → Unit → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n :=
  fun j _ => disjoint_average_norm_dist_bounds p _ _ (X (u j)) ^ g j
end

def polynomial_family_weighted_degree_condition {ι κ : Type} (n k : ℕ) (τ : ι → ℝ) {R : Type} [CommSemiring R] (ρ : κ → MvPolynomial ι R) (E : κ → ℕ) : Prop :=
  ∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (exists_integral_lift_of_integer n k τ) a ≤ E i) ∧ E i ≤ (n + 1) * k ^ 3

def weighted_polynomial_hypothesis_1 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_ring p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    polynomial_family_weighted_degree_condition n k τ ρ E →
  ∀ i < s, ∀ P ∈ ConstantTuple_1.witt_coordinate_submodule_1 p n k (lift_witt_polynomials p n ρ) τ γ (indexed_padic_atlas p n u g) i,
    augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (augmented_weights n k τ) (IsRelativeDerivation_1 n k γ i) ∧
    weighted_polynomial_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (IsRelativeDerivation_1 n k γ i) (augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P) ∈
      null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (trace_projected_ad_mul_ad k) (lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u)) (augmented_variable_weight_1 n k τ u) (transform_filtered_polynomial k γ)
        (indexed_padic_atlas p n (block_coordinate_index_1 s) g) (i + 1)

def is_polynomial_identity : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (exists_integral_lift_of_integer n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (WittVector.map (augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ).toRingHom (lift_witt_polynomials p n ρ i)).coeff j =
    (augmented_witt_coordinate (ι := ι) (φ := Unit) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (E i) *
      eval₂ (WittVector.map C) (augmented_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) n) (weighted_homogenization (s := s) (exists_integral_lift_of_integer n k τ) (E i) (ρ i))).coeff j ∧
  exists_nonzero_integer_specialization (PrimeLocalAnalysis.padic_matrix_set_transform p) n hn ((lift_witt_polynomials p n (relativeLogHeight_1 (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
    (eval₂ (WittVector.map C) (augmented_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) n) (weighted_homogenization (s := s) (exists_integral_lift_of_integer n k τ) (E i) (ρ i))).coeff j

def has_polynomial_representation : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (exists_integral_lift_of_integer n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (lift_witt_polynomials p n (relativeLogHeight_1 (s := s) n k τ E ρ u) (Sum.inl i)).coeff j ∈ weighted_polynomial_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (E i * p ^ j)

def weighted_polynomial_bound_2 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → polynomial_family_weighted_degree_condition n k τ ρ E →
  ∀ c ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (lift_witt_polynomials p n ρ), ∀ A ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k,
    augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (c * A) ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (augmented_weights n k τ) (triple_packing_mul_cube n k) ∧
    weighted_polynomial_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (triple_packing_mul_cube n k) (augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (c * A)) ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (trace_projected_ad_mul_ad k) (lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u)) * weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (2 * (triple_packing_mul_cube n k : ℝ))

def weighted_polynomial_reduction_2 : Prop := polynomial_relation_existence_condition → mv_polynomial_presentation_condition → integer_specialization_conversion_condition → matrix_transform_condition_1 → is_polynomial_identity → has_polynomial_representation → weighted_polynomial_bound_2

def is_polynomial_composition : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, g j ≤ k → ∀ A ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k,
    augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (indexed_padic_atlas p n u g j () * A) ∈
      weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (augmented_weights n k τ) (triple_packing_mul_cube n k) ∧
    weighted_polynomial_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (triple_packing_mul_cube n k) (augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (indexed_padic_atlas p n u g j () * A)) ∈
      (Submodule.span _ {indexed_padic_atlas p n (block_coordinate_index_1 (ι := ι) s) g j ()} ⊔
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (trace_projected_ad_mul_ad k) (lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u))) * weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (2 * (triple_packing_mul_cube n k : ℝ))

def polynomial_depth_condition : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), 1 ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (E : κ → ℕ) (j : Fin s),
  ((lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (trace_projected_ad_mul_ad k) (lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u)) ∧
  ∀ a G : ℕ, ∃ α β γ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : augmented_variable_index ι Unit s => n),
    α ∈ weight_filtration_1 p _ _ 1 (2 * (a + G)) ∧ β ∈ weight_filtration_1 p _ _ 1 (2 * (a + G)) ∧ γ ∈ weight_filtration_1 p _ _ 1 (2 * (a + G)) ∧
    1 = constant_atlas_hypotheses p _ n hn ^ a * α + disjoint_average_norm_dist_bounds p _ _ (X (augmented_variable j () 0)) ^ G * β +
      ((lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) * γ

def packing_parameter_and_degree_bounds : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
  (∀ l, (exists_integral_lift_of_integer n k τ l : ℝ) ≤ packing_parameter_bound_1 n k * τ l + 1 ∧ exists_integral_lift_of_integer n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, (packing_parameter_bound_1 n k : ℝ) * γ i + n * k ≤ IsRelativeDerivation_1 n k γ i ∧ n * k + IsRelativeDerivation_1 n k γ i ≤ triple_packing_mul_cube n k ∧ level_operator_weight n k * IsRelativeDerivation_1 n k γ i ≤ transform_filtered_polynomial k γ i) ∧
  4 * triple_packing_mul_cube n k + 2 * k ≤ trace_projected_ad_mul_ad k

def weighted_polynomial_comparison : Prop := polynomial_relation_existence_condition → mv_polynomial_presentation_condition → weighted_polynomial_bound_2 → is_polynomial_composition → polynomial_depth_condition → packing_parameter_and_degree_bounds → weighted_polynomial_hypothesis_1

def polynomial_witness_of_weight_and_ring : Prop := weighted_polynomial_hypothesis_1 → polynomial_ring_hypothesis → polynomial_witness_condition

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
