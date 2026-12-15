import P.DerivationEmbeddingInvariance_M07527

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open Module
open scoped Classical

set_option linter.unusedVariables false

def witt_vector_matrix_independence_condition_1 : Prop := ∀ (k A V : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V],
  (∀ E E' : A →ₗ[k] V, linear_map_condition E → linear_map_condition E' → linear_map_condition (E + E') ∧ linear_map_condition (E - E')) ∧
  (∀ (W : Type) [AddCommGroup W] [Module k W] (E : A →ₗ[k] V) (E' : V →ₗ[k] W),
    linear_map_condition E ∨ linear_map_condition E' → linear_map_condition (E' ∘ₗ E)) ∧
  (∀ (E E' : End k A) (a : k), linear_map_condition E → linear_map_condition E' →
    endomorphism_trace (E + E') = endomorphism_trace E + endomorphism_trace E' ∧ endomorphism_trace (E - E') = endomorphism_trace E - endomorphism_trace E' ∧ endomorphism_trace (a • E) = a * endomorphism_trace E) ∧
  (∀ (u : A →ₗ[k] V) (v : V →ₗ[k] A), linear_map_condition u → endomorphism_trace (u ∘ₗ v) = endomorphism_trace (v ∘ₗ u)) ∧
  (∀ (r : ℕ) (q : Fin r → A) (m : Matrix (Fin r) (Fin r) k) (E : End k A), LinearIndependent k q →
    (∀ f, E f ∈ Submodule.span k (Set.range q)) → (∀ i, E (q i) = ∑ j, m i j • q j) → linear_map_condition E ∧ endomorphism_trace E = m.trace) ∧
  ∀ (I : Type) (s : Finset I) (E : End k (I →₀ k)), (∀ v, (E v).support ⊆ s) →
    linear_map_condition E ∧ endomorphism_trace E = ∑ x ∈ s, E (Finsupp.single x 1) x

def witt_vector_matrix_independence_condition : Prop := ∀ (k A V : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V]
  (p : A →ₗ[k] V) (s : V →ₗ[k] A) (T T' : End k A) (U U' : End k V), linear_section_condition p s →
    linear_map_condition (p ∘ₗ T - U ∘ₗ p) → linear_map_condition (p ∘ₗ T' - U' ∘ₗ p) →
    endomorphism_pairing p s (T * T' - T' * T) (U * U' - U' * U) = 0 ∧ linear_map_condition (p ∘ₗ (T * T' - T' * T) - (U * U' - U' * U) ∘ₗ p) ∧
    endomorphism_pairing p s (T + T') (U + U') = endomorphism_pairing p s T U + endomorphism_pairing p s T' U' ∧
    ∀ h_arg_1029, linear_map_condition (U - h_arg_1029) → endomorphism_pairing p s T h_arg_1029 = endomorphism_pairing p s T U + endomorphism_trace (U - h_arg_1029)

def matrix_independence_condition : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : DerivationEmbeddingInvariance k A B),
  (∀ β f, ∃ i, Y.G β i f) ∧ (∀ T T', Y.eval_sum_elim_eq_algebra_map_mul (T + T') = Y.eval_sum_elim_eq_algebra_map_mul T + Y.eval_sum_elim_eq_algebra_map_mul T') ∧
  ∀ (T : End k A) D N, Y.SupportedCountingFunction T D N →
    (∀ D' N', D ⊆ D' → N ≤ N' → Y.SupportedCountingFunction T D' N') ∧
    (∀ T', Y.SupportedCountingFunction T' D N → Y.SupportedCountingFunction (T * T' - T' * T) D (2 * N)) ∧
    (∀ β j lo hi f, Y.G β lo f → j + N < hi → Y.c β j (T f) = ∑ l ∈ Finset.Ico lo hi, Y.m T β j l * Y.c β l f) ∧
    ∀ f β (i : ℕ), (∀ f', Y.G β 0 f' → Y.c β (polynomial_family_relation_of_det_bound i) (T f') = 0) → Y.cont_diff_and_polynomial_of_linear_generators (T f) (β, i) = Y.eval_sum_elim_eq_algebra_map_mul T (Y.cont_diff_and_polynomial_of_linear_generators f) (β, i)

def elimination_derivative_condition : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : DerivationEmbeddingInvariance k A B) s
  (T T' : End k A) D N, linear_section_condition Y.cont_diff_and_polynomial_of_linear_generators s → Y.SupportedCountingFunction T D N → Y.SupportedCountingFunction T' D N →
    Y.local_component_lifting s (T + T') = Y.local_component_lifting s T + Y.local_component_lifting s T' ∧
    Y.local_component_lifting s (T * T' - T' * T) = ∑ β ∈ D, ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
      (Y.m T' β (polynomial_family_relation_of_det_bound j) l * Y.m T β l (polynomial_family_relation_of_det_bound j) - Y.m T β (polynomial_family_relation_of_det_bound j) l * Y.m T' β l (polynomial_family_relation_of_det_bound j))

def witt_vector_ring : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : DerivationEmbeddingInvariance k A B) s (n : ℤ)
  (T T' : End k A) α α', linear_section_condition Y.cont_diff_and_polynomial_of_linear_generators s → Y.TensorDensityOperator n T α → Y.TensorDensityOperator n T' α' →
    6 * Y.local_component_lifting s (T * T' - T' * T) = (integer_index_transform n : k) * automorphy_factor_action α α'

def dedekind_bound_1 : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : DerivationEmbeddingInvariance k A B) (n : ℤ) Non_101 Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A), Y.PoleBoundData n Non_101 Γ π D e q → ∃ s : (B × ℕ →₀ k) →ₗ[k] A,
    (∀ f, f - s (Y.cont_diff_and_polynomial_of_linear_generators f) ∈ Submodule.span k (Set.range q)) ∧
    (∀ v, ∀ y ∈ (v - Y.cont_diff_and_polynomial_of_linear_generators (s v)).support, y.1 ∈ Non_101 ∧ (y.2 : ℤ) < n) ∧
    (∀ x ∈ D, ∀ j, s (Finsupp.single (π x, j) 1) = e x j) ∧
    ∀ β ∈ Non_101, ∀ j : ℕ, (j : ℤ) + 1 < n → s (Finsupp.single (β, j) 1) = 0

def corrected_weight_identity : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : DerivationEmbeddingInvariance k A B) (n : ℤ) Non_101 Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A) (T : End k A) (α : B → ℤ → k) (N : ℕ) (τ : k),
  Y.PoleBoundData n Non_101 Γ π D e q → Y.TensorDensityOperator n T α →
  (∀ β i, i < (if β ∈ D.image π then 1 - (N : ℤ) else if β ∈ Non_101 then 1 else 0) → α β i = 0) →
  finite_expansion_condition (fun x i => Y.c (π x) i) T n (fun x => α (π x) 1) D N e q τ →
    ∃ s, linear_section_condition Y.cont_diff_and_polynomial_of_linear_generators s ∧ 2 * Y.local_component_lifting s T = 2 * τ - ((n * (n - 1) : ℤ) : k) * ∑ β ∈ Non_101, α β 1

def polynomial_direction_condition_2 : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : DerivationEmbeddingInvariance k A B) (n : ℤ) Non_101 Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A) (T T₀ T₁ T₂ : End k A) (α α₀ α₁ α₂ : B → ℤ → k) (N : ℕ) (τ : k),
  Y.PoleBoundData n Non_101 Γ π D e q → Y.TensorDensityOperator n T α → Y.TensorDensityOperator n T₀ α₀ → Y.TensorDensityOperator n T₁ α₁ → Y.TensorDensityOperator n T₂ α₂ →
  T + T = (T₀ * T₂ - T₂ * T₀) + (T * T₁ - T₁ * T) →
  (∀ β i, i < (if β ∈ D.image π then 1 - (N : ℤ) else if β ∈ Non_101 then 1 else 0) → α β i = 0) →
  finite_expansion_condition (fun x i => Y.c (π x) i) T n (fun x => α (π x) 1) D N e q τ →
    12 * τ = (integer_index_transform n : k) * (automorphy_factor_action α₀ α₂ + automorphy_factor_action α α₁) + ((6 * n * (n - 1) : ℤ) : k) * ∑ β ∈ Non_101, α β 1

def pos_def_congruence_reduction : Prop := ∀ (k : Type) [Field k] (d : Derivation ℤ k k) (r : ℕ) (g : Matrix (Fin r) (Fin r) k),
  g.det ≠ 0 → (g.map d * g⁻¹).trace = d g.det / g.det

def linear_map_closure_and_trace_laws : Prop := witt_vector_matrix_independence_condition_1
def endomorphism_pairing_of_trace_laws : Prop := witt_vector_matrix_independence_condition_1 → witt_vector_matrix_independence_condition
def independent_row_condition : Prop := matrix_independence_condition
def analytic_derivative_of_normal_level_subgroup : Prop := witt_vector_matrix_independence_condition_1 → witt_vector_matrix_independence_condition → matrix_independence_condition → elimination_derivative_condition
def independent_column_condition : Prop := matrix_independence_condition → elimination_derivative_condition → witt_vector_ring
def number_field_uniformity_1 : Prop := dedekind_bound_1
def corrected_weight_of_matrix_independence : Prop := witt_vector_matrix_independence_condition_1 → matrix_independence_condition → dedekind_bound_1 → corrected_weight_identity
def has_independent_columns : Prop := matrix_independence_condition → elimination_derivative_condition → witt_vector_ring → corrected_weight_identity → polynomial_direction_condition_2
def matrix_rank_criterion : Prop := pos_def_congruence_reduction

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
