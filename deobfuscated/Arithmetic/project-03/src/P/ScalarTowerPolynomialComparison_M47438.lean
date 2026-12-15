import P.TripleSubOneMulEqZero_M98518

noncomputable section
namespace w_arith.D
open Polynomial Ari_102.Pri_101.PolynomialElimination_2

def three_to_five_index : Fin 3 → Fin 5 := ![0, 1, 2]

def scalar_tower_polynomial_comparison (l : Fin 5) (j : Fin 2) : RelationTerm not_independent_of_single_generator := ⟨(l, (j : ℕ)), j.isLt⟩

def block_polynomial_hom (K : Type) [CommRing K] : block_matrix_data K →ₐ[K] Pol_101 K not_independent_of_single_generator := MvPolynomial.rename fun v => scalar_tower_polynomial_comparison (three_to_five_index v.1) v.2

def witt_coordinate_array {p : ℕ} {K : Type} (ζ : Fin 5 → WittVector p K) : Fin 3 × Fin 2 → K := fun v => (ζ (three_to_five_index v.1)).coeff v.2

def witt_coordinate_pair_2 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) : Fin 2 → WittVector p (Pol_101 K not_independent_of_single_generator) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (exists_universal_support_polynomial p not_independent_of_single_generator K) (lie_representation_of_adjoint_generation G m0 q)

def witt_polynomial_component (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (i : ℕ) :
    block_matrix_data K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_sub_one_mul_eq_zero p K) (to_trivariate_polynomial G)).coeff i

def polynomial_identity_condition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ)
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) (ζ : Fin 5 → WittVector p K),
    WeightedMonicPolynomial a N G →
    (to_trivariate_polynomial G).IsWeightedHomogeneous (analytic_tensor_entry a) (a * N) ∧
    MvPolynomial.map witt_constant_coeff_1 (to_trivariate_polynomial G) = to_trivariate_polynomial (G.map (MvPolynomial.map witt_constant_coeff_1)) ∧
    (∀ i < 2, block_polynomial_hom K (witt_polynomial_component p K G i) = (witt_coordinate_pair_2 p K G m0 0).coeff i) ∧
    (witt_coordinate_pair_2 p K G m0 1).coeff 0 = MvPolynomial.C (witt_constant_coeff_1 m0) -
      (MvPolynomial.X (scalar_tower_polynomial_comparison 3 0) * MvPolynomial.X (scalar_tower_polynomial_comparison 0 0) + MvPolynomial.X (scalar_tower_polynomial_comparison 4 0) * MvPolynomial.X (scalar_tower_polynomial_comparison 2 0)) ∧
    (∀ P : block_matrix_data K, ev K not_independent_of_single_generator ζ (block_polynomial_hom K P) = MvPolynomial.eval (witt_coordinate_array ζ) P) ∧
    (MvPolynomial.eval ζ (lie_representation_of_adjoint_generation G m0 0) = 0 → ∀ i < 2, MvPolynomial.eval (witt_coordinate_array ζ) (witt_polynomial_component p K G i) = 0) ∧
    (1 ≤ a → ∀ (e : ℕ) (P : block_matrix_data K), P.IsWeightedHomogeneous (exponent_table a p) e →
      block_polynomial_hom K P ∈ weight_filtration_1 p not_independent_of_single_generator K (wt a) ((e : ℝ) / p) ∧ block_polynomial_hom K P ∈ weight_filtration_1 p not_independent_of_single_generator K 1 ((e : ℝ) / p)) ∧
    disjoint_average_norm_dist_bounds p not_independent_of_single_generator K (MvPolynomial.X 0) = block_polynomial_hom K (MvPolynomial.X (0, 0)) ^ p

def scalar_tower_polynomial_relation_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ)
    (chart_arithmetic_condition : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) (b : K[X][X])
    (ξ : Fin 3 × Fin 2 → K), Lift p K a N chart_arithmetic_condition C0 → (to_trivariate_polynomial chart_arithmetic_condition).IsWeightedHomogeneous (analytic_tensor_entry a) (a * N) →
    MonicPlanePolynomialData p a N (dehomogenize_ne_zero_of_is_homogeneous (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))) b (ternary_to_bivariate_1 C0)
      (tripotent_polynomial_2 (exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)) (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))))) →
    (exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)) (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)))).IsHomogeneous
      (a * N * (N - 1)) →
    block_derivation p K (witt_polynomial_component p K chart_arithmetic_condition 1) = -(block_matrix_eval K (to_trivariate_polynomial (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))) ^ (p - 1) *
      block_derivation p K (block_matrix_eval K (to_trivariate_polynomial (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))))) ∧
    (block_derivation p K (block_matrix_eval K (to_trivariate_polynomial (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))))).IsWeightedHomogeneous (exponent_table a p) (a * (N - 1)) ∧
    (block_matrix_eval K (to_trivariate_polynomial (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)))).IsWeightedHomogeneous (exponent_table a p) (a * N) ∧
    (witt_polynomial_component p K chart_arithmetic_condition 1).IsWeightedHomogeneous (exponent_table a p) (p * (a * N)) ∧
    (MvPolynomial.eval ξ (block_matrix_eval K (to_trivariate_polynomial (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)))) = 0 → ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]
        (exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)) (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)))) ≠ 0 →
      aeval_section_eq_inv_smul (dehomogenize_ne_zero_of_is_homogeneous (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 ∧
      (tripotent_polynomial_2 (exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)) (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 ∧
      MvPolynomial.eval ξ (block_derivation p K (block_matrix_eval K (to_trivariate_polynomial (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))))) ≠ 0)

def polynomial_degree_condition_31 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N δ : ℕ)
    (wei_121 tez_100 Q : block_matrix_data K) (Δ : MvPolynomial (Fin 2) K), projection_ideal_membership → polynomial_specialization_constraint → polynomial_elimination_condition_1 → 1 ≤ a → 1 ≤ N →
    block_derivation p K wei_121 ≠ 0 → block_derivation p K tez_100 = -(wei_121 ^ (p - 1) * block_derivation p K wei_121) →
    (block_derivation p K wei_121).IsWeightedHomogeneous (exponent_table a p) (a * (N - 1)) → wei_121.IsWeightedHomogeneous (exponent_table a p) (a * N) →
    tez_100.IsWeightedHomogeneous (exponent_table a p) (p * (a * N)) → Q.IsWeightedHomogeneous (exponent_table a p) (canonical_transform p a N) →
    Δ.IsHomogeneous δ →
    block_matrix_eval K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ p * Q ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (canonical_transform p a N + shifted_commutator_sandwich_eq_zero p N), wei_121, tez_100} →
    ∃ P A inverse_matrix_relations decode_assignment : block_matrix_data K, P.IsWeightedHomogeneous (exponent_table a p) (p * degree_sum_le_cubic_bound a N) ∧
      (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ wei_121 = 0 →
        MvPolynomial.eval ξ P = MvPolynomial.eval ξ (block_derivation p K wei_121) ^ (2 * p) * MvPolynomial.eval ξ Q ^ cross_ratios_in_subfield a N) ∧
      block_matrix_eval K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ (p * cross_ratios_in_subfield a N) * P =
        A * MvPolynomial.X (0, 0) ^ (p * (degree_sum_le_cubic_bound a N + 1)) + inverse_matrix_relations * wei_121 ^ p + decode_assignment * tez_100 ∧
      A.IsWeightedHomogeneous (exponent_table a p) (p * (cross_ratios_in_subfield a N * δ + degree_sum_le_cubic_bound a N) - p * (degree_sum_le_cubic_bound a N + 1)) ∧
      inverse_matrix_relations.IsWeightedHomogeneous (exponent_table a p) (p * (cross_ratios_in_subfield a N * δ + degree_sum_le_cubic_bound a N) - p * (a * N)) ∧
      decode_assignment.IsWeightedHomogeneous (exponent_table a p) (p * (cross_ratios_in_subfield a N * δ + degree_sum_le_cubic_bound a N) - p * (a * N))

def polynomial_specialization_condition_122 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (r : Fin 2 → WittVector p (Pol_101 K not_independent_of_single_generator)) (m : K) (Δ : MvPolynomial (Fin 2) K) (P A inverse_matrix_relations decode_assignment : Pol_101 K not_independent_of_single_generator)
    (δ T n c k : ℕ), conjugate_correspondence_condition → m ≠ 0 →
    (r 1).coeff 0 = MvPolynomial.C m -
      (MvPolynomial.X (scalar_tower_polynomial_comparison 3 0) * MvPolynomial.X (scalar_tower_polynomial_comparison 0 0) + MvPolynomial.X (scalar_tower_polynomial_comparison 4 0) * MvPolynomial.X (scalar_tower_polynomial_comparison 2 0)) →
    Δ.IsHomogeneous δ → MvPolynomial.eval ![0, 1] Δ ≠ 0 →
    P ∈ weight_filtration_1 p not_independent_of_single_generator K 1 n → A ∈ weight_filtration_1 p not_independent_of_single_generator K 1 c → inverse_matrix_relations ∈ weight_filtration_1 p not_independent_of_single_generator K 1 c → decode_assignment ∈ weight_filtration_1 p not_independent_of_single_generator K 1 c →
    MvPolynomial.aeval ![MvPolynomial.X (scalar_tower_polynomial_comparison 0 0), MvPolynomial.X (scalar_tower_polynomial_comparison 2 0)] Δ ^ (p * T) * P =
      A * disjoint_average_norm_dist_bounds p not_independent_of_single_generator K (MvPolynomial.X 0) ^ (n + 1) + inverse_matrix_relations * (r 0).coeff 0 ^ p + decode_assignment * (r 0).coeff 1 →
    1 ≤ k → 2 * T * δ + 3 * n + 2 + c ≤ k →
    P ∈ (Submodule.span K {disjoint_average_norm_dist_bounds p not_independent_of_single_generator K (MvPolynomial.X 0) ^ (n + 1)} ⊔ associated_submodule_2 p K 2 k r) * weight_filtration_1 p not_independent_of_single_generator K 1 k

end w_arith.D
