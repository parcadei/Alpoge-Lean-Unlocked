import P.AevalSectionEqInvSmul_M28426

noncomputable section
namespace w_arith.D
open Polynomial

abbrev block_matrix_data (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K
def triple_sub_one_mul_eq_zero (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (block_matrix_data K) := fun j =>
  WittVector.mk p fun i => if i = 0 then MvPolynomial.X (j, 0) else if i = 1 then MvPolynomial.X (j, 1) else 0
def block_matrix_eval (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] block_matrix_data K := MvPolynomial.rename fun j => (j, 0)
def analytic_tensor_entry (a : ℕ) : Fin 3 → ℕ := ![1, a, 1]
def exponent_table (a p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p) * analytic_tensor_entry a v.1
def to_trivariate_polynomial {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 3) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom (MvPolynomial.X 1)

section
variable {K : Type} [Field K]
def tripotent_polynomial_2 (Δ : OrthogonalTripotentDecomposition K) : K[X] := MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])] Δ
def dehomogenize_ne_zero_of_is_homogeneous (G : (OrthogonalTripotentDecomposition K)[X]) : K[X][X] := G.map (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom
def ternary_to_bivariate_1 (C0 : MvPolynomial (Fin 3) K) : K[X][X] :=
  MvPolynomial.aeval ![(1 : K[X][X]), (Polynomial.X : K[X][X]), Polynomial.C (Polynomial.X : K[X])] C0
def polynomial_block_data (a e : ℕ) (u : K[X][X]) : block_matrix_data K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : block_matrix_data K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (e - j - a * i) *
    MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ j * MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i
def adjoint_mem_and_neg_eigenvalue (p : ℕ) : block_matrix_data K := MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (2, 1) - MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (0, 1)
def prime_power_block_data (p a : ℕ) : block_matrix_data K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (1, 1) - (a : block_matrix_data K) * MvPolynomial.X (1, 0) ^ p * MvPolynomial.X (0, 1)
def bounded_ideal_neighborhood (p a N : ℕ) (q qs definable_chart_fiber_condition : K[X][X]) : block_matrix_data K :=
  polynomial_block_data a (canonical_transform p a N) q + polynomial_block_data a (canonical_transform p a N - (a + 1) * p) qs * prime_power_block_data p a + polynomial_block_data a (canonical_transform p a N - 2 * p) definable_chart_fiber_condition * adjoint_mem_and_neg_eigenvalue p
end

def weighted_derivative_sequence {B : Type} [CommRing B] (derivation_triple : B → B) (g u : B) : ℕ → B
  | 0 => u
  | 1 => derivation_triple u
  | j + 2 => g * derivation_triple (weighted_derivative_sequence derivation_triple g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (derivation_triple g * weighted_derivative_sequence derivation_triple g u (j + 1))
def proj (p : ℕ) {K B : Type} [Field K] [CommRing B] [Algebra K B] (derivation_triple : Derivation K B B) (g wei_121 u : B) : B :=
  g ^ (2 * p) * u + ∑ j ∈ Finset.Ico 1 p,
    (-wei_121) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * weighted_derivative_sequence derivation_triple g u j
def block_derivation (p : ℕ) (K : Type) [CommRing K] : Derivation K (block_matrix_data K) (block_matrix_data K) :=
  (MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) : Derivation K (block_matrix_data K) (block_matrix_data K)) -
    (MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) : block_matrix_data K) ^ (p - 1) •
      (MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) : Derivation K (block_matrix_data K) (block_matrix_data K))

def weighted_witt_eval_initial_coefficients : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a e : ℕ)
  (f : MvPolynomial (Fin 3) (WittVector p K)), f.IsWeightedHomogeneous (analytic_tensor_entry a) e →
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (analytic_tensor_entry a) (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_sub_one_mul_eq_zero p K) f).coeff 0 = block_matrix_eval K (MvPolynomial.map witt_constant_coeff_1 f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_sub_one_mul_eq_zero p K) f).coeff 1 =
      ∑ j, block_matrix_eval K (MvPolynomial.pderiv j (MvPolynomial.map witt_constant_coeff_1 f) ^ p) * MvPolynomial.X (j, 1) + block_matrix_eval K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map witt_constant_coeff_1 f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map witt_constant_coeff_1 f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map witt_constant_coeff_1 f)

structure Lift (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ) (chart_arithmetic_condition : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (C0 : MvPolynomial (Fin 3) K) : Prop where
  form : WeightedMonicPolynomial a N chart_arithmetic_condition
  data : ∃ (α β : K) (lam : OrthogonalTripotentDecomposition K), SingularChartParameters a N (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)) α β lam
  residue_specialization_eval_ne_zero : MvPolynomial.eval ![0, 1] (exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)) (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)))) ≠ 0
  hom : C0.IsWeightedHomogeneous (analytic_tensor_entry a) (p * (a * N))
  tez_100 : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_sub_one_mul_eq_zero p K) (to_trivariate_polynomial chart_arithmetic_condition)).coeff 1 =
      ∑ j, block_matrix_eval K (MvPolynomial.pderiv j (MvPolynomial.map witt_constant_coeff_1 (to_trivariate_polynomial chart_arithmetic_condition)) ^ p) * MvPolynomial.X (j, 1) + block_matrix_eval K C0
  bounded_relation_complexity_of_projection : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map witt_constant_coeff_1 (to_trivariate_polynomial chart_arithmetic_condition)) ^ p *
      MvPolynomial.X j ^ (p - 1) - MvPolynomial.map witt_constant_coeff_1 (to_trivariate_polynomial chart_arithmetic_condition) ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map witt_constant_coeff_1 (to_trivariate_polynomial chart_arithmetic_condition))

def polynomial_specialization_condition_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (a N : ℕ)
  (chart_arithmetic_condition : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K), Lift p K a N chart_arithmetic_condition C0 →
  ∃ b : K[X][X], MonicPlanePolynomialData p a N (dehomogenize_ne_zero_of_is_homogeneous (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))) b (ternary_to_bivariate_1 C0)
    (tripotent_polynomial_2 (exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)) (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)))))

def ideal_neighborhood_eval_nonvanishing : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (a N : ℕ)
  (chart_arithmetic_condition : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) (b : K[X][X]),
  Lift p K a N chart_arithmetic_condition C0 → 12 * a * N ^ 2 < p →
  MonicPlanePolynomialData p a N (dehomogenize_ne_zero_of_is_homogeneous (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))) b (ternary_to_bivariate_1 C0)
    (tripotent_polynomial_2 (exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)) (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))))) →
  ∀ q qs definable_chart_fiber_condition R R' : K[X][X],
    SubmoduleLimitModel p (dehomogenize_ne_zero_of_is_homogeneous (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))) b (ternary_to_bivariate_1 C0)
      (tripotent_polynomial_2 (exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)) (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))))) q qs definable_chart_fiber_condition R R' →
    WeightedIrreducibilityBounds p a N (shifted_commutator_sandwich_eq_zero p N : ℤ) R R' → DifferentialHeightData a (canonical_transform p a N : ℕ) q → DifferentialHeightData a ((canonical_transform p a N : ℤ) - (a + 1) * p) qs →
    DifferentialHeightData a ((canonical_transform p a N : ℤ) - 2 * p) definable_chart_fiber_condition →
    (bounded_ideal_neighborhood p a N q qs definable_chart_fiber_condition).IsWeightedHomogeneous (exponent_table a p) (canonical_transform p a N) ∧
    block_matrix_eval K (MvPolynomial.rename ![(0 : Fin 3), 2]
            (exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)) (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))))) ^ p * bounded_ideal_neighborhood p a N q qs definable_chart_fiber_condition ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (canonical_transform p a N + shifted_commutator_sandwich_eq_zero p N), block_matrix_eval K (to_trivariate_polynomial (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))),
        (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_sub_one_mul_eq_zero p K) (to_trivariate_polynomial chart_arithmetic_condition)).coeff 1} ∧
    ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (block_matrix_eval K (to_trivariate_polynomial (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)))) = 0 →
      MvPolynomial.eval ξ ((MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_sub_one_mul_eq_zero p K) (to_trivariate_polynomial chart_arithmetic_condition)).coeff 1) = 0 →
      ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)) (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)))) ≠ 0 →
      aeval_section_eq_inv_smul R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        aeval_section_eq_inv_smul R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) * (MvPolynomial.eval ξ (adjoint_mem_and_neg_eigenvalue p) / ξ (0, 0) ^ (2 * p)) ≠ 0 →
      MvPolynomial.eval ξ (bounded_ideal_neighborhood p a N q qs definable_chart_fiber_condition) ≠ 0

def projection_ideal_membership : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (B : Type) [CommRing B] [IsDomain B]
  [Algebra K B] (derivation_triple : Derivation K B B) (g wei_121 tez_100 : B), g ≠ 0 → derivation_triple wei_121 = g → derivation_triple tez_100 = -(wei_121 ^ (p - 1) * g) →
  (∀ c u : B, derivation_triple c = 0 → proj p derivation_triple g wei_121 (c * u) = c * proj p derivation_triple g wei_121 u) ∧
  (∀ u v : B, proj p derivation_triple g wei_121 (u + v) = proj p derivation_triple g wei_121 u + proj p derivation_triple g wei_121 v) ∧
  (∀ u : B, proj p derivation_triple g wei_121 u - g ^ (2 * p) * u ∈ Ideal.span {wei_121}) ∧
  (∀ E : B, proj p derivation_triple g wei_121 (wei_121 * E) ∈ Ideal.span {wei_121 ^ p, tez_100} ∧ proj p derivation_triple g wei_121 (tez_100 * E) ∈ Ideal.span {wei_121 ^ p, tez_100})

def polynomial_specialization_constraint : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a : ℕ) (eg e : ℤ) (g wei_121 u : block_matrix_data K),
  g.IsWeightedHomogeneous (fun v => (exponent_table a p v : ℤ)) eg → wei_121.IsWeightedHomogeneous (fun v => (exponent_table a p v : ℤ)) (eg + a) →
  u.IsWeightedHomogeneous (fun v => (exponent_table a p v : ℤ)) e →
  (proj p (block_derivation p K) g wei_121 u).IsWeightedHomogeneous (fun v => (exponent_table a p v : ℤ)) (e + 2 * p * eg)

def polynomial_elimination_condition_1 : Prop := ∀ (K : Type) [Field K] {σ ι : Type} [Fintype ι] (w : σ → ℕ) (g : ι → MvPolynomial σ K) (eg : ι → ℕ)
  (P : MvPolynomial σ K) (e : ℕ), (∀ i, (g i).IsWeightedHomogeneous w (eg i)) → P.IsWeightedHomogeneous w e →
  P ∈ Ideal.span (Set.range g) →
  ∃ c : ι → MvPolynomial σ K, P = ∑ i, c i * g i ∧ ∀ i, (c i).IsWeightedHomogeneous w (e - eg i) ∧ (e < eg i → c i = 0)

def conjugate_correspondence_condition : Prop := ∀ (K : Type) [Field K] (Δ : MvPolynomial (Fin 2) K) (δ T n L : ℕ), Δ.IsHomogeneous δ →
  MvPolynomial.eval ![0, 1] Δ ≠ 0 → T * δ + n ≤ L → ∀ F : MvPolynomial (Fin 2) K, F.IsHomogeneous L →
  ∃ A B : MvPolynomial (Fin 2) K, F = A * Δ ^ T + B * MvPolynomial.X 0 ^ (n + 1) ∧
    A.IsHomogeneous (L - T * δ) ∧ B.IsHomogeneous (L - (n + 1))

def filtered_nonvanishing_of_elimination : Prop := number_field_polynomial_hypothesis_1 → nat_degree_charpoly_coeff_left_mul_le → root_translation_condition → section_polynomial_ideal_condition → commutator_polynomial_prime_condition → prime_polynomial_reduction_1 → polynomial_ideal_condition → polynomial_ideal_condition_3 → weighted_witt_eval_initial_coefficients → polynomial_specialization_condition_1 → ideal_neighborhood_eval_nonvanishing → projection_ideal_membership → polynomial_specialization_constraint → polynomial_elimination_condition_1 → conjugate_correspondence_condition → witt_polynomial_nonvanishing_condition

theorem polynomial_projection_criterion (h0 : number_field_polynomial_hypothesis_1) (h_loc_23187 : nat_degree_charpoly_coeff_left_mul_le) (h1 : root_translation_condition) (h2 : section_polynomial_ideal_condition) (h3 : commutator_polynomial_prime_condition) (h4 : prime_polynomial_reduction_1) (h5 : polynomial_ideal_condition) (abv_100 : polynomial_ideal_condition_3) (h7 : weighted_witt_eval_initial_coefficients)
    (h_loc_9582 : polynomial_specialization_condition_1) (h_loc_102 : ideal_neighborhood_eval_nonvanishing) (hlo_156 : projection_ideal_membership) (h_arg_12410 : polynomial_specialization_constraint) (h_loc_5274 : polynomial_elimination_condition_1) (h_arg_11004 : conjugate_correspondence_condition) (h12 : filtered_nonvanishing_of_elimination) : witt_polynomial_nonvanishing_condition :=
  h12 h0 h_loc_23187 h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 h_arg_12410 h_loc_5274 h_arg_11004

end w_arith.D
