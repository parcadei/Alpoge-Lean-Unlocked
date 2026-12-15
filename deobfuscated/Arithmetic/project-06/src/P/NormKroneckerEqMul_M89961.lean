import P.IsIntegralOfPrimeLocalTests_M79584
import P.ValuationBoundOfFourTermRelation_M65069
import P.ScalarTowerPolynomialComparison_M47438

noncomputable section
namespace w_arith.IntegralPoints_1
open Polynomial Ari_102.Pri_101.PolynomialElimination_2
open D (block_matrix_data triple_sub_one_mul_eq_zero block_matrix_eval block_derivation DifferentialHeightData SubmoduleLimitModel aeval_section_eq_inv_smul not_independent_of_single_generator witt_constant_coeff_1 scalar_tower_polynomial_comparison block_polynomial_hom witt_coordinate_array)

def exponent_triple (a N : ℕ) : Fin 3 → ℕ := ![2 * N, 2 * N * a, 1]
def norm_kronecker_eq_mul (ω : Fin 3 → ℕ) (p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p) * ω v.1

section
variable {K : Type} [Field K]
def hom (a N e : ℕ) (u : K[X][X]) : block_matrix_data K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : block_matrix_data K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ j *
    MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i * MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ (e - 2 * N * (j + a * i))
def dehomogenized_polynomial (C0 : MvPolynomial (Fin 3) K) : K[X][X] := MvPolynomial.aeval ![C (X : K[X]), (X : K[X][X]), 1] C0
def lead (p n : ℕ) (v : Fin 3) : block_matrix_data K :=
  MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (v, 1) - (n : block_matrix_data K) * MvPolynomial.X (v, 0) ^ p * MvPolynomial.X (2, 1)
def bounded_ideal_neighborhood (p a N : ℕ) (q qs definable_chart_fiber_condition : K[X][X]) : block_matrix_data K :=
  hom a N (2 * N * canonical_transform p a N) q + hom a N (2 * N * canonical_transform p a N - p * (2 * N * a + 1)) qs * lead p (2 * N * a) 1 +
    hom a N (2 * N * canonical_transform p a N - p * (2 * N + 1)) definable_chart_fiber_condition * lead p (2 * N) 0
def singleton_height_bound_iff (p a N : ℕ) (G : K[X][X]) (C0 : MvPolynomial (Fin 3) K) : block_matrix_data K :=
  ∑ j, block_matrix_eval K (MvPolynomial.pderiv j (ternary_polynomial_lift a N G) ^ p) * MvPolynomial.X (j, 1) + block_matrix_eval K C0
structure WeightedDerivativeIdentity (p a N : ℕ) (G : K[X][X]) (C0 : MvPolynomial (Fin 3) K) : Prop where
  hom : C0.IsWeightedHomogeneous (exponent_triple a N) (p * (2 * N * (a * N)))
  bounded_relation_complexity_of_projection : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (ternary_polynomial_lift a N G) ^ p * MvPolynomial.X j ^ (p - 1) -
    ternary_polynomial_lift a N G ^ (p - 1) * MvPolynomial.pderiv j (ternary_polynomial_lift a N G)
end

def siegel_family_bound (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (a N : ℕ) (G : (WittVector p K)[X][X]) (i : ℕ) : block_matrix_data K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_sub_one_mul_eq_zero p K) (ternary_polynomial_lift a N G)).coeff i
def witt_coordinate_pair_2 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) :
    Fin 2 → WittVector p (Pol_101 K not_independent_of_single_generator) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (exists_universal_support_polynomial p not_independent_of_single_generator K) (lie_representation_of_adjoint_generation a N G m0 q)

def FinitePrefixPermutation : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G : (WittVector p K)[X][X]),
  ValuativeRankOneBounds a N G → ∃ C0, WeightedDerivativeIdentity p a N (G.map (mapRingHom witt_constant_coeff_1)) C0 ∧
    siegel_family_bound p K a N G 0 = block_matrix_eval K (ternary_polynomial_lift a N (G.map (mapRingHom witt_constant_coeff_1))) ∧ siegel_family_bound p K a N G 1 = singleton_height_bound_iff p a N (G.map (mapRingHom witt_constant_coeff_1)) C0

def irreducible_derivative_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N l : ℕ) (G : K[X][X])
  (C0 : MvPolynomial (Fin 3) K), Data_1 a N l G → Irreducible G → WeightedDerivativeIdentity p a N G C0 →
  ∃ b, MonicPlanePolynomialData p a N G b (dehomogenized_polynomial C0) (isi_100 G (derivative G))

def scalar_tower_polynomial_relation_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G b : K[X][X]) (Δ : K[X])
  (C0 : MvPolynomial (Fin 3) K), MonicPlanePolynomialData p a N G b (dehomogenized_polynomial C0) Δ → WeightedDerivativeIdentity p a N G C0 →
  block_derivation p K (singleton_height_bound_iff p a N G C0) = -(block_matrix_eval K (ternary_polynomial_lift a N G) ^ (p - 1) * block_derivation p K (block_matrix_eval K (ternary_polynomial_lift a N G))) ∧
  (block_derivation p K (block_matrix_eval K (ternary_polynomial_lift a N G))).IsWeightedHomogeneous (norm_kronecker_eq_mul (exponent_triple a N) p) (2 * N * (a * (N - 1))) ∧
  (block_matrix_eval K (ternary_polynomial_lift a N G)).IsWeightedHomogeneous (norm_kronecker_eq_mul (exponent_triple a N) p) (2 * N * (a * N)) ∧
  (singleton_height_bound_iff p a N G C0).IsWeightedHomogeneous (norm_kronecker_eq_mul (exponent_triple a N) p) (p * (2 * N * (a * N))) ∧
  ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (block_matrix_eval K (ternary_polynomial_lift a N G)) = 0 → ξ (2, 0) ≠ 0 →
    Δ.eval (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) ≠ 0 →
    aeval_section_eq_inv_smul G (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) = 0 ∧
      MvPolynomial.eval ξ (block_derivation p K (block_matrix_eval K (ternary_polynomial_lift a N G))) ≠ 0

def eval_ne_zero_char_prime : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G b : K[X][X]) (Δ : K[X])
  (C0 : MvPolynomial (Fin 3) K), MonicPlanePolynomialData p a N G b (dehomogenized_polynomial C0) Δ → WeightedDerivativeIdentity p a N G C0 → 30 * a * N ^ 2 < p →
  ∀ q qs definable_chart_fiber_condition ρ R R' : K[X][X], WeightedIrreducibilityBounds p a N Δ (shifted_commutator_sandwich_eq_zero p N : ℤ) R R' → DifferentialHeightData a (D.canonical_transform p a N : ℕ) q →
    DifferentialHeightData a ((D.canonical_transform p a N : ℤ) - (a + 1) * p) qs → DifferentialHeightData a ((D.canonical_transform p a N : ℤ) - 2 * p) definable_chart_fiber_condition →
    DifferentialHeightData a (((p * Δ.natDegree : ℕ) : ℤ) + a * ((N : ℤ) - 1)) ρ → G ∣ C (Δ ^ p) * q - (R + dehomogenized_polynomial C0 * ρ) →
    G ∣ C (Δ ^ p) * qs - derivative G ^ p * ρ → G ∣ C (Δ ^ p) * definable_chart_fiber_condition - (R' + D.det_eq_vandermonde_sum G ^ p * ρ) →
    (bounded_ideal_neighborhood p a N q qs definable_chart_fiber_condition).IsWeightedHomogeneous (norm_kronecker_eq_mul (exponent_triple a N) p) (2 * N * canonical_transform p a N) ∧
    hom a N (2 * N * Δ.natDegree) (C Δ) ^ p * bounded_ideal_neighborhood p a N q qs definable_chart_fiber_condition ∈
      Ideal.span {MvPolynomial.X (2, 0) ^ (2 * N * canonical_transform p a N + 2 * N * shifted_commutator_sandwich_eq_zero p N), block_matrix_eval K (ternary_polynomial_lift a N G), singleton_height_bound_iff p a N G C0} ∧
    ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (block_matrix_eval K (ternary_polynomial_lift a N G)) = 0 → MvPolynomial.eval ξ (singleton_height_bound_iff p a N G C0) = 0 →
      ξ (2, 0) ≠ 0 →
      aeval_section_eq_inv_smul R (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) +
        aeval_section_eq_inv_smul R' (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) *
          (MvPolynomial.eval ξ (lead p (2 * N) 0) / ξ (2, 0) ^ (p * (2 * N + 1))) ≠ 0 →
      MvPolynomial.eval ξ (bounded_ideal_neighborhood p a N q qs definable_chart_fiber_condition) ≠ 0

def local_scalar_congruence : Prop := ∀ (p : ℕ) (K : Type) [Field K] (a N T δ n : ℕ) (Δ : K[X]), Δ ≠ 0 → Δ.natDegree ≤ δ →
  (hom a N (2 * N * Δ.natDegree) (C Δ)).IsWeightedHomogeneous (norm_kronecker_eq_mul (exponent_triple a N) p) (2 * N * Δ.natDegree) ∧
  ∃ α β : block_matrix_data K, MvPolynomial.X (0, 0) ^ (T * δ + n) =
      α * hom a N (2 * N * Δ.natDegree) (C Δ) ^ T + β * MvPolynomial.X (2, 0) ^ (2 * N * n) ∧
    α.IsWeightedHomogeneous (norm_kronecker_eq_mul (exponent_triple a N) p) (2 * N * (T * δ + n - T * Δ.natDegree)) ∧
    β.IsWeightedHomogeneous (norm_kronecker_eq_mul (exponent_triple a N) p) (2 * N * (T * δ))

def weighted_homogeneous_block_relations : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ω : Fin 3 → ℕ) (eg D κ δ T e : ℕ)
  (wei_121 tez_100 Q BoundedTranscendenceData : block_matrix_data K), ω 2 = 1 → block_derivation p K wei_121 ≠ 0 → block_derivation p K tez_100 = -(wei_121 ^ (p - 1) * block_derivation p K wei_121) →
  (block_derivation p K wei_121).IsWeightedHomogeneous (norm_kronecker_eq_mul ω p) eg → wei_121.IsWeightedHomogeneous (norm_kronecker_eq_mul ω p) (eg + ω 1) →
  tez_100.IsWeightedHomogeneous (norm_kronecker_eq_mul ω p) (p * (eg + ω 1)) → Q.IsWeightedHomogeneous (norm_kronecker_eq_mul ω p) D →
  BoundedTranscendenceData.IsWeightedHomogeneous (norm_kronecker_eq_mul ω p) δ → BoundedTranscendenceData ^ p * Q ∈ Ideal.span {MvPolynomial.X (2, 0) ^ (D + κ), wei_121, tez_100} →
  e ≤ T * (D + κ) →
  ∃ P A inverse_matrix_relations decode_assignment : block_matrix_data K, P.IsWeightedHomogeneous (norm_kronecker_eq_mul ω p) (T * D + 2 * p * eg) ∧
    (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ wei_121 = 0 →
      MvPolynomial.eval ξ P = MvPolynomial.eval ξ (block_derivation p K wei_121) ^ (2 * p) * MvPolynomial.eval ξ Q ^ T) ∧
    BoundedTranscendenceData ^ (p * T) * P = A * MvPolynomial.X (2, 0) ^ e + inverse_matrix_relations * wei_121 ^ p + decode_assignment * tez_100 ∧
    A.IsWeightedHomogeneous (norm_kronecker_eq_mul ω p) (p * T * δ + (T * D + 2 * p * eg) - e) ∧
    inverse_matrix_relations.IsWeightedHomogeneous (norm_kronecker_eq_mul ω p) (p * T * δ + (T * D + 2 * p * eg) - p * (eg + ω 1)) ∧
    decode_assignment.IsWeightedHomogeneous (norm_kronecker_eq_mul ω p) (p * T * δ + (T * D + 2 * p * eg) - p * (eg + ω 1))

def polynomial_interpolation_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  (r : Fin 2 → WittVector p (Pol_101 K not_independent_of_single_generator)) (m : K) (P A inverse_matrix_relations decode_assignment : Pol_101 K not_independent_of_single_generator) (e n c k : ℕ), m ≠ 0 →
  (r 1).coeff 0 = MvPolynomial.C m -
    (MvPolynomial.X (scalar_tower_polynomial_comparison 3 0) * MvPolynomial.X (scalar_tower_polynomial_comparison 0 0) + MvPolynomial.X (scalar_tower_polynomial_comparison 4 0) * MvPolynomial.X (scalar_tower_polynomial_comparison 2 0)) →
  P ∈ weight_filtration_1 p not_independent_of_single_generator K 1 c → A ∈ weight_filtration_1 p not_independent_of_single_generator K 1 c → inverse_matrix_relations ∈ weight_filtration_1 p not_independent_of_single_generator K 1 c → decode_assignment ∈ weight_filtration_1 p not_independent_of_single_generator K 1 c →
  MvPolynomial.X (scalar_tower_polynomial_comparison 2 0) ^ (p * e) * P =
    A * disjoint_average_norm_dist_bounds p not_independent_of_single_generator K (MvPolynomial.X 0) ^ (n + 1) + inverse_matrix_relations * (r 0).coeff 0 ^ p + decode_assignment * (r 0).coeff 1 →
  1 ≤ k → 2 * (n + 1 + e) + c ≤ k →
  P ∈ (Submodule.span K {disjoint_average_norm_dist_bounds p not_independent_of_single_generator K (MvPolynomial.X 0) ^ (n + 1)} ⊔ associated_submodule_2 p K 2 k r) * weight_filtration_1 p not_independent_of_single_generator K 1 k

def intermediate_field_embeds_complex : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ) (G : (WittVector p K)[X][X])
  (m0 : WittVector p K) (ζ : Fin 5 → WittVector p K),
  (∀ i < 2, block_polynomial_hom K (siegel_family_bound p K a N G i) = (witt_coordinate_pair_2 p K a N G m0 0).coeff i) ∧
  (witt_coordinate_pair_2 p K a N G m0 1).coeff 0 = MvPolynomial.C (witt_constant_coeff_1 m0) -
    (MvPolynomial.X (scalar_tower_polynomial_comparison 3 0) * MvPolynomial.X (scalar_tower_polynomial_comparison 0 0) + MvPolynomial.X (scalar_tower_polynomial_comparison 4 0) * MvPolynomial.X (scalar_tower_polynomial_comparison 2 0)) ∧
  (∀ P : block_matrix_data K, ev K not_independent_of_single_generator ζ (block_polynomial_hom K P) = MvPolynomial.eval (witt_coordinate_array ζ) P) ∧
  (MvPolynomial.eval ζ (lie_representation_of_adjoint_generation a N G m0 0) = 0 → ∀ i < 2, MvPolynomial.eval (witt_coordinate_array ζ) (siegel_family_bound p K a N G i) = 0) ∧
  (1 ≤ a → 1 ≤ N → ∀ (e : ℕ) (P : block_matrix_data K), P.IsWeightedHomogeneous (norm_kronecker_eq_mul (exponent_triple a N) p) e →
    block_polynomial_hom K P ∈ weight_filtration_1 p not_independent_of_single_generator K (wt a N) ((e : ℝ) / (p * (2 * N))) ∧ block_polynomial_hom K P ∈ weight_filtration_1 p not_independent_of_single_generator K 1 ((e : ℝ) / p)) ∧
  disjoint_average_norm_dist_bounds p not_independent_of_single_generator K (MvPolynomial.X 0) = block_polynomial_hom K (MvPolynomial.X (0, 0)) ^ p

def mv_polynomial_relation_2 : Prop := polynomial_ideal_condition → prime_polynomial_degree_condition_2 → FinitePrefixPermutation → irreducible_derivative_bound → scalar_tower_polynomial_relation_condition → eval_ne_zero_char_prime → local_scalar_congruence → weighted_homogeneous_block_relations → polynomial_interpolation_condition →
  intermediate_field_embeds_complex → witt_polynomial_nonvanishing_condition

end w_arith.IntegralPoints_1
