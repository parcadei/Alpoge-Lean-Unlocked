import P.AdjointRelationOfTraceSqEq_M13756
import P.ExistsMultipleOfEigenvalueMem_M48689
import P.DisjointAverageNormDistBounds_M58801
import P.ExistsUniformValuationBoundOfIsAlgebra_M95527
import P.AffineRelationSystem_M56484
import P.ExistsBoundedIntEvalNeZero_M71008
import P.MatrixListProdBound_M52671
import P.ExistsNonzeroHomogeneousAuxiliary_M29992

section

noncomputable section

namespace ExplicitBounds_1.PolynomialDegree_4

open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

abbrev presentation_bound (r m : ℕ) : w_arith.translated_modular_norm.IntegralLieBracketBasis r → ℕ := fun _ => m + 1

abbrev presentation_multiindex (d r m : ℕ) : w_arith.translated_modular_norm.IntegralLieBracketBasis r × Fin d → ℕ := fun _ => m + 1

section ValuationRingParametrization

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def triple_witt_coordinates : WittCoordinateLift p (Fin 7) (Pol_101 K (presentation_bound r m)) :=
  fun j => aeval (exists_universal_support_polynomial p (presentation_bound r m) K) (w_arith.translated_modular_norm.rel r j)

def presentation_polynomial_lift : WittCoordinateLift p (Fin 7 × Fin d) (Pol_101 K (presentation_multiindex d r m)) :=
  fun x => aeval (fun y => exists_universal_support_polynomial p (presentation_multiindex d r m) K (y, x.2)) (w_arith.translated_modular_norm.rel r x.1)

def bounded_presentation_submodule (k : ℕ) : Submodule K (Pol_101 K (presentation_bound r m)) :=
  w_arith.associated_submodule_2 p K (m + 1) k (triple_witt_coordinates p K r m)

def multiindex_presentation_submodule (k : ℕ) : Submodule K (Pol_101 K (presentation_multiindex d r m)) :=
  w_arith.associated_submodule_2 p K (m + 1) k (presentation_polynomial_lift p K d r m)

def box_slices (i : Fin d) : Pol_101 K (presentation_bound r m) →ₐ[K] Pol_101 K (presentation_multiindex d r m) :=
  ev (p := p) K (presentation_bound r m) (fun y => exists_universal_support_polynomial p (presentation_multiindex d r m) K (y, i))

def binary_witt_lift_3 : WittCoordinateLift p (Fin 2) (Pol_101 K (presentation_bound r m)) :=
  ![exists_universal_support_polynomial p (presentation_bound r m) K w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * exists_universal_support_polynomial p (presentation_bound r m) K
      w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients,
    exists_universal_support_polynomial p (presentation_bound r m) K w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 ^ r * exists_universal_support_polynomial p (presentation_bound r m) K
            w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122]

def idempotent_presentation_polynomial (y : w_arith.translated_modular_norm.IntegralLieBracketBasis r) : Pol_101 K (presentation_bound r m) := disjoint_average_norm_dist_bounds p (presentation_bound r m) K (X y)

end ValuationRingParametrization

section DifferentialExactness

variable (K : Type) [Field K] (d r : ℕ)

def indexed_bivariate_lift (h : MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r × Fin d)
    K :=
  aeval ![X (w_arith.translated_modular_norm.IntegralLieBracketBasis.a, i), X (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i) - X (w_arith.translated_modular_norm.IntegralLieBracketBasis.a, i)] h

def coordinate_exponent (κ : ℕ) (i : Fin d) : ℕ := w_arith.translated_modular_norm.configuration_permutation_subgroup d κ ((i : ℕ) + 1)

def distinguished_coordinate_monomial (κ δ : ℕ) (i : Fin d) : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r × Fin d) K :=
  X (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i) ^ δ * X (w_arith.translated_modular_norm.IntegralLieBracketBasis.m, i) ^ coordinate_exponent d κ i *
    (∏ i' ∈ Finset.univ.erase i, X (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i')) ^ coordinate_exponent d κ i

def auxiliary_coefficient_polynomial_1 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), indexed_bivariate_lift K d r h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), distinguished_coordinate_monomial K d r κ δ i

def presentation_coordinates (j : Fin 7) (i : Fin d) : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r × Fin d) K :=
  rename (fun y => (y, i)) (map (Int.castRingHom K) (w_arith.translated_modular_norm.rel r j))

end DifferentialExactness

def elimination_degree_bound_by_parameters (r s l m : ℕ) : ℕ := w_arith.translated_modular_norm.cross_ratios_in_subfield m * ((r - 1) * l - s * r)

def auxiliary_degree_bound_1 (r s l m : ℕ) : ℕ := 3 * (6 * r ^ 4) * (2 * w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s))

def shifted_exponent (d κ δ : ℕ) (i : Fin d) : ℕ :=
  δ + ∑ i' ∈ Finset.univ.erase i, coordinate_exponent d κ i'

def base_exponent (d κ : ℕ) (i : Fin d) : ℕ := coordinate_exponent d κ i

section valuation_tower_compatibility_4

def idempotent_relation_polynomial (r : ℕ) : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r) ℤ :=
  w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic r 0 * (w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic r 2 * X (w_arith.translated_modular_norm.IntegralLieBracketBasis.q 1) + X w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 ^ r * w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic r
      1 * X (w_arith.translated_modular_norm.IntegralLieBracketBasis.q 2))

def presentation_polynomial (r : ℕ) : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r) ℤ :=
  w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic r 1 * (w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic r 2 * X (w_arith.translated_modular_norm.IntegralLieBracketBasis.q 0) - X w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic
      r 0 * X (w_arith.translated_modular_norm.IntegralLieBracketBasis.q 2))

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def vector_covector_operator : Pol_101 K (presentation_bound r m) →ₐ[K] Pol_101 K (presentation_bound r m) :=
  ev (p := p) K (presentation_bound r m) fun y =>
    if y = w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients then
      exists_universal_support_polynomial p (presentation_bound r m) K w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients + aeval (exists_universal_support_polynomial p (presentation_bound r m) K)
              (idempotent_relation_polynomial r)
    else if y = w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 then
      exists_universal_support_polynomial p (presentation_bound r m) K w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 + aeval (exists_universal_support_polynomial p (presentation_bound r m) K)
              (presentation_polynomial r)
    else exists_universal_support_polynomial p (presentation_bound r m) K y

def presentation_hom : Pol_101 K (presentation_bound r m) →ₐ[K] Pol_101 K (presentation_bound r m) :=
  ev (p := p) K (presentation_bound r m) fun y =>
    if y = w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients then
      exists_universal_support_polynomial p (presentation_bound r m) K w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients - aeval (exists_universal_support_polynomial p (presentation_bound r m) K)
              (idempotent_relation_polynomial r)
    else if y = w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 then
      exists_universal_support_polynomial p (presentation_bound r m) K w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 - aeval (exists_universal_support_polynomial p (presentation_bound r m) K)
              (presentation_polynomial r)
    else exists_universal_support_polynomial p (presentation_bound r m) K y

end valuation_tower_compatibility_4

def idempotent_relation_term {r m : ℕ} (y : w_arith.translated_modular_norm.IntegralLieBracketBasis r) : RelationTerm (presentation_bound r m) := ⟨(y, 0), Nat.succ_pos
    m⟩

def admissible_presentation_index (p r s l m : ℕ) (a : Mat_100 (presentation_bound r m)) : Prop :=
  1 ≤ finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122}) a ∨
    ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ Ari_102.Pri_101.PrimeSupport_2.ex r j →
      (Ari_102.Pri_101.PrimeSupport_2.ex r j - 1) * (w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l - (2 * s + 1))) * p ^ m ≤
        a (idempotent_relation_term (w_arith.translated_modular_norm.IntegralLieBracketBasis.u v j))

def presentation_weight_bound_1 (r s l m : ℕ) (τ : w_arith.translated_modular_norm.IntegralLieBracketBasis r → ℝ) : ℝ :=
  τ w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients * ((w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ) + τ w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 *
      ((w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ) +
    τ w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling * ((w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + 2 * s * r) : ℕ) : ℝ) + τ w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 *
        ((w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + 2 * s * r) : ℕ) : ℝ)

def bounded_presentation_atlas (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (τ : w_arith.translated_modular_norm.IntegralLieBracketBasis r → ℝ) :
    Set (Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (presentation_bound r m)) :=
  {Q | Q ∈ (Submodule.span (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)
        {idempotent_presentation_polynomial p _ r m w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_degree_map ^ (w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l - (2 * s + 1)))} ⊔
        bounded_presentation_submodule p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m k) *
      weight_filtration_1 p (presentation_bound r m) _ 1 (auxiliary_degree_bound_1 r s l m) ∧
    Q ∈ weight_filtration_1 p (presentation_bound r m) _ 1 (auxiliary_degree_bound_1 r s l m) ∧
    Q ∈ weight_filtration_1 p (presentation_bound r m) _ τ (presentation_weight_bound_1 r s l m τ)}

end ExplicitBounds_1.PolynomialDegree_4
