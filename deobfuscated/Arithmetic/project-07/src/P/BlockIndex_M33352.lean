import P.ExistsUniformValuationBoundOfIsAlgebra_M95527

noncomputable section
namespace w_arith.A
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm

abbrev block_index (r m : ℕ) : IntegralLieBracketBasis r → ℕ := fun _ => m + 1
abbrev presentation_degree (d r m : ℕ) : IntegralLieBracketBasis r × Fin d → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def witt_lift_of_constraints : WittCoordinateLift p (Fin 7) (Pol_101 K (block_index r m)) := fun j => aeval (exists_universal_support_polynomial p (block_index r m) K) (rel r j)
def polynomial_presentation_data : WittCoordinateLift p (Fin 7 × Fin d) (Pol_101 K (presentation_degree d r m)) :=
  fun x => aeval (fun y => exists_universal_support_polynomial p (presentation_degree d r m) K (y, x.2)) (rel r x.1)
def witt_relation_span (k : ℕ) : Submodule K (Pol_101 K (block_index r m)) := associated_submodule_2 p K (m + 1) k (witt_lift_of_constraints p K r m)
def witt_polynomial_span (k : ℕ) : Submodule K (Pol_101 K (presentation_degree d r m)) := associated_submodule_2 p K (m + 1) k (polynomial_presentation_data p K d r m)
def box_slices (i : Fin d) : Pol_101 K (block_index r m) →ₐ[K] Pol_101 K (presentation_degree d r m) :=
  ev (p := p) K (block_index r m) (fun y => exists_universal_support_polynomial p (presentation_degree d r m) K (y, i))
def binary_witt_lift_2 : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m)) :=
  ![exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.loc_100 ^ r * exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.exi_122]
def idempotent_block_polynomial (y : IntegralLieBracketBasis r) : Pol_101 K (block_index r m) := disjoint_average_norm_dist_bounds p (block_index r m) K (X y)
end

section
variable (K : Type) [Field K] (d r : ℕ)
def enlarged_index_coordinate_polynomial (h : MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (IntegralLieBracketBasis r × Fin d) K :=
  aeval ![X (IntegralLieBracketBasis.a, i), X (IntegralLieBracketBasis.c, i) - X (IntegralLieBracketBasis.a, i)] h
def coordinate_offset (κ : ℕ) (i : Fin d) : ℕ := configuration_permutation_subgroup d κ ((i : ℕ) + 1)
def distinguished_coordinate_monomial (κ δ : ℕ) (i : Fin d) : MvPolynomial (IntegralLieBracketBasis r × Fin d) K :=
  X (IntegralLieBracketBasis.c, i) ^ δ * X (IntegralLieBracketBasis.m, i) ^ coordinate_offset d κ i * (∏ i' ∈ Finset.univ.erase i, X (IntegralLieBracketBasis.c, i')) ^ coordinate_offset d κ i
def auxiliary_coefficient_polynomial_1 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) : MvPolynomial (IntegralLieBracketBasis r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), enlarged_index_coordinate_polynomial K d r h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), distinguished_coordinate_monomial K d r κ δ i
def polynomial_weight_submodule (j : Fin 7) (i : Fin d) : MvPolynomial (IntegralLieBracketBasis r × Fin d) K :=
  rename (fun y => (y, i)) (map (Int.castRingHom K) (rel r j))
end

def polynomial_complexity_bound_2 (r s l m : ℕ) : ℕ := cross_ratios_in_subfield m * ((r - 1) * l - s * r)
def cross_ratio_block_bound (r s l m : ℕ) : ℕ := 3 * (6 * r ^ 4) * (2 * cross_ratios_in_subfield m * (l + s))
def shifted_coordinate_degree (d κ δ : ℕ) (i : Fin d) : ℕ := δ + ∑ i' ∈ Finset.univ.erase i, coordinate_offset d κ i'
def block_coordinate_index_2 (d κ : ℕ) (i : Fin d) : ℕ := coordinate_offset d κ i

end w_arith.A
