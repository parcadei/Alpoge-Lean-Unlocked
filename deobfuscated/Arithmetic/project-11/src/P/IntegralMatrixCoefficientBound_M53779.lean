import P.TraceProjectedAdMulAd_M86343
import P.ExistsUniformValuationBoundOfIsAlgebra_M95527

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial _root_.NumberField w_arith

def auxiliary_polynomial_weight_condition (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (m k : ℕ)
    (ρ : polynomial_block_index_type N q d → MvPolynomial (auxiliary_variable_index_1 N q d) R)
    (τ : auxiliary_variable_index_1 N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => m) :=
  null (ι := auxiliary_variable_index_1 N q d × Fin d) (κ := polynomial_block_index_type N q d × Fin d) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, x.2)) (ρ x.1))
    (fun x => τ x.1) γ
    (fun j _ => (∏ i, disjoint_average_norm_dist_bounds p _ _ (X (auxiliary_index_rec j, i))) ^ g j)

section Field
variable {F : Type} [Field F] [NumberField F]

def integral_matrix_coefficient_bound {N q d : ℕ} (z : auxiliary_variable_index_1 N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z auxiliary_variable_index_1.exists_bounded_degree_map) * Algebra.norm ℤ (z auxiliary_variable_index_1.g) * Algebra.norm ℤ (z auxiliary_variable_index_1.block_mem_lie_algebra_iff) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

end Field

def field_specialization_property : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (auxiliary_variable_index_1 N q d) ≤ trace_projected_ad_mul_ad N q d t u ∧ Fintype.card (polynomial_block_index_type N q d) ≤ trace_projected_ad_mul_ad N q d t u ∧
    d + 1 ≤ trace_projected_ad_mul_ad N q d t u ∧ mem_iff_mul_vec_eq N q t + 1 ≤ trace_projected_ad_mul_ad N q d t u ∧ (∀ j ≤ d, packing_bound_sequence N q d t u j ≤ trace_projected_ad_mul_ad N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q)
      (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (x : polynomial_block_index_type N q d),
      (auxiliary_variable_relation R B h_loc_13883 M M₀ sec_103 j₁ j₂ (scaled_pairing_coeff_square_bound N q d t) (prime_weight_term N q t) (packing_parameter_bound_1 N q t) x).totalDegree ≤ trace_projected_ad_mul_ad N q d t u

end ExplicitBounds_1.EffectiveSubspace_1
