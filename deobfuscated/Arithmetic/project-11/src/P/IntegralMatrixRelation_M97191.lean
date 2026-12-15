import P.Kappa10_M79881
import P.Kappa30_M50334
import P.ExistsUniformValuationBoundOfIsAlgebra_M95527
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial _root_.NumberField w_arith

def matrix_entry_polynomial_1 (N q d t : ℕ) (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d
    → Fin q)
    (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) : polynomial_entry_index N q d (kappa5_1 N t) → MvPolynomial (polynomial_index_family_1 N q d (kappa5_1
        N t)) R :=
  matrix_constraint_polynomials R B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa13_1 N q d t) (packing_index_count N q t) (kappa15_1 N q t)

def prime_polynomial_weight_condition (p : ℕ) [Fact p.Prime] (N q d r₁ : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (m k : ℕ)
    (ρ : polynomial_entry_index N q d r₁ → MvPolynomial (polynomial_index_family_1 N q d r₁) R) (τ : polynomial_index_family_1 N q d r₁ → ℝ) (γ : ℕ → ℝ) (g :
        ℕ → ℕ) :
    ℕ → Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d r₁ × Fin d => m) :=
  null (ι := polynomial_index_family_1 N q d r₁ × Fin d) (κ := polynomial_entry_index N q d r₁ × Fin d) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d r₁ × Fin d => m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, x.2)) (ρ
          x.1)) (fun x => τ x.1) γ
    (fun j _ => (∏ i, disjoint_average_norm_dist_bounds p _ _ (X (polynomial_index_sequence j, i))) ^ g j)

def number_field_equation_condition : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], kappa22_1 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N),
    sec_103 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (∏ i, X (polynomial_index_family_1.exists_bounded_degree_map, i) ^ kappa12_1 N q d t * X (polynomial_index_family_1.g, i) ^ kappa16_1 N q d t * X (polynomial_index_family_1.block_mem_lie_algebra_iff, i) ^ ex
                i) ∈
      prime_polynomial_weight_condition p N q d (kappa5_1 N t) σ (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
        (matrix_entry_polynomial_1 N q d t R B h_loc_13883 M M₀ sec_103 j₁ j₂) (polynomial_index_weight N q d t c h') (recursive_height_bound_1 N q d t u h') (recursive_kappa_bound N q d
            t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def integral_matrix_statistic {N q d r₁ : ℕ} (z : polynomial_index_family_1 N q d r₁ → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀
    : ℤ) : ℤ :=
  Algebra.norm ℤ (z polynomial_index_family_1.exists_bounded_degree_map) * Algebra.norm ℤ (z polynomial_index_family_1.g) * Algebra.norm ℤ (z polynomial_index_family_1.block_mem_lie_algebra_iff) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure IntegralMatrixRelation (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_loc_13883 : Fin d → Fin q) (M
    M₀ : ℤ)
    (sec_103 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : polynomial_index_family_1 N q d (kappa5_1 N t) → 𝓞
             F) : Prop where
  rel : ∀ x, eval z (matrix_entry_polynomial_1 N q d t (𝓞 F) B h_loc_13883 M M₀ sec_103 j₁ j₂ x) = 0
  coeff : ∀ x a, translated_modular_norm.lie_hom_of_commutator ((matrix_entry_polynomial_1 N q d t (𝓞 F) B h_loc_13883 M M₀ sec_103 j₁ j₂ x).coeff a) ≤ o
  size : ∀ l, translated_modular_norm.lie_hom_of_commutator (z l) ≤ polynomial_index_weight N q d t c h' l * J
  weight : ∀ l, polynomial_index_weight N q d t c h' l ≤ kappa22_1 N q d t u
  valuation_det_le_of_span : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  valuation_automorphy_factor_le : sec_103 ≤ d
  derivation_criterion_of_generators : j₁ ≠ j₂
  height_data_reindex : ∀ j ≤ d, w_arith.derivation_finset_prod (Algebra.norm ℤ (z (polynomial_index_sequence j))) ≤ (kappa22_1 N q d t u :
          ℝ) * J ∧ 0 ≤ recursive_height_bound_1 N q d t u h' j ∧
    recursive_height_bound_1 N q d t u h' j + 1 / (kappa22_1 N q d t u : ℝ) ≤ recursive_kappa_bound N q d t u j * (w_arith.derivation_finset_prod (Algebra.norm ℤ
        (z (polynomial_index_sequence j))) / J)
  ne : integral_matrix_statistic z B M M₀ ≠ 0
  small : w_arith.derivation_finset_prod (integral_matrix_statistic z B M M₀) ≤ (kappa22_1 N q d t u : ℝ) * J
end Field

def five_parameter_bound_condition (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (h_loc_6440 : InfinitePlace F → Fin q) (arithmetic_parameter_bound_3 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, matrix_row_evaluation B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    finite_place_family_weight T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (matrix_row_evaluation B (h_loc_6440 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (matrix_row_evaluation B (arithmetic_parameter_bound_3 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finite_place_weight_sum T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (cF N q d t u : ℝ) * packing_matrix_height B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) +
        1) < affineHeight_1 ξ →
    ∃ (z : polynomial_index_family_1 N q d (kappa5_1 N t) → 𝓞 F) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), IntegralMatrixRelation N q d t u B h_loc_13883 M M₀ sec_103 j₁ j₂ c' h' ((cF N q d t u :
          ℝ) * packing_matrix_height B) J z

def matrix_entry_polynomial_total_degree_bound : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (polynomial_index_family_1 N q d (kappa5_1 N t)) ≤ kappa22_1 N q d t u ∧ Fintype.card (polynomial_entry_index N q d (kappa5_1 N
        t)) ≤ kappa22_1 N q d t u ∧
    d + 1 ≤ kappa22_1 N q d t u ∧ kappa10_1 N q t + 1 ≤ kappa22_1 N q d t u ∧ (∀ j ≤ d, recursive_kappa_bound N q d t u j ≤ kappa22_1 N q d
        t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ :
        ℤ) (sec_103 : ℕ)
      (j₁ j₂ : Fin N) (x : polynomial_entry_index N q d (kappa5_1 N t)),
      (matrix_entry_polynomial_1 N q d t R B h_loc_13883 M M₀ sec_103 j₁ j₂ x).totalDegree ≤ kappa22_1 N q d t u

def log_discr_le_packing_height_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q N : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)),
    0 ≤ Real.log |(discr F : ℝ)| ∧ 1 + Real.log |(discr F : ℝ)| ≤ packing_matrix_height B

end ExplicitBounds_1.EffectiveSubspace_1
