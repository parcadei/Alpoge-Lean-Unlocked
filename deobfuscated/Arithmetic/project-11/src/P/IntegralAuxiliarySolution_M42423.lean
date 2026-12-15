import P.SelfPairingEqOneOfNotIsomorphic_M09344
import P.ChartComplexityBound_M65151
import P.IntegralMatrixRelation_M97191

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial _root_.NumberField w_arith

def auxiliary_matrix_entry_polynomial (N q d t : ℕ) (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_loc_13883 : Fin d → Fin q)
    (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) : polynomial_block_index_type N q d → MvPolynomial (auxiliary_variable_index_1 N q d) R :=
  auxiliary_matrix_equations R B h_loc_13883 M M₀ sec_103 j₁ j₂ (lie_derivation_defects N q d t) (fueter_polya_count N q t) (pairing_count N q t) (lie_representation_prod N q t)

def auxiliary_polynomial_weight (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (m k : ℕ)
    (ρ : polynomial_block_index_type N q d → MvPolynomial (auxiliary_variable_index_1 N q d) R) (τ : auxiliary_variable_index_1 N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => m) :=
  null (ι := auxiliary_variable_index_1 N q d × Fin d) (κ := polynomial_block_index_type N q d × Fin d) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, x.2)) (ρ x.1))
          (fun x => τ x.1) γ
    (fun j _ => (∏ i, disjoint_average_norm_dist_bounds p _ _ (X (auxiliary_index_rec j, i))) ^ g j)

def auxiliary_matrix_entry_weight_condition : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], self_pairing_eq_one_of_not_isomorphic N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N),
    sec_103 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (∏ i, X (auxiliary_variable_index_1.exists_bounded_degree_map, i) ^ packing_degree_bound_1 N q d t * X (auxiliary_variable_index_1.g, i) ^ packing_polynomial_dimension_bound N q d t * X (auxiliary_variable_index_1.block_mem_lie_algebra_iff, i) ^ ex i) ∈
      auxiliary_polynomial_weight p N q d σ (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
        (auxiliary_matrix_entry_polynomial N q d t R B h_loc_13883 M M₀ sec_103 j₁ j₂) (auxiliary_variable_weight_2 N q d t c h') (recursive_packing_degree_estimate N q d t u h')
            (iterated_packing_bound N q d t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def integral_matrix_polynomial_bound {N q d : ℕ} (z : auxiliary_variable_index_1 N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z auxiliary_variable_index_1.exists_bounded_degree_map) * Algebra.norm ℤ (z auxiliary_variable_index_1.g) * Algebra.norm ℤ (z auxiliary_variable_index_1.block_mem_lie_algebra_iff) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure IntegralAuxiliarySolution (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_loc_13883 : Fin d → Fin q)
    (M M₀ : ℤ)
    (sec_103 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : auxiliary_variable_index_1 N q d → 𝓞 F) : Prop where
  rel : ∀ x, eval z (auxiliary_matrix_entry_polynomial N q d t (𝓞 F) B h_loc_13883 M M₀ sec_103 j₁ j₂ x) = 0
  coeff : ∀ x a, translated_modular_norm.lie_hom_of_commutator ((auxiliary_matrix_entry_polynomial N q d t (𝓞 F) B h_loc_13883 M M₀ sec_103 j₁ j₂ x).coeff a) ≤ o
  size : ∀ l, translated_modular_norm.lie_hom_of_commutator (z l) ≤ auxiliary_variable_weight_2 N q d t c h' l * J
  weight : ∀ l, auxiliary_variable_weight_2 N q d t c h' l ≤ self_pairing_eq_one_of_not_isomorphic N q d t u
  valuation_det_le_of_span : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  valuation_automorphy_factor_le : sec_103 ≤ d
  derivation_criterion_of_generators : j₁ ≠ j₂
  height_data_reindex : ∀ j ≤ d, w_arith.derivation_finset_prod (Algebra.norm ℤ (z (auxiliary_index_rec j))) ≤ (self_pairing_eq_one_of_not_isomorphic N q d t u : ℝ) * J ∧ 0 ≤
          recursive_packing_degree_estimate N q d t u h' j ∧
    recursive_packing_degree_estimate N q d t u h' j + 1 / (self_pairing_eq_one_of_not_isomorphic N q d t u : ℝ) ≤
        iterated_packing_bound N q d t u j * (w_arith.derivation_finset_prod (Algebra.norm ℤ (z (auxiliary_index_rec j))) / J)
  ne : integral_matrix_polynomial_bound z B M M₀ ≠ 0
  small : w_arith.derivation_finset_prod (integral_matrix_polynomial_bound z B M M₀) ≤ (self_pairing_eq_one_of_not_isomorphic N q d t u : ℝ) * J
end Field

def number_field_polynomial_bound_68 (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
    (packing_count_1 N q t : ℝ) * Real.log (finite_place_finset_weight T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) →
        J / ((u : ℝ) + 1) < affineHeight_1 ξ →
    ∃ (z : auxiliary_variable_index_1 N q d → 𝓞 F) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), IntegralAuxiliarySolution N q d t u B h_loc_13883 M M₀ sec_103 j₁ j₂ c' h'
          ((cF N q d t u : ℝ) * packing_matrix_height B) J z

def number_field_polynomial_condition_12 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (auxiliary_variable_index_1 N q d) ≤ self_pairing_eq_one_of_not_isomorphic N q d t u ∧ Fintype.card (polynomial_block_index_type N q d) ≤ self_pairing_eq_one_of_not_isomorphic N q d t u ∧
    d + 1 ≤ self_pairing_eq_one_of_not_isomorphic N q d t u ∧ packing_count N q t + 1 ≤ self_pairing_eq_one_of_not_isomorphic N q d t u ∧ (∀ j ≤ d, iterated_packing_bound N q d t u j ≤ self_pairing_eq_one_of_not_isomorphic N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ)
        (sec_103 : ℕ)
      (j₁ j₂ : Fin N) (x : polynomial_block_index_type N q d),
      (auxiliary_matrix_entry_polynomial N q d t R B h_loc_13883 M M₀ sec_103 j₁ j₂ x).totalDegree ≤ self_pairing_eq_one_of_not_isomorphic N q d t u

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
