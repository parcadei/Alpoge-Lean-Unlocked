import P.IntegralAuxiliarySolution_M42423
import P.ColumnMinorPolynomial_M86354
import P.RecursiveDegreeBound_M88377
import P.AdjointComponentWeight_M42929

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def matrix_entry_witt_lift (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (m : ℕ) :
    WittCoordinateLift p (polynomial_block_index_type N q d × Fin d) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => m) :=
  fun x => eval₂ ((WittVector.map C).comp (σ x.2))
    (fun l => exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, x.2))
    (auxiliary_matrix_entry_polynomial N q d t R B h_loc_13883 M M₀ sec_103 j₁ j₂ x.1)

def auxiliary_witt_lift (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    WittCoordinateLift p (Fin N) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => m) :=
  fun j => ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ :
      auxiliary_variable_index_1 N q d × Fin d => m)
    (a b) * exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.y b j, i)

def witt_polynomial_substitution (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => m) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ :
        auxiliary_variable_index_1 N q d × Fin d => m :=
  disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.exists_bounded_degree_map, i)) ^ packing_degree_bound_1 N q d t *
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => m) (auxiliary_witt_lift p N q d m i a) P

def map_matrix_witt (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (i : Fin d)
    (f : Fin q) : Matrix (Fin N) (Fin N) (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) :=
  ((B f).map (σ i))⁻¹
end

def shifted_entry_eq_diagonal_entry (p : ℕ) [Fact p.Prime] (N q d t : ℕ) :
    Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1 :=
  disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (∏ i : Fin d, X (auxiliary_variable_index_1.exists_bounded_degree_map, i) ^ packing_degree_bound_1 N q d t * X (auxiliary_variable_index_1.g, i) ^ packing_polynomial_dimension_bound N q d t)

def auxiliary_variable_degree_profile (p : ℕ) [Fact p.Prime] (N q d t : ℕ)
    (h : Fin d → MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1 :=
  disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (∏ i : Fin d, aeval ![X (auxiliary_variable_index_1.a, i), X (auxiliary_variable_index_1.block_mem_lie_algebra_iff, i)] (h i))

def witt_degree_bound (N q d t : ℕ) : ℕ :=
  (packing_degree_bound_1 N q d t * (lie_derivation_defects N q d t + 1) + polynomial_family_index_bound N q d t + pairing_count N q t + packing_scale N q t + 4) ^ 4

def half_auxiliary_pairing_bound (N q d t u : ℕ) : ℕ := self_pairing_eq_one_of_not_isomorphic N q d t u / 2

def polynomial_system_condition_32 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], self_pairing_eq_one_of_not_isomorphic N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N),
    (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
      (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => packing_count N q t + 1)
    (γ : ℝ), P ∈ weighted_polynomial_subspace p _ _ 1 γ → γ ≤ polynomial_family_index_bound N q d t →
    (∀ f j, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t) N
        (map_matrix_witt p N q d σ B i f)) P ∈
      weighted_polynomial_submodule_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {j}) (kappa9_1 N q t * packing_degree_bound_1 N q d t)) →
    ∃ R' : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1,
      R' ∈ weight_filtration_1 p _ _ 1 (witt_degree_bound N q d t) ∧ R' ∈ weight_filtration_1 p _ _ (fun x => auxiliary_variable_weight_2 N q d t c h' x.1)
          (recursive_packing_degree_estimate N q d t u h' 0 / d) ∧
      witt_polynomial_substitution p N q d t (packing_count N q t + 1) i a P - R' ∈
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
          (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)) * weight_filtration_1 p _ _ 1 (witt_degree_bound N q d t)

def polynomial_specialization_condition_114 : Prop :=
  prime_independence_condition_1 → witt_matrix_weight_bound_after_derivation → ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime],
      self_pairing_eq_one_of_not_isomorphic N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N),
    ¬ (p : ℤ) ∣ M → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
      (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => packing_count N q t + 1)
    (γ : ℝ), P ∈ weighted_polynomial_subspace p _ _ 1 γ → γ ≤ polynomial_family_index_bound N q d t →
    (∀ f j, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t) N
        (map_matrix_witt p N q d σ B i f)) P ∈
      weighted_polynomial_submodule_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {j}) (kappa9_1 N q t * packing_degree_bound_1 N q d t + 1)) →
    witt_polynomial_substitution p N q d t (packing_count N q t + 1) i a P ∈
      (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.exists_scaled_comparison_maps, i)) ^ packing_degree_bound_1 N q d t} ⊔
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
          (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1))) * weight_filtration_1 p _ _ 1 (witt_degree_bound N q d t)

def polynomial_extension_condition_27 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], self_pairing_eq_one_of_not_isomorphic N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N),
    sec_103 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ (h : Fin d → MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ packing_polynomial_dimension_bound N q d t) ∧
    shifted_entry_eq_diagonal_entry p N q d t * auxiliary_variable_degree_profile p N q d t h ∈
      (auxiliary_polynomial_weight p N q d σ (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u) (auxiliary_matrix_entry_polynomial N q d t R B h_loc_13883 M M₀ sec_103 j₁ j₂)
          (auxiliary_variable_weight_2 N q d t c h') (recursive_packing_degree_estimate N q d t u h') (iterated_packing_bound N q d t u) 1 ⊔
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
          (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1))) *
        weight_filtration_1 p _ _ 1 (half_auxiliary_pairing_bound N q d t u)

def witt_shifted_entry_membership_condition : Prop :=
  ∀ (N q d t u : ℕ) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
      (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)
    (x : polynomial_block_index_type N q d) (i : Fin d), 1 ≤ self_pairing_eq_one_of_not_isomorphic N q d t u →
    disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (map ((iterateFrobenius (PrimeLocalAnalysis.padic_matrix_set_transform p) p (packing_count N q t)).comp
                ((WittVector.constantCoeff).comp (σ i)))
              (rename (fun l => (l, i)) (auxiliary_matrix_entry_polynomial N q d t R B h_loc_13883 M M₀ sec_103 j₁ j₂ x))) ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
        (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1))

def polynomial_packing_condition : Prop :=
  exists_weighted_witt_auxiliary_polynomial → prime_independence_condition_1 → witt_matrix_weight_bound_after_derivation → indexed_polynomial_condition_1 → witt_shifted_entry_membership_condition → polynomial_system_condition_32 →
      polynomial_specialization_condition_114 → polynomial_extension_condition_27

def polynomial_support_condition_32 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    (d * (packing_degree_bound_1 N q d t + packing_polynomial_dimension_bound N q d t) : ℕ) +
        4 * (recursive_packing_growth_bound N q d t u (d + 1) + pairing_polynomial_bound N q d t u (d + 1) + packing_polynomial_dimension_bound N q d t + 2) ≤ half_auxiliary_pairing_bound N q d t u ∧
      2 * half_auxiliary_pairing_bound N q d t u ≤ self_pairing_eq_one_of_not_isomorphic N q d t u

def polynomial_lifting_condition_5 : Prop := polynomial_extension_condition_27 → exists_monomial_multiplier_for_membership → polynomial_support_condition_32 → witt_shifted_entry_membership_condition → auxiliary_matrix_entry_weight_condition

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
