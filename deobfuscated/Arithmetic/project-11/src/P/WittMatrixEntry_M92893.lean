import P.IntegralMatrixRelation_M97191
import P.ColumnMinorPolynomial_M86354
import P.RecursiveDegreeBound_M88377
import P.MatrixWittCoordinates_M78864
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def witt_matrix_entry (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R)
    (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (m : ℕ) :
    WittCoordinateLift p (polynomial_entry_index N q d (kappa5_1 N t) × Fin d) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin
        d => m) :=
  fun x => eval₂ ((WittVector.map C).comp (σ x.2))
    (fun l => exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, x.2))
    (matrix_entry_polynomial_1 N q d t R B h_loc_13883 M M₀ sec_103 j₁ j₂ x.1)

def polynomial_witt_coordinate_lift (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    WittCoordinateLift p (Fin N) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => m) :=
  fun j => ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1
      N t) × Fin d => m)
    (a b) * exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.y b j, i)

def padic_polynomial_family (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => m) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N
        t) × Fin d => m :=
  disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.exists_bounded_degree_map, i)) ^ kappa12_1 N q d t *
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => m) (polynomial_witt_coordinate_lift p N q d t m i a) P

def witt_matrix_image (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (i : Fin d)
    (f : Fin q) : Matrix (Fin N) (Fin N) (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) :=
  ((B f).map (σ i))⁻¹
end

def polynomial_index_bounds (p : ℕ) [Fact p.Prime] (N q d t : ℕ) :
    Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1 :=
  disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (∏ i : Fin d, X (polynomial_index_family_1.exists_bounded_degree_map, i) ^ kappa12_1 N q d t * X (polynomial_index_family_1.g, i) ^ kappa16_1 N q
          d t)

def polynomial_index_bounds_1 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (h : Fin d → MvPolynomial (Fin 2)
    (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1 :=
  disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (∏ i : Fin d, aeval ![X (polynomial_index_family_1.a, i), X (polynomial_index_family_1.block_mem_lie_algebra_iff, i)] (h i))

def kappa_sum_fourth_power (N q d t : ℕ) : ℕ :=
  (kappa12_1 N q d t * (kappa13_1 N q d t + 1) + kappa14_1 N q d t + kappa15_1 N q t + kappa20_1 N q t + 4) ^ 4

def half_kappa_bound (N q d t u : ℕ) : ℕ := kappa22_1 N q d t u / 2

def witt_matrix_filtered_approximation : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], kappa22_1 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N),
    (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ :
      Fin N => kappa10_1 N q t + 1)
    (γ : ℝ), P ∈ weighted_polynomial_subspace p _ _ 1 γ → γ ≤ kappa14_1 N q d t →
    (∀ f j, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N (witt_matrix_image p N q d σ B i
        f)) P ∈
      weighted_polynomial_submodule_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {j}) (kappa9_1 N q t * kappa12_1 N q d t)) →
    ∃ R' : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1,
      R' ∈ weight_filtration_1 p _ _ 1 (kappa_sum_fourth_power N q d t) ∧ R' ∈ weight_filtration_1 p _ _ (fun x => polynomial_index_weight N q d t c h' x.1) (recursive_height_bound_1 N
          q d t u h' 0 / d) ∧
      padic_polynomial_family p N q d t (kappa10_1 N q t + 1) i a P - R' ∈
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
          (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1)) * weight_filtration_1 p _ _ 1 (kappa_sum_fourth_power N q d t)

def polynomial_degree_condition_10 : Prop :=
  weighted_atlas_submodule_membership → ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact
      p.Prime], kappa22_1 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N),
    ¬ (p : ℤ) ∣ M → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ :
      Fin N => kappa10_1 N q t + 1)
    (γ : ℝ), P ∈ weighted_polynomial_subspace p _ _ 1 γ → γ ≤ kappa14_1 N q d t →
    (∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ kappa5_1 N t) →
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (witt_monomial_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N e)
          (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N (witt_matrix_image p N q d σ B i
              f)) P) ∈
        weighted_atlas_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N ((kappa9_1 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - kappa8_1 N q) *
            kappa12_1 N q d t +
          (kappa10_1 N q t + 1) * (kappa5_1 N t + 1))) →
    padic_polynomial_family p N q d t (kappa10_1 N q t + 1) i a P ∈
      (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.exists_scaled_comparison_maps, i)) ^ kappa12_1 N q d t} ⊔
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
          (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1))) * weight_filtration_1 p _ _ 1 (kappa_sum_fourth_power N q d t)

def multivariate_polynomial_conclusion : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], kappa22_1 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N),
    sec_103 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ (h : Fin d → MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ kappa16_1 N q d t) ∧
    polynomial_index_bounds p N q d t * polynomial_index_bounds_1 p N q d t h ∈
      (prime_polynomial_weight_condition p N q d (kappa5_1 N t) σ (kappa10_1 N q t + 1) (kappa22_1 N q d t u) (matrix_entry_polynomial_1 N q d t R B h_loc_13883 M M₀ sec_103
          j₁ j₂)
          (polynomial_index_weight N q d t c h') (recursive_height_bound_1 N q d t u h') (recursive_kappa_bound N q d t u) 1 ⊔
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
          (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1))) *
        weight_filtration_1 p _ _ 1 (half_kappa_bound N q d t u)

def witt_matrix_polynomial_atlas_condition : Prop :=
  ∀ (N q d t u : ℕ) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector
      p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)
    (x : polynomial_entry_index N q d (kappa5_1 N t)) (i : Fin d), 1 ≤ kappa22_1 N q d t u →
    disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (map ((iterateFrobenius (PrimeLocalAnalysis.padic_matrix_set_transform p) p (kappa10_1 N q t)).comp
                ((WittVector.constantCoeff).comp (σ i)))
              (rename (fun l => (l, i)) (matrix_entry_polynomial_1 N q d t R B h_loc_13883 M M₀ sec_103 j₁ j₂ x))) ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
        (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1))

def mv_polynomial_conclusion_of_atlas : Prop :=
  polynomial_relation_condition_128 → weighted_atlas_submodule_membership → witt_matrix_weight_bound_after_derivation → indexed_polynomial_condition_1 → witt_matrix_polynomial_atlas_condition
      → witt_matrix_filtered_approximation → polynomial_degree_condition_10 →
      multivariate_polynomial_conclusion

def polynomial_coefficient_condition_11 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    (d * (kappa12_1 N q d t + kappa16_1 N q d t) : ℕ) +
        4 * (recursive_packing_bound N q d t u (d + 1) + kappa19_1 N q d t u (d + 1) + kappa16_1 N q d t + 2) ≤ half_kappa_bound N q d t u ∧
      2 * half_kappa_bound N q d t u ≤ kappa22_1 N q d t u

def number_field_equation_of_polynomial_atlas : Prop := multivariate_polynomial_conclusion → exists_monomial_multiplier_for_membership → polynomial_coefficient_condition_11 → witt_matrix_polynomial_atlas_condition → number_field_equation_condition

end ExplicitBounds_1.EffectiveSubspace_1
