import P.WeightFiltrationSubmoduleInclusion_M42997
import P.ExistsUniformRelationBounds_M72764

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField ConstantTuple_1
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

def number_field_polynomial_condition_17 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : PairedCoordinateIndices ι Unit s k) (N : ℝ),
    paired_weight_condition x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    constantSizeC_1 k < p → (constantSizeC_1 k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (polynomial_scale_index k s (i + 1) N) → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)),
      (∀ a, P a ∈ witt_coordinate_submodule_1 p n k (witt_polynomial_lift p n ρ) τ γ (fun j (_ : Unit) => disjoint_average_norm_dist_bounds p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s), R ∈ weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) (degree_weight_2 k s (i + 1) * N) →
        R ∈ weight_filtration_1 p _ _ 1 (polynomial_weight k s (i + 1) * N) →
        lattice_polynomial_condition p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl) (coordinate_lattice_pair κ n x i)
          ((∏ a, exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def monomial_evaluation_condition : Prop := weight_filtration_submodule_inclusion → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) → constantSizeC_1 k < p → (constantSizeC_1 k : ℝ) ≤ N →
    ∀ (i : Fin s) (B : Mat_100 (fun _ : κ => n)) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s)) (ana_102 : ℝ),
      3 * period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p 1 B → A ∈ weight_filtration_1 p _ _ 1 ana_102 → k * finrank_adjoin_le_card_of_galois_labels p 1 B + ana_102 < N →
      lattice_polynomial_condition p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl) (map_111 κ n i ⊓ level_operator_lattice_pairs κ n)
        (exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n
          (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (witt_polynomial_lift p n ρ) (monomial B 1)) * A)

def polynomial_zero_condition : Prop := weight_filtration_submodule_inclusion → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι) (N : ℝ),
    constantSizeC_1 k < p → (constantSizeC_1 k : ℝ) ≤ N →
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s)) (ana_102 : ℝ),
      0 ≤ gg → (gg + 3 * period_point_functional k s) * N < E → A ∈ weight_filtration_1 p _ _ 1 ana_102 → k * (E : ℝ) + ana_102 < N →
      lattice_polynomial_condition p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl)
        (map_111 κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + period_point_functional k s)))
        (exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n (disjoint_average_norm_dist_bounds p _ _ (X (pl i))) ^ E * A)

def witt_monomial_evaluation_condition : Prop := weight_filtration_submodule_inclusion → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι) (N : ℝ),
    constantSizeC_1 k < p → (constantSizeC_1 k : ℝ) ≤ N →
    ∀ (i : Fin s) (C : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s)) (bounded_automorphy_condition ana_102 : ℝ),
      0 < (i : ℕ) → C ∈ weight_filtration_1 p _ _ 1 bounded_automorphy_condition → A ∈ weight_filtration_1 p _ _ 1 ana_102 → bounded_automorphy_condition + ana_102 < N →
      ∃ S : Finset (Mat_100 (fun _ : ι => n)), (∀ J ∈ S, finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N ∧
          summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              weight_filtration_1 p _ _ 1 bounded_automorphy_condition ∧
          ∀ i' : Fin s, i' < i → summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i')) (2 * period_point_functional k s * N)) ∧
        lattice_polynomial_condition p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl) (map_111 κ n i) (exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) * A)

def monomial_evaluation_membership : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι), 0 < n → 1 ≤ k → (∀ c, (ρ c).totalDegree ≤ k) →
  (∀ j, j < s → exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n (disjoint_average_norm_dist_bounds p _ _ (X (pl j))) ∈
      weight_filtration_1 p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k) ∧
  ∀ B : Mat_100 (fun _ : κ => n), exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n
      (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (witt_polynomial_lift p n ρ) (monomial B 1)) ∈
    weight_filtration_1 p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k * finrank_adjoin_le_card_of_galois_labels p 1 B)

def differential_height_criterion : Prop := weight_filtration_submodule_inclusion → encoding_polynomial_degree_hypothesis → arithmetic_growth_condition_1 → monomial_evaluation_membership → monomial_evaluation_condition → polynomial_zero_condition → witt_monomial_evaluation_condition → number_field_polynomial_condition_17

end w_arith.AllDegreesForm_1.DifferentialHypotheses
