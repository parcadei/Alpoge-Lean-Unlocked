import P.ArithmeticPolynomialSpecialization_M02618
import P.PolynomialHeightBoundsOfSizeConstraint_M35785
import P.CardCommonZerosLeOfNotDvd_M61888

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.DifferentialHypotheses translated_modular_norm
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

variable [Pol_100]

def monomial_evaluation_condition : Prop := weight_filtration_submodule_inclusion → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) →
    ∀ (i : Fin s) (B : Mat_100 (fun _ : κ => n)) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s)) (ana_102 : ℝ),
      3 * period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p 1 B → A ∈ weight_filtration_1 p _ _ 1 ana_102 → k * finrank_adjoin_le_card_of_galois_labels p 1 B + ana_102 < N →
      lattice_polynomial_condition p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl) (map_111 κ n i ⊓ level_operator_lattice_pairs κ n)
        (exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n
          (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (witt_polynomial_lift p n ρ) (monomial B 1)) * A)

def polynomial_zero_condition : Prop := weight_filtration_submodule_inclusion → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s)) (ana_102 : ℝ),
      0 ≤ gg → (gg + 3 * period_point_functional k s) * N < E → A ∈ weight_filtration_1 p _ _ 1 ana_102 → k * (E : ℝ) + ana_102 < N →
      lattice_polynomial_condition p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl)
        (map_111 κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + period_point_functional k s)))
        (exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n (disjoint_average_norm_dist_bounds p _ _ (X (pl i))) ^ E * A)

def witt_monomial_evaluation_condition : Prop := weight_filtration_submodule_inclusion → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι) (N : ℝ),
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


def number_field_polynomial_condition_17 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → CountingScaleBounds ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : PairedCoordinateIndices ι Unit s k) (N : ℝ),
    paired_weight_condition x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    Pol_100.sz k < p → (Pol_100.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (polynomial_scale_index k s (i + 1) N) → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)),
      (∀ a, P a ∈ witt_coordinate_submodule_1 p n k (witt_polynomial_lift p n ρ) τ γ (fun j (_ : Unit) => disjoint_average_norm_dist_bounds p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s), R ∈ weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) (degree_weight_2 k s (i + 1) * N) →
        R ∈ weight_filtration_1 p _ _ 1 (polynomial_weight k s (i + 1) * N) →
        lattice_polynomial_condition p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl) (coordinate_lattice_pair κ n x i)
          ((∏ a, exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def differential_height_criterion : Prop := weight_filtration_submodule_inclusion → arithmetic_growth_condition_1 → monomial_evaluation_membership → monomial_evaluation_condition → polynomial_zero_condition → witt_monomial_evaluation_condition → number_field_polynomial_condition_17

def arithmetic_polynomial_specialization_1 : Prop := number_field_coefficient_condition_7 → weight_filtration_submodule_inclusion → uniform_ternary_bound Pol_100.eq_zero_of_grid_vanishing → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → CountingScaleBounds ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι)
    (x : PairedCoordinateIndices ι Unit s k) (N : ℝ) (dp : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    Pol_100.sz k < p → (Pol_100.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → BoundedSpecialization x dq →
    E.lattice_length_condition (paired_variable_data ι κ Unit n s k x) (lattice_pair_comparison p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl)) dp (1 / (Pol_100.sz k : ℝ)) →
    ∀ i : Fin s, lattice_pair_comparison p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl) (level_lattice_pair κ n i) (coordinate_lattice_pair κ n x i) ≤ degree_weight_3 k s i / Pol_100.sz k

def local_polynomial_criterion : Prop := number_field_coefficient_condition_7 → has_polynomial_parametrization → weight_filtration_submodule_inclusion → uniform_ternary_bound Pol_100.eq_zero_of_grid_vanishing → number_field_polynomial_condition_17 → arithmetic_polynomial_specialization_1 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → CountingScaleBounds ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : PairedCoordinateIndices ι Unit s k) (N : ℝ)
    (dp : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    Pol_100.sz k < p → (Pol_100.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → BoundedSpecialization x dq →
    E.lattice_length_condition (paired_variable_data ι κ Unit n s k x) (lattice_pair_comparison p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl)) dp (1 / (Pol_100.sz k : ℝ)) →
    paired_weight_condition x (fun j _ => g j) τ γ → witt_polynomial_weight_condition p n s k z ρ pl g τ γ

def paired_variable_data_finite : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : PairedCoordinateIndices ι Unit s k),
  finite_variable_condition (paired_variable_data ι κ Unit n s k x)

def polynomial_height_bounds_of_size_constraints : Prop := integral_eval_height_bound → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → CountingScaleBounds ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : PairedCoordinateIndices ι Unit s k),
    (((Q + 1) * Pol_100.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ log_residue_norm (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * Pol_100.sz k : ℕ) : ℝ) * (lie_hom_of_commutator (y l) - e l * Real.log q) ≤ J) →
    (∀ i, integral_polynomial_height_condition k ((Q + 1) * Pol_100.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → paired_weight_condition x (fun j _ => g j) τ γ →
    AdmissibleVertexLabels (paired_variable_data ι κ Unit n s k x) Q J q M (level_operator_entry_1 (s := s) (k := k) n y ρ pl)
      (level_exponent (s := s) (k := k) n e pl)

end w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over
