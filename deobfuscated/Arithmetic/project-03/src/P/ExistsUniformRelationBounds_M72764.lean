import P.EncodingSizeBounds_M89925

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime] (N : ℝ)

def lattice_atlas_compatible (y : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ) (w : BoundedLatticePairs (SevenIndexConstraint (CompatibleLevelOperators ι κ φ s) (analytic_ideal_condition_1 ι s (derivation_pairing ι n s k))))
    (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ uniform_projective_property p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N, (⟨Q, h⟩ : uniform_projective_property p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N) ∈ dual_lattice_submodule p _ N y w

variable (n) in
def extend_relation_term (i : Fin s) (v : RelationTerm (fun _ : ι => n)) : RelationTerm (summand_degree ι κ φ n s) := ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
def summand_algebra_map (i : Fin s) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s) :=
  rename (extend_relation_term (κ := κ) (φ := φ) n i)
def summand_level_hypotheses : WittCoordinateLift p (CompatibleLevelOperators ι κ φ s) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s)) := exists_universal_support_polynomial p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p)
def exists_uniform_relation_bounds (i : Fin s) : WittCoordinateLift p ι (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s)) :=
  fun l => summand_level_hypotheses (κ := κ) (φ := φ) (n := n) p (.inl l) - summand_level_hypotheses (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))
end

def arithmetic_growth_condition_1 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : PairedCoordinateIndices ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    paired_weight_condition x g τ γ → (constantSizeC_1 k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)),
    (m : ℝ) ≤ tot_100 k s (i + 1) * N → (∀ a, P a ∈ weight_filtration_1 p _ _ 1 k ⊓ weight_filtration_1 p _ _ τ (γ i)) →
    ∀ R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s), R ∈ weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) (degree_weight_2 k s (i + 1) * N) →
      (∏ a, exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        weight_filtration p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun l => (paired_coordinate_weight_1 κ x i l : ℝ)) (degree_weight k s (i + 1) (lift_subspace_1 x i) * N)

def witt_evaluation_of_elimination : Prop := integer_witt_filtration_le_of_congr → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
    constantSizeC_1 k < p → (constantSizeC_1 k : ℝ) ≤ N → congruent_at_prime p n y' (integer_constraint_entry (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : Mat_100 (fun _ : κ => n)) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s)) (ana_102 : ℝ),
      3 * period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p 1 B → A ∈ weight_filtration_1 p _ _ 1 ana_102 → k * finrank_adjoin_le_card_of_galois_labels p 1 B + ana_102 < N →
      lattice_atlas_compatible p N y' (map_111 κ n i ⊓ level_operator_lattice_pairs κ n) (exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n
        (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (fun c => aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ c))
          (monomial B 1)) * A)

def lattice_compatibility_of_initial_term_power : Prop := integer_witt_filtration_le_of_congr → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    constantSizeC_1 k < p → (constantSizeC_1 k : ℝ) ≤ N → congruent_at_prime p n y' (integer_constraint_entry (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s)) (ana_102 : ℝ),
      0 ≤ gg → (gg + 3 * period_point_functional k s) * N < E → A ∈ weight_filtration_1 p _ _ 1 ana_102 → k * (E : ℝ) + ana_102 < N →
      lattice_atlas_compatible p N y' (map_111 κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + period_point_functional k s)))
        (exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n (disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def lattice_compatibility_of_monomial_remainder : Prop := integer_witt_filtration_le_of_congr → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ),
    constantSizeC_1 k < p → (constantSizeC_1 k : ℝ) ≤ N → congruent_at_prime p n y' (integer_constraint_entry (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s)) (bounded_automorphy_condition ana_102 : ℝ),
      0 < (i : ℕ) → C ∈ weight_filtration_1 p _ _ 1 bounded_automorphy_condition → A ∈ weight_filtration_1 p _ _ 1 ana_102 → bounded_automorphy_condition + ana_102 < N →
      ∃ S : Finset (Mat_100 (fun _ : ι => n)), (∀ J ∈ S, finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N ∧
          summand_algebra_map (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈ weight_filtration_1 p _ _ 1 bounded_automorphy_condition ∧
          ∀ i' : Fin s, i' < i → summand_algebra_map (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈
              weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i')) (2 * period_point_functional k s * N)) ∧
        lattice_atlas_compatible p N y' (map_111 κ n i) (exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, summand_algebra_map (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) * A)

def uniform_polynomial_relation_condition : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n (disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      weight_filtration_1 p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k) ∧
  ∀ B : Mat_100 (fun _ : κ => n), exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n
      (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (fun c => aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ c)) (monomial B 1)) ∈
    weight_filtration_1 p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k * finrank_adjoin_le_card_of_galois_labels p 1 B)

def elimination_condition_of_polynomial_size : Prop := integer_witt_filtration_le_of_congr → encoding_polynomial_degree_hypothesis → arithmetic_growth_condition_1 → uniform_polynomial_relation_condition → witt_evaluation_of_elimination → lattice_compatibility_of_initial_term_power → lattice_compatibility_of_monomial_remainder → polynomial_elimination_condition_11

end w_arith.ConstantTuple_1
