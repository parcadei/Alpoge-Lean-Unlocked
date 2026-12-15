import P.PolynomialSizeBounds_M20063
import P.LevelOperatorEntry_M54061

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)
open w_arith.E w_arith.E.finsupp_integer_weight_compatibility

variable [Pol_100]

def card_common_zeros_le_of_not_dvd : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], Pol_100.eq_zero_of_grid_vanishing d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : Pol_101 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ weight_filtration_1 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ Pol_100.eq_zero_of_grid_vanishing d n M) →
        Q ∈ weight_filtration_submodule dep K (integer_witt_lift p K fun l => eval ω (Ξ l)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ weight_filtration_submodule dep K (integer_witt_lift p K fun l => eval z (Ξ l)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ'

def witt_evaluation_of_elimination : Prop := integer_witt_filtration_le_of_congr → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
    congruent_at_prime p n y' (integer_constraint_entry (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : Mat_100 (fun _ : κ => n)) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s)) (ana_102 : ℝ),
      3 * period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p 1 B → A ∈ weight_filtration_1 p _ _ 1 ana_102 → k * finrank_adjoin_le_card_of_galois_labels p 1 B + ana_102 < N →
      lattice_atlas_compatible p N y' (map_111 κ n i ⊓ level_operator_lattice_pairs κ n) (exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n
        (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (fun c => aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ c))
          (monomial B 1)) * A)

def lattice_compatibility_of_initial_term_power : Prop := integer_witt_filtration_le_of_congr → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    congruent_at_prime p n y' (integer_constraint_entry (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s)) (ana_102 : ℝ),
      0 ≤ gg → (gg + 3 * period_point_functional k s) * N < E → A ∈ weight_filtration_1 p _ _ 1 ana_102 → k * (E : ℝ) + ana_102 < N →
      lattice_atlas_compatible p N y' (map_111 κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + period_point_functional k s)))
        (exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n (disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def lattice_compatibility_of_monomial_remainder : Prop := integer_witt_filtration_le_of_congr → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ),
    congruent_at_prime p n y' (integer_constraint_entry (s := s) (k := k) n z ρ u) →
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


section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def paired_weight_condition (x : PairedCoordinateIndices ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + assemble_modular_levels k / k ≤ paired_coordinate_weight x l ∧ (paired_coordinate_weight x l : ℝ) ≤ τ l + assemble_modular_levels k / k + 3 / Pol_100.sz k) ∧
  (∀ i : Fin s, γ i + 2 * assemble_modular_levels k ≤ lift_subspace_1 x i)

open Classical in
def BoundedSpecialization (x : PairedCoordinateIndices ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, degree_weight k s (i + 1) (lift_subspace_1 x i) + tot_100 k s (i + 1) * assemble_modular_levels k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * real_polynomial_complexity_bound k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * real_polynomial_complexity_bound k s (i + 1) (x.2.2.1 i f) ≤ tot_100 k s (i + 1) * (k : ℝ) ^ 2 / 3)
end

def polynomial_reduction_condition_37 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → CountingScaleBounds ι κ φ n s k →
  k < Pol_100.sz k ∧ ∀ x : PairedCoordinateIndices ι φ s k, (paired_variable_data ι κ φ n s k x).AdmissibleHeightParameters

def polynomial_specialization_condition_11 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (matrix_condition_of_ring_condition : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ matrix_condition_of_ring_condition j f ∧ matrix_condition_of_ring_condition j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * matrix_condition_of_ring_condition j f) →
    ∃ x : PairedCoordinateIndices ι φ s k, paired_weight_condition x g τ γ ∧ BoundedSpecialization x (fun i f => matrix_condition_of_ring_condition i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (Pol_100.sz k : ℝ) ≤ matrix_condition_of_ring_condition i f)

def polynomial_elimination_condition_11 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → CountingScaleBounds ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : PairedCoordinateIndices ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ),
    paired_weight_condition x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    Pol_100.sz k < p → (Pol_100.sz k : ℝ) ≤ N → N ^ 3 ≤ p → congruent_at_prime p n y' (integer_constraint_entry (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (polynomial_scale_index k s (i + 1) N) → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)),
      (∀ a, P a ∈ witt_coordinate_submodule_1 p n k (fun c => aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ c)) τ γ
          (fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s), R ∈ weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) (degree_weight_2 k s (i + 1) * N) →
        R ∈ weight_filtration_1 p _ _ 1 (polynomial_weight k s (i + 1) * N) →
        ∃ h : (∏ a, exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ uniform_projective_property p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N,
          (⟨_, h⟩ : uniform_projective_property p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N) ∈ dual_lattice_submodule p (summand_degree ι κ φ n s) N y' (coordinate_lattice_pair κ n x i)

def exists_rational_representation : Prop := exists_dvd_of_box_dimension → integer_witt_filtration_le_of_congr → card_common_zeros_le_of_not_dvd → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → CountingScaleBounds ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (x : PairedCoordinateIndices ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ) (dp : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    Pol_100.sz k < p → (Pol_100.sz k : ℝ) ≤ N → N ^ 3 ≤ p → congruent_at_prime p n y' (integer_constraint_entry (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → BoundedSpecialization x dq →
    (paired_variable_data ι κ φ n s k x).prime_coordinate_estimate_2 p N y' dp →
    ∀ i : Fin s, bounded_complexity_of_uniform_implication p (summand_degree ι κ φ n s) N y' (level_lattice_pair κ n i) (coordinate_lattice_pair κ n x i) ≤ degree_weight_3 k s i / Pol_100.sz k

def polynomial_elimination_uniformity : Prop := exists_dvd_of_box_dimension → term_presentation_condition → integer_witt_filtration_le_of_congr → card_common_zeros_le_of_not_dvd → polynomial_elimination_condition_11 → exists_rational_representation → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → CountingScaleBounds ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : PairedCoordinateIndices ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ) (dp : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    Pol_100.sz k < p → (Pol_100.sz k : ℝ) ≤ N → N ^ 3 ≤ p → congruent_at_prime p n y' (integer_constraint_entry (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → BoundedSpecialization x dq →
    (paired_variable_data ι κ φ n s k x).prime_coordinate_estimate_2 p N y' dp →
    paired_weight_condition x g τ γ → weighted_polynomial_family n s k p z ρ u g τ γ

def arithmetic_growth_condition_1 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : PairedCoordinateIndices ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    paired_weight_condition x g τ γ → (Pol_100.sz k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)),
    (m : ℝ) ≤ tot_100 k s (i + 1) * N → (∀ a, P a ∈ weight_filtration_1 p _ _ 1 k ⊓ weight_filtration_1 p _ _ τ (γ i)) →
    ∀ R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s), R ∈ weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) (degree_weight_2 k s (i + 1) * N) →
      (∏ a, exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        weight_filtration p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun l => (paired_coordinate_weight_1 κ x i l : ℝ)) (degree_weight k s (i + 1) (lift_subspace_1 x i) * N)

def elimination_condition_of_polynomial_size : Prop := integer_witt_filtration_le_of_congr → arithmetic_growth_condition_1 → uniform_polynomial_relation_condition → witt_evaluation_of_elimination → lattice_compatibility_of_initial_term_power → lattice_compatibility_of_monomial_remainder → polynomial_elimination_condition_11

def paired_variable_tau_le_one : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : PairedCoordinateIndices ι φ s k), 1 ≤ k →
  ∀ l, (paired_variable_data ι κ φ n s k x).τ l ≤ 1

def admissible_exponents_for_level_operator : Prop := evaluation_bound_of_negligible_height → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → CountingScaleBounds ι κ φ n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : PairedCoordinateIndices ι φ s k),
    (((Q + 1) * Pol_100.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ derivation_finset_prod (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * Pol_100.sz k : ℕ) : ℝ) * (derivation_finset_prod (y l) - e l * Real.log q) ≤ J) →
    (∀ i, has_negligible_height k ((Q + 1) * Pol_100.sz k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) → paired_weight_condition x g τ γ →
    AdmissibleExponentData (paired_variable_data ι κ φ n s k x) Q J q (level_operator_entry (s := s) (k := k) n y w ρ pl) (level_operator_exponent (s := s) (k := k) n e pl)

end w_arith.ConstantTuple_1.PolynomialCoordinates_4
