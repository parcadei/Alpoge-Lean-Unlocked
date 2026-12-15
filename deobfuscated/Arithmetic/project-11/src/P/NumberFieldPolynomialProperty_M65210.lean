import P.PolynomialSizeBounds_M71072
import P.CoordinateIncidenceEntry_M58491

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.FinitePolynomialData
open w_arith w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)
open w_arith.E

variable [Pol_100]

def number_field_polynomial_property : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], Pol_100.eq_zero_of_grid_vanishing d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
        (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : Pol_101 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ weight_filtration_1 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ Pol_100.eq_zero_of_grid_vanishing d n M) →
        Q ∈ weight_filtration_submodule dep K (integer_witt_lift p K fun l => eval ω (Ξ l)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ weight_filtration_submodule dep K (integer_witt_lift p K fun l => eval z (Ξ l)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ'

def padic_atlas_monomial_condition : Prop := ArithmeticGrowth.filtration_comparison_of_congruence → ∀ (ι κ φ : Type) [Fintype ι] [Fintype
    κ] [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : ArithmeticGrowth.FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k) → ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s → ℤ), (∀ c, (ρ
        c).totalDegree ≤ k) →
    ArithmeticGrowth.integer_array_compatible p n y' (ArithmeticGrowth.pointed_extension_substitution (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : Mat_100
        (fun _ : κ => n)) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s)) (ana_102 : ℝ),
      3 * ArithmeticGrowth.real_place_factor_1 k s * N < finrank_adjoin_le_card_of_galois_labels p 1 B → A ∈ weight_filtration_1 p _ _ 1 ana_102 → k * finrank_adjoin_le_card_of_galois_labels p 1 B + ana_102 < N →
      ArithmeticGrowth.finite_ball_condition_1 p N y' (coordinate_lattice_pairs κ n i ⊓ ArithmeticGrowth.bounded_parameter_pairs κ n) (ArithmeticGrowth.padic_atlas_map
          (κ := κ) (φ := φ) (s := s) p n
        (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (fun c => aeval (exists_universal_support_polynomial p (fun _ : ι => n)
            (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ c))
          (monomial B 1)) * A)

def coordinate_lattice_finite_ball_condition : Prop := ArithmeticGrowth.filtration_comparison_of_congruence → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ]
    [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : ArithmeticGrowth.FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k) → ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s → ℤ), (∀ j, j <
        s → ∀ f, (u j f).totalDegree ≤ k) →
    ArithmeticGrowth.integer_array_compatible p n y' (ArithmeticGrowth.pointed_extension_substitution (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s))
        (ana_102 : ℝ),
      0 ≤ gg → (gg + 3 * ArithmeticGrowth.real_place_factor_1 k s) * N < E → A ∈ weight_filtration_1 p _ _ 1 ana_102 → k * (E : ℝ) + ana_102 <
          N →
      ArithmeticGrowth.finite_ball_condition_1 p N y' (coordinate_lattice_pairs κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg
          + ArithmeticGrowth.real_place_factor_1 k s)))
        (ArithmeticGrowth.padic_atlas_map (κ := κ) (φ := φ) (s := s) p n (disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map
            (Int.castRingHom _)
            (u i f))) ^ E * A)

def polynomial_lift_condition_3 : Prop := ArithmeticGrowth.filtration_comparison_of_congruence → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ]
    [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : ArithmeticGrowth.FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k) → ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s → ℤ),
    ArithmeticGrowth.integer_array_compatible p n y' (ArithmeticGrowth.pointed_extension_substitution (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s)) (bounded_automorphy_condition ana_102 : ℝ),
      0 < (i : ℕ) → C ∈ weight_filtration_1 p _ _ 1 bounded_automorphy_condition → A ∈ weight_filtration_1 p _ _ 1 ana_102 → bounded_automorphy_condition + ana_102 < N →
      ∃ S : Finset (Mat_100 (fun _ : ι => n)), (∀ J ∈ S, finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * ArithmeticGrowth.real_place_factor_1 k s * N ∧
          ArithmeticGrowth.coordinate_polynomial_atlas (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p)
                (fun _ : ι => n) (ArithmeticGrowth.indexed_witt_lift_2 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈ weight_filtration_1 p _ _ 1 bounded_automorphy_condition ∧
          ∀ i' : Fin s, i' < i → ArithmeticGrowth.coordinate_polynomial_atlas (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p)
              J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p)
                (fun _ : ι => n) (ArithmeticGrowth.indexed_witt_lift_2 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈
              weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (ArithmeticGrowth.level_indices κ i')) (2 * ArithmeticGrowth.real_place_factor_1 k s * N)) ∧
        ArithmeticGrowth.finite_ball_condition_1 p N y' (coordinate_lattice_pairs κ n i) (ArithmeticGrowth.padic_atlas_map (κ := κ) (φ := φ) (s := s)
            p n C * A -
          ∑ J ∈ S, ArithmeticGrowth.coordinate_polynomial_atlas (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p)
                (fun _ : ι => n) (ArithmeticGrowth.indexed_witt_lift_2 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) * A)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def indexed_polynomial_growth (x : indexed_polynomial_data ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + ArithmeticGrowth.degree_constant_3 k / k ≤ coordinate_norm x l ∧ (coordinate_norm x l : ℝ) ≤ τ l +
      ArithmeticGrowth.degree_constant_3 k / k + 3 / Pol_100.sz k) ∧
  (∀ i : Fin s, γ i + 2 * ArithmeticGrowth.degree_constant_3 k ≤ indexed_coordinate_weight x i)

open Classical in
def indexed_direction_condition (x : indexed_polynomial_data ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, ArithmeticGrowth.weighted_degree_scale k s (i + 1) (indexed_coordinate_weight x i) + ArithmeticGrowth.polynomial_weight_1 k s (i + 1) *
      ArithmeticGrowth.degree_constant_3 k ≤
      ∑ f ∈ Finset.univ.filter
          (fun f => x.2.2.2 i f = true), dq i f * ArithmeticGrowth.polynomial_family_evaluation_bound_1 k s (i + 1)
          (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * ArithmeticGrowth.polynomial_family_evaluation_bound_1 k s (i + 1) (x.2.2.1 i f) ≤ ArithmeticGrowth.polynomial_weight_1 k s (i + 1) *
          (k : ℝ) ^ 2 / 3)
end

def polynomial_degree_condition_14 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      RelationCountingBound ι κ φ n s k →
  k < Pol_100.sz k ∧ ∀ x : indexed_polynomial_data ι φ s k, (finite_variables_of_polynomial ι κ φ n s k x).AdmissibleHeightParameters

def polynomial_bound_statement : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ),
    Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (matrix_condition_of_ring_condition : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧
      τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ matrix_condition_of_ring_condition j f ∧ matrix_condition_of_ring_condition j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f,
        g j f * matrix_condition_of_ring_condition j f) →
    ∃ x : indexed_polynomial_data ι φ s k, indexed_polynomial_growth x g τ γ ∧ indexed_direction_condition x (fun i f => matrix_condition_of_ring_condition i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (Pol_100.sz k : ℝ) ≤ matrix_condition_of_ring_condition i f)

def polynomial_coefficient_condition_7 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      RelationCountingBound ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : indexed_polynomial_data ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : ArithmeticGrowth.FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k) → ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s → ℤ),
    indexed_polynomial_growth x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    Pol_100.sz k < p → (Pol_100.sz k : ℝ) ≤ N → N ^ 3 ≤ p → ArithmeticGrowth.integer_array_compatible p n y'
        (ArithmeticGrowth.pointed_extension_substitution (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (ArithmeticGrowth.filtration_cutoff k s (i + 1) N) → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (fun _ : ι => n)),
      (∀ a, P a ∈ ArithmeticGrowth.relation_filtration_submodule p n k
          (fun c => aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ c)) τ γ
          (fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s), R ∈ weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero
          (ArithmeticGrowth.level_indices κ i)) (ArithmeticGrowth.coefficient_growth_factor_1 k s
          (i + 1) * N) →
        R ∈ weight_filtration_1 p _ _ 1 (ArithmeticGrowth.filtration_exponent k s (i + 1) * N) →
        ∃ h : (∏ a, ArithmeticGrowth.padic_atlas_map (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ uniform_projective_property p
            (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s)
            (PrimeLocalAnalysis.padic_matrix_set_transform p) N,
          (⟨_, h⟩ : uniform_projective_property p (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N) ∈ dual_lattice_submodule p
              (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s) N y'
              (indexed_lattice_pair_1 κ n x i)

def polynomial_interpolation_condition_1 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : indexed_polynomial_data ι φ s k) (p : ℕ) [Fact p.Prime]
      (N : ℝ),
    indexed_polynomial_growth x g τ γ → (Pol_100.sz k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (fun _ : ι => n)),
    (m : ℝ) ≤ ArithmeticGrowth.polynomial_weight_1 k s (i + 1) * N → (∀ a, P a ∈ weight_filtration_1 p _ _ 1 k ⊓ weight_filtration_1 p _ _ τ (γ i)) →
    ∀ R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s), R ∈ weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero
        (ArithmeticGrowth.level_indices κ i)) (ArithmeticGrowth.coefficient_growth_factor_1 k s
        (i + 1) * N) →
      (∏ a, ArithmeticGrowth.padic_atlas_map (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        weight_filtration p (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                (fun l => (prime_family_norm κ x i l : ℝ)) (ArithmeticGrowth.weighted_degree_scale k s
                (i + 1) (indexed_coordinate_weight x i) * N)

def weighted_filtration_condition_1 : Prop := ArithmeticGrowth.filtration_comparison_of_congruence → polynomial_interpolation_condition_1 →
    ArithmeticGrowth.polynomial_weight_condition → padic_atlas_monomial_condition →
    coordinate_lattice_finite_ball_condition → polynomial_lift_condition_3 → polynomial_coefficient_condition_7

def polynomial_relation_condition_52 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (x : indexed_polynomial_data ι φ s k), 1 ≤ k →
  ∀ l, (finite_variables_of_polynomial ι κ φ n s k x).τ l ≤ 1

def polynomial_height_condition_41 : Prop := ArithmeticGrowth.monomial_count_condition → ∀ (ι κ φ : Type) [Fintype ι] [Fintype
    κ] [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      RelationCountingBound ι κ φ n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ)
      (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : indexed_polynomial_data ι φ s k),
    (((Q + 1) * Pol_100.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ derivation_finset_prod (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * Pol_100.sz k : ℕ) : ℝ) * (derivation_finset_prod
        (y l) - e l * Real.log q) ≤ J) →
    (∀ i, has_negligible_height k ((Q + 1) * Pol_100.sz k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) →
        indexed_polynomial_growth x g τ γ →
    AdmissibleExponentData (finite_variables_of_polynomial ι κ φ n s k x) Q J q (PolynomialSpecialization_23.coordinate_incidence_entry (s := s) (k := k) n y w
        ρ pl) (PolynomialSpecialization_23.tower_exponent (s := s) (k :=
        k) n e pl)

end ExplicitBounds_1.FinitePolynomialData
