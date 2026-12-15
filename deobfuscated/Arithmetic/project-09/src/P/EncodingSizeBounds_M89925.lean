import P.CompatibleLevelOperators_M49103
import P.ExistsDvdOfBoxDimension_M16726
import P.CardCommonZerosLeOfNotDvd_M38318
import P.IntegerWittFiltrationLeOfCongr_M35376

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def paired_weight_condition (x : PairedCoordinateIndices ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + assemble_modular_levels k / k ≤ paired_coordinate_weight x l ∧ (paired_coordinate_weight x l : ℝ) ≤ τ l + assemble_modular_levels k / k + 3 / constantSizeC_1 k) ∧
  (∀ i : Fin s, γ i + 2 * assemble_modular_levels k ≤ lift_subspace_1 x i)

open Classical in
def BoundedSpecialization (x : PairedCoordinateIndices ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, degree_weight k s (i + 1) (lift_subspace_1 x i) + tot_100 k s (i + 1) * assemble_modular_levels k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * real_polynomial_complexity_bound k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * real_polynomial_complexity_bound k s (i + 1) (x.2.2.1 i f) ≤ tot_100 k s (i + 1) * (k : ℝ) ^ 2 / 3)

def EncodingSizeBounds (x : PairedCoordinateIndices ι φ s k) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) : Prop :=
  paired_weight_condition x g τ γ ∧ BoundedSpecialization x (fun i f => derivation_finset_prod (eval z (u i f)) / J)

def congruent_at_prime (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop := ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]

def witt_coordinate_submodule_1 (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) (j : ℕ) : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) :=
  weight_filtration_1 p _ _ 1 k ⊓ weight_filtration_1 p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ associated_submodule_2 p _ n k r ⊔ null p _ n k r τ γ U j) * weight_filtration_1 p _ _ 1 k
end

def encoding_polynomial_degree_hypothesis : Prop := ∀ k s : ℕ, 1 ≤ k → s ≤ k →
  degree_weight_3 k s s / constantSizeC_1 k < (period_point_functional k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) ∧ 0 < period_point_functional k s ∧ 2 ≤ period_point_functional k s * constantSizeC_1 k ∧
  polynomial_weight k s 0 < 1 ∧ (∀ d n : ℕ, d ≤ k → n ≤ k → chart_repr_eventually_eq_comp d n k s < constantSizeC_1 k ∧
    (k + 1 : ℝ) * Real.log ((chart_repr_eventually_eq_comp d n k s + 2) * (k + 1)) + 2 ≤ assemble_modular_levels k / k * constantSizeC_1 k ∧
    (k + 2) ^ (2 * k + 2) * ((chart_repr_eventually_eq_comp d n k s + 2) ^ k + 8) ≤ constantSizeC_1 k) ∧
  (4 * k ^ 2 + 2 * k + 1) * k ≤ constantSizeC_1 k ∧
  (k : ℝ) * Real.log (constantSizeC_1 k) + k * Real.log (k + 1) + 2 ≤ constantSizeC_1 k / (12 * (k : ℝ) ^ 3)

def polynomial_reduction_condition_37 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  k < constantSizeC_1 k ∧ ∀ x : PairedCoordinateIndices ι φ s k, (paired_variable_data ι κ φ n s k x).AdmissibleHeightParameters

def polynomial_specialization_condition_11 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (matrix_condition_of_ring_condition : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ matrix_condition_of_ring_condition j f ∧ matrix_condition_of_ring_condition j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * matrix_condition_of_ring_condition j f) →
    ∃ x : PairedCoordinateIndices ι φ s k, paired_weight_condition x g τ γ ∧ BoundedSpecialization x (fun i f => matrix_condition_of_ring_condition i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (constantSizeC_1 k : ℝ) ≤ matrix_condition_of_ring_condition i f)

def evaluation_bound_of_negligible_height : Prop := ∀ (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (x : ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → has_negligible_height k Q J F →
  derivation_finset_prod (eval (fun m => (x m : ℤ)) F) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def polynomial_frame_condition_1 : Prop := evaluation_bound_of_negligible_height → encoding_polynomial_degree_hypothesis → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : PairedCoordinateIndices ι φ s k), (((Q + 1) * constantSizeC_1 k : ℕ) : ℝ) ≤ J →
    packing_polynomial_bounds s k ((Q + 1) * constantSizeC_1 k) J z ρ u g τ γ → paired_weight_condition x g τ γ →
    (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 1 / (constantSizeC_1 k : ℝ) ≤ derivation_finset_prod (eval z (u i f)) / J) →
    (paired_variable_data ι κ φ n s k x).Val Q J (integer_constraint_entry (s := s) (k := k) n z ρ u)

def logarithmic_polynomial_condition : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), (((Q + 1) * constantSizeC_1 k : ℕ) : ℝ) ≤ J → packing_polynomial_bounds s k ((Q + 1) * constantSizeC_1 k) J z ρ u g τ γ →
    ∃ x : PairedCoordinateIndices ι φ s k, (paired_variable_data ι κ φ n s k x).Val Q J (integer_constraint_entry (s := s) (k := k) n z ρ u) ∧ EncodingSizeBounds x J z u g τ γ

def polynomial_elimination_condition_11 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : PairedCoordinateIndices ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ),
    paired_weight_condition x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    constantSizeC_1 k < p → (constantSizeC_1 k : ℝ) ≤ N → N ^ 3 ≤ p → congruent_at_prime p n y' (integer_constraint_entry (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (polynomial_scale_index k s (i + 1) N) → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)),
      (∀ a, P a ∈ witt_coordinate_submodule_1 p n k (fun c => aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ c)) τ γ
          (fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s), R ∈ weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) (degree_weight_2 k s (i + 1) * N) →
        R ∈ weight_filtration_1 p _ _ 1 (polynomial_weight k s (i + 1) * N) →
        ∃ h : (∏ a, exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ uniform_projective_property p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N,
          (⟨_, h⟩ : uniform_projective_property p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N) ∈ dual_lattice_submodule p (summand_degree ι κ φ n s) N y' (coordinate_lattice_pair κ n x i)

def exists_rational_representation : Prop := exists_dvd_of_box_dimension → integer_witt_filtration_le_of_congr → card_common_zeros_le_of_not_dvd → encoding_polynomial_degree_hypothesis → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (x : PairedCoordinateIndices ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ) (dp : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    constantSizeC_1 k < p → (constantSizeC_1 k : ℝ) ≤ N → N ^ 3 ≤ p → congruent_at_prime p n y' (integer_constraint_entry (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → BoundedSpecialization x dq →
    (paired_variable_data ι κ φ n s k x).prime_coordinate_estimate_2 p N y' dp →
    ∀ i : Fin s, bounded_complexity_of_uniform_implication p (summand_degree ι κ φ n s) N y' (level_lattice_pair κ n i) (coordinate_lattice_pair κ n x i) ≤ degree_weight_3 k s i / constantSizeC_1 k

def polynomial_elimination_uniformity : Prop := exists_dvd_of_box_dimension → term_presentation_condition → integer_witt_filtration_le_of_congr → card_common_zeros_le_of_not_dvd → polynomial_elimination_condition_11 → exists_rational_representation → encoding_polynomial_degree_hypothesis → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : PairedCoordinateIndices ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ) (dp : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    constantSizeC_1 k < p → (constantSizeC_1 k : ℝ) ≤ N → N ^ 3 ≤ p → congruent_at_prime p n y' (integer_constraint_entry (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → BoundedSpecialization x dq →
    (paired_variable_data ι κ φ n s k x).prime_coordinate_estimate_2 p N y' dp →
    paired_weight_condition x g τ γ → weighted_polynomial_family n s k p z ρ u g τ γ

end w_arith.ConstantTuple_1
