module

public import P.SumGoodMultiplicities_M97024
public import P.ExistsIndependentConfiguration_M31428
public import P.ParameterCountLe_M28351
public import P.DifferentialBoundOfChartPower_M85688
public import P.FermionicVacuumRelations_M55193
import P.DifferentialMembershipIff_M46599
import P.CoreHypotheses_M44056

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure EncodingSizeIdentities (𝓛 : FiniteAdditiveEncoding) (V : Val) (DifferentialGeneratingSystem : Frame) (p : FiniteCountingParameters)
    (y k₀ k₁ r h h₀ x h_loc_12373 c₁ c m monodromy_sup g m₁ m₃ b w complex_transform : ℕ) : Prop where
  hr : r = 1 + k₀ + (𝓛.H + 1) * k₁ + 1 + (𝓛.H + 1) * p.f670928
  hh : h = h₀ * 2 ^ 𝓛.T + 1
  H0 : DifferentialGeneratingSystem.H 0 = h
  H1 : DifferentialGeneratingSystem.H (1 + k₀ + (𝓛.H + 1) * k₁) = h
  H2 : DifferentialGeneratingSystem.H (r - 1) = h
  Hw : ∀ j, DifferentialGeneratingSystem.H j < 2 ^ w
  ok : V.AffineRelationSystem DifferentialGeneratingSystem.D 0 r
  evr_100 : card V.WeightedColumnData * 2 ^ V.a ≤ 2 ^ b
  blm_100 : 2 * DifferentialGeneratingSystem.D < 2 ^ b
  cells : 𝓛.H + 1 ≤ 2 ^ 𝓛.b
  adjoint_relation_of_local_coordinates : 10 ^ 8 ≤ 𝓛.T
  derivation_pairing : 𝓛.b ≤ 𝓛.T
  x1 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.has_scaled_derivative_denominators + 1) + (h_loc_12373 + 1) * (card 𝓛.integer_index + 1)) * 𝓛.T ^ 5 ≤ x
  deformed_anticommutator : x ≤ 2 ^ 𝓛.T
  faces : p.S ≤ card 𝓛.AuxiliaryHypotheses
  size : 20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * (p.s + card 𝓛.AuxiliaryHypotheses) +
    10 ^ 4 * 2 ^ 𝓛.l * ((h_loc_12373 + 𝓛.l + 𝓛.H + 2) * card 𝓛.integer_index + (𝓛.l + 2) * card 𝓛.finite_family_3) ≤ complex_transform
  tez_100 : (10 ^ 5 * (complex_transform + 2 ^ b) * (b + 1) ^ 3 + 1) * 2 ^ (b + 𝓛.T) + DifferentialGeneratingSystem.D < 2 ^ w
  operator_family_lipschitz_bound : 10 ^ 7 * (10 ^ 5 * (complex_transform + 2 ^ b) * (b + 1) ^ 4 + r * (𝓛.T + r + 1) * (w + r + 1) + h₀ + card 𝓛.PadicComplexValuation + 𝓛.T) ≤ y
  quadratic_sum_le_dyadic : 3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * p.α + 𝓛.T ≤ 2 ^ (𝓛.l + 1) * 𝓛.skew_adjoint_of_hermitian_contraction
  c1 : h / DifferentialGeneratingSystem.D + 1 ≤ c₁
  g1 : (𝓛.k₀ + card 𝓛.finite_family_3 * 2 ^ (𝓛.l + 1) + card 𝓛.integer_index * 2 ^ 𝓛.l) * 2 ^ 𝓛.T ≤ g
  card_budget_le : card 𝓛.complex_parameter_condition_1 * (card 𝓛.EvenHeightInequalities * 2 ^ (𝓛.l + 1) + monodromy_sup) * 2 ^ 𝓛.T + m₃ ≤ m₁
  height_mul_size_le : (𝓛.H + 3) * (g + m₁) ≤ c
  auxiliary_index_lower_bound : (m + p.cm) * 2 ^ 𝓛.T + h / DifferentialGeneratingSystem.D + 1 ≤ m₃
  height_budget_le : (𝓛.H + 4) * (g + m₃) + DifferentialGeneratingSystem.s ≤ h
  acc : 64 * r * 2 ^ (card 𝓛.integer_index * 2 ^ 𝓛.l * 2 ^ 𝓛.T) ≤ 2 ^ DifferentialGeneratingSystem.s
  local_exponent_sum_sub_correction : 4 * r * (2 * (DifferentialGeneratingSystem.D * h) + 1) ^ r * 2 ^ ((𝓛.k₀ + card 𝓛.finite_family_3 * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) *
    (h + r + card 𝓛.integer_index * 2 ^ 𝓛.l * 2 ^ 𝓛.T + 9) < 2 ^ DifferentialGeneratingSystem.Δ

section
open is_polynomial_degree_bound
variable {𝓛 : FiniteAdditiveEncoding} {V : Val} {DifferentialGeneratingSystem : Frame} {p : FiniteCountingParameters} {y k₀ k₁ r h h₀ x h_loc_12373 c₁ c m monodromy_sup g m₁ m₃ b w complex_transform : ℕ}
  (n : EncodingSizeIdentities 𝓛 V DifferentialGeneratingSystem p y k₀ k₁ r h h₀ x h_loc_12373 c₁ c m monodromy_sup g m₁ m₃ b w complex_transform)
include n

private lemma EncodingSizeIdentities.exists_modular_valuation_family (hψ : 𝓛.LaurentSeriesSpecialization) (hn : 𝓛.finite_family_bound_1 h_loc_12373)
    {PolarizedPeriodData : Fin (𝓛.H + 1) → (modular_matrix_space 𝓛.T → 𝓛.IterateGrowthBounds ⊕ Bool × 𝓛.AuxiliaryHypotheses → F) → DifferentialHeightData}
    (hB : ∀ j, differential_height_functional_condition (p.s + card 𝓛.AuxiliaryHypotheses) p.α (PolarizedPeriodData j)) :
    ∃ U : (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) → DifferentialHeightData, @has_prescribed_valuation_exponents Val.aeval_zero_of_universal_vanishing _ _ y U ∧ ∀ IntegralFieldRealization : AdmissibleIndexSplitting 𝓛 x, ∃ δ : encoding_index 𝓛, ∀ xl real_coordinates,
      local_derivation_defect_le DifferentialGeneratingSystem.H 1 (exists_nonzero_generators_with_one h * U (orbit_matrix_kernel δ xl real_coordinates)) = algebraic_independent_of_adjoin_eq_top (xl = real_coordinates) / 2 +
        local_derivation_defect_le DifferentialGeneratingSystem.H r (exists_nonzero_generators_with_one h * IntegralFieldRealization.gram_form_eq_quadratic_of_sum (differential_membership_iff δ) (fun j z a b => PolarizedPeriodData j (polynomial_matrix_induction_step z a b)) xl real_coordinates) := by
  have h_loc_23357 := (parameter_count_le hψ hn n.cells n.adjoint_relation_of_local_coordinates n.derivation_pairing n.x1 n.deformed_anticommutator PolarizedPeriodData hB).mono n.size le_rfl fun _ _ => rfl
  obtain ⟨Ψ, hΨ, com_102⟩ := binary_height_recursion_bound (by rw [n.hr]; omega) (n.H0.trans n.hh) (n.H2.trans n.H0.symm) n.Hw n.tez_100
    (by have := n.blm_100; omega) (finite_family_of_chart_power n.ok n.evr_100 n.blm_100 h_loc_23357)
  obtain ⟨U, hU, hδ⟩ := modular_matrix_contraction_bound (h₀ := h₀) (y := y) hΨ n.quadratic_sum_le_dyadic (by
    have h1 := n.operator_family_lipschitz_bound
    have h2 := n.adjoint_relation_of_local_coordinates
    rw [mul_assoc _ _ (b + 1), ← pow_succ, show 3 + 1 = 4 from rfl]
    omega)
  refine ⟨U, hU, fun IntegralFieldRealization => (hδ IntegralFieldRealization).imp fun δ H xl real_coordinates => ?_⟩
  have h0 := single_period_mul_eq_div (H := DifferentialGeneratingSystem.H) (by rw [n.H0, n.hh]; omega)
  have h1 := com_102 IntegralFieldRealization (orbit_matrix_kernel δ xl real_coordinates)
  simp only [orbit_kernel_pair_formula, matrix_kernel_coordinates, ite_true, one_ne_zero, ite_false] at h1
  rw [n.H0] at h0 h1
  rw [H, exists_nonzero_generators_with_one, h0, Int.cast_add, h1, n.hh, pow_succ]
  by_cases q : xl = real_coordinates
  · simp [q]; field_simp
  · simp [q]

private lemma EncodingSizeIdentities.split {E : (𝓛.differential_family_bound → F) → DifferentialHeightData} (hψ : 𝓛.LaurentSeriesSpecialization) {U : (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) → DifferentialHeightData} {IntegralFieldRealization : AdmissibleIndexSplitting 𝓛 x}
    (H : ∀ L : (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) → DifferentialHeightData, (∀ z, LieSupportProjector 0 1 (L z)) → ∑ z, isi_100 DifferentialGeneratingSystem.D (L z) ≤ 2 ^ c₁ →
      congruent_at_prime (2 * k₀ / 2 ^ DifferentialGeneratingSystem.s) (local_derivation_defect_le DifferentialGeneratingSystem.H 1 (∑ z, L z * U z))
        (local_derivation_defect_le DifferentialGeneratingSystem.H (1 + k₀) (∑ z, L z * ∑ κ, algebraic_independent_of_adjoin_eq_top (IntegralFieldRealization.good κ) * (IntegralFieldRealization.exists_bounded_multiplicities κ).val E (𝓛.indexed_lattice_pair z))))
    (δ : encoding_index 𝓛) (xl real_coordinates : 𝓛.Adj_101) :
    congruent_at_prime (2 * k₀ / 2 ^ DifferentialGeneratingSystem.s) (local_derivation_defect_le DifferentialGeneratingSystem.H 1 (exists_nonzero_generators_with_one h * U (orbit_matrix_kernel δ xl real_coordinates))) (local_derivation_defect_le DifferentialGeneratingSystem.H (1 + k₀)
      (exists_nonzero_generators_with_one h * IntegralFieldRealization.gram_form_eq_quadratic_of_sum (differential_membership_iff δ) (fun _ z a b => 𝓛.one_le_valuation_of_integral_ratios (indexed_height_data E) z * algebraic_independent_of_adjoin_eq_top (a = b)) xl real_coordinates)) := by
  have h1 := H (fun z => algebraic_independent_of_adjoin_eq_top (z = orbit_matrix_kernel δ xl real_coordinates) * exists_nonzero_generators_with_one h) (fun z => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (generator_lie_support h)) (by
    rw [Fintype.sum_eq_single (orbit_matrix_kernel δ xl real_coordinates) fun z hz => by simp [hz]]
    simpa using height_pow_bound_mono (generator_norm_le DifferentialGeneratingSystem.chain_degree_pos h) n.c1)
  simp only [mul_assoc, sum_indicator_eq_mul] at h1
  have hl := matrix_kernel_coordinates δ xl real_coordinates 0
  have hr := matrix_kernel_coordinates δ xl real_coordinates 1
  simp only [ite_true, one_ne_zero, ite_false] at hl hr
  rw [sum_good_multiplicities IntegralFieldRealization hψ n.cells, orbit_kernel_pair_formula] at h1
  change congruent_at_prime _ _ (local_derivation_defect_le _ _ (_ * IntegralFieldRealization.gram_form_eq_quadratic_of_sum _ _ (𝓛.mat_110 0 _) (𝓛.mat_110 1 _))) at h1
  rwa [hl, hr] at h1
end

open is_polynomial_degree_bound in
theorem finite_encoding_criterion {𝓛 : FiniteAdditiveEncoding} {V : Val} {DifferentialGeneratingSystem : Frame} {p : FiniteCountingParameters} {y k₀ k₁ r h h₀ x h_loc_12373 c₁ c m monodromy_sup g m₁ m₃ b w complex_transform : ℕ}
    (n : EncodingSizeIdentities 𝓛 V DifferentialGeneratingSystem p y k₀ k₁ r h h₀ x h_loc_12373 c₁ c m monodromy_sup g m₁ m₃ b w complex_transform) {E : (𝓛.differential_family_bound → F) → DifferentialHeightData} (hψ : 𝓛.LaurentSeriesSpecialization)
    (hn : 𝓛.finite_family_bound_1 h_loc_12373) (hE : ∀ z, isi_100 DifferentialGeneratingSystem.D (E z) ≤ 2 ^ monodromy_sup ∧ LieSupportProjector 0 (1 + k₀) (E z))
    (paired_bounds_of_iterate_le : ∀ f : (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) → DifferentialHeightData, @has_prescribed_valuation_exponents Val.aeval_zero_of_universal_vanishing _ _ y f →
      ∃ IntegralFieldRealization : AdmissibleIndexSplitting 𝓛 x, ∀ L : (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) → DifferentialHeightData, (∀ z, LieSupportProjector 0 1 (L z)) → ∑ z, isi_100 DifferentialGeneratingSystem.D (L z) ≤ 2 ^ c₁ →
        congruent_at_prime (2 * k₀ / 2 ^ DifferentialGeneratingSystem.s) (local_derivation_defect_le DifferentialGeneratingSystem.H 1 (∑ z, L z * f z))
          (local_derivation_defect_le DifferentialGeneratingSystem.H (1 + k₀) (∑ z, L z * ∑ κ, algebraic_independent_of_adjoin_eq_top (IntegralFieldRealization.good κ) * (IntegralFieldRealization.exists_bounded_multiplicities κ).val E (𝓛.indexed_lattice_pair z))))
    (cells : ∀ j : Fin (𝓛.H + 1),
      differential_counting_bound DifferentialGeneratingSystem 𝓛 E h (1 + k₀ + j * k₁) k₁ c m (1 + k₀ + (𝓛.H + 1) * k₁ + 1) r p) : False := by
  choose mid h_loc_17074 hmid h_loc_11661 using cells
  have hj : ∀ (j : Fin (𝓛.H + 1)) (k : ℕ), j * k + k ≤ (𝓛.H + 1) * k := fun j k => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k j.2
  have hr := n.hr
  choose PolarizedPeriodData hB h_le_952 h_arg_8268 using fun j : Fin (𝓛.H + 1) =>
    (h_loc_11661 j (1 + k₀ + (𝓛.H + 1) * k₁ + 1 + j * p.f670928) (by omega) (by have := hj j p.f670928; omega)).generic_point_degree_comparison 𝓛.AuxiliaryHypotheses n.faces
  obtain ⟨U, hU, hδ⟩ := n.exists_modular_valuation_family hψ hn hB
  obtain ⟨IntegralFieldRealization, h_le_7967⟩ := paired_bounds_of_iterate_le U hU
  obtain ⟨δ, hδ⟩ := hδ IntegralFieldRealization
  have g1 := n.g1
  have card_budget_le := n.card_budget_le
  have auxiliary_index_lower_bound := n.auxiliary_index_lower_bound
  have height_budget_le := n.height_budget_le
  rw [add_mul] at g1 auxiliary_index_lower_bound
  have h_le_1206 : m * 2 ^ 𝓛.T + p.cm * 2 ^ 𝓛.T ≤ m₃ := le_of_add_le_left (le_of_add_le_left auxiliary_index_lower_bound)
  have hΓ : card 𝓛.ConvexEquivariantParametrization ≤ 2 ^ g := card_convex_parametrization.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hS : card 𝓛.Adj_101 ≤ 2 ^ g := card_adjoint_orbit_approximation.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hh : (𝓛.H + 3) * (g + m₃) + m₃ + DifferentialGeneratingSystem.s ≤ h := by
    rw [show 𝓛.H + 4 = 𝓛.H + 3 + 1 from rfl, add_mul (𝓛.H + 3)] at height_budget_le; omega
  have h_loc_1768 : ∀ j z (a b : modular_matrix_space 𝓛.T → 𝓛.AuxiliaryHypotheses → F), isi_100 DifferentialGeneratingSystem.D (mid j z * algebraic_independent_of_adjoin_eq_top (a = b)) ≤ 2 ^ m₃ := fun j z a b =>
    admissible_product_le_pow (height_pow_bound_mono (hmid j z).1 (by omega)) (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _)
  have h_loc_22062 : ∀ j z (a b : modular_matrix_space 𝓛.T → 𝓛.AuxiliaryHypotheses → F), LieSupportProjector 0 (1 + k₀ + j.1 * k₁ + k₁) (mid j z * algebraic_independent_of_adjoin_eq_top (a = b)) :=
    fun j z a b => (hmid j z).2.mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928
  have h_loc_18457 := frame_kernel_iterate IntegralFieldRealization (differential_membership_iff δ) h (r := r) (fun j => diagonal_indicator_congr (h_loc_17074 j)) (by omega) (by omega)
    (fun j z a b => (indexed_height_support_projector (fun z => (hE z).2) z).mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928) h_loc_22062
    (fun j z a b => admissible_product_le_pow (height_pow_bound_mono (indexed_height_card_le (fun z => (hE z).1) z) (by omega)) (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _))
    (fun j z a b => height_pow_bound_mono (h_loc_1768 j z a b) (by omega)) (by omega) hΓ hS n.height_mul_size_le
  have pure := orbit_parameter_card_bound IntegralFieldRealization (differential_membership_iff δ) h (i := 1 + k₀ + (𝓛.H + 1) * k₁) (by omega)
    (fun j z a b => (h_loc_22062 j z a b).mono le_rfl (by have := hj j k₁; omega)) h_loc_1768 (by omega) hΓ hS
    (by rw [n.H1]; omega)
  have h_loc_23600 := frame_kernel_iterate IntegralFieldRealization (differential_membership_iff δ) h (r := r) (fun j => h_arg_8268 j ((𝓛.H + 3) * (g + m₃)) (by omega)) (by omega)
    hr.ge (fun j z a b => (h_loc_22062 j z a b).mono le_rfl (by have := hj j k₁; omega)) (fun j z a b => (h_le_952 j _).2) h_loc_1768
    (fun j z a b => height_pow_bound_mono (h_le_952 j _).1 (by omega)) (by omega) hΓ hS le_rfl
  rw [← hr] at h_loc_23600
  obtain ⟨A, hA, ha, hc⟩ := square_corner_bounds_comp (r := r) (fun xl real_coordinates => hδ xl real_coordinates ▸ n.split hψ h_le_7967 δ xl real_coordinates) h_loc_18457 pure h_loc_23600
    (by omega)
  refine prime_congruence_error_bound (R := 4 * r * (2 * (DifferentialGeneratingSystem.D * h) + 1) ^ r * card 𝓛.ConvexEquivariantParametrization) card_adjoint_orbit_approximation A (hA.trans ?_) ha hc n.acc
    (card_convex_parametrization (𝓛 := 𝓛) ▸ n.local_exponent_sum_sub_correction)
  have hk : (((𝓛.H + 1) * k₁ : ℕ) : ℝ) + ((𝓛.H + 1) * p.f670928 : ℕ) ≤ 2 * r := by exact_mod_cast (by omega)
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hk (by unfold Frame.ρ; positivity)).trans_eq ?_
  unfold Frame.ρ
  push_cast
  ring

end
end Ari_102.PolynomialEliminationData
