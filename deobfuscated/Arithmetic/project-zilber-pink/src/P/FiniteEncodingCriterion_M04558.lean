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
  operator_family_lipschitz_bound : 10 ^ 7 * (10 ^ 5 * (complex_transform + 2 ^ b) * (b + 1) ^ 4 + r * (𝓛.T + r + 1) * (w + r + 1) + h₀ +
    card 𝓛.PadicComplexValuation + 𝓛.T) ≤ y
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
variable {𝓛 : FiniteAdditiveEncoding} {V : Val} {DifferentialGeneratingSystem : Frame} {p : FiniteCountingParameters}
  {y k₀ k₁ r h h₀ x h_loc_12373 c₁ c m monodromy_sup g m₁ m₃ b w complex_transform : ℕ}
  (n : EncodingSizeIdentities 𝓛 V DifferentialGeneratingSystem p y k₀ k₁ r h h₀ x h_loc_12373 c₁ c m monodromy_sup g m₁ m₃ b w complex_transform)
include n

private lemma EncodingSizeIdentities.exists_modular_valuation_family (hψ : 𝓛.LaurentSeriesSpecialization) (hn : 𝓛.finite_family_bound_1 h_loc_12373)
    {PolarizedPeriodData : Fin (𝓛.H + 1) → (modular_matrix_space 𝓛.T → 𝓛.IterateGrowthBounds ⊕ Bool × 𝓛.AuxiliaryHypotheses → F) → DifferentialHeightData}
    (hB : ∀ j, differential_height_functional_condition (p.s + card 𝓛.AuxiliaryHypotheses) p.α (PolarizedPeriodData j)) :
    ∃ U : (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) → DifferentialHeightData, @has_prescribed_valuation_exponents Val.aeval_zero_of_universal_vanishing _ _ y U ∧ ∀ IntegralFieldRealization : AdmissibleIndexSplitting 𝓛 x, ∃ δ : encoding_index 𝓛, ∀ xl real_coordinates,
      local_derivation_defect_le DifferentialGeneratingSystem.H 1 (exists_nonzero_generators_with_one h * U (orbit_matrix_kernel δ xl real_coordinates)) = algebraic_independent_of_adjoin_eq_top (xl = real_coordinates) / 2 +
        local_derivation_defect_le DifferentialGeneratingSystem.H r (exists_nonzero_generators_with_one h * IntegralFieldRealization.gram_form_eq_quadratic_of_sum (differential_membership_iff δ) (fun j z a b => PolarizedPeriodData j (polynomial_matrix_induction_step z a b)) xl real_coordinates) := by
  obtain ⟨Ψ, hΨ, h_loc_9708⟩ := binary_height_recursion_bound (H := DifferentialGeneratingSystem.H) (h₀ := h₀) (w := w) (by rw [n.hr]; omega)
    (n.H0.trans n.hh) (n.H2.trans n.H0.symm) n.Hw n.tez_100 (by have := n.blm_100; omega)
    (finite_family_of_chart_power n.ok n.evr_100 n.blm_100 ((parameter_count_le (c := h_loc_12373) hψ hn n.cells n.adjoint_relation_of_local_coordinates n.derivation_pairing n.x1 n.deformed_anticommutator PolarizedPeriodData hB).mono
      n.size le_rfl fun _ _ => rfl))
  obtain ⟨U, hU, log_104⟩ := modular_matrix_contraction_bound (h₀ := h₀) (y := y) hΨ n.quadratic_sum_le_dyadic
    (by
      have := n.operator_family_lipschitz_bound; have := n.adjoint_relation_of_local_coordinates
      rw [show 10 ^ 5 * (complex_transform + 2 ^ b) * (b + 1) ^ 3 * (b + 1) =
        10 ^ 5 * (complex_transform + 2 ^ b) * (b + 1) ^ 4 by ring]
      omega)
  refine ⟨U, hU, fun IntegralFieldRealization => ?_⟩
  obtain ⟨δ, hδ⟩ := log_104 IntegralFieldRealization
  refine ⟨δ, fun xl real_coordinates => ?_⟩
  have hs : exists_nonzero_generators_with_one h = tripotent_period_estimate (Finsupp.single 0 (DifferentialGeneratingSystem.H 0 : ℤ)) := by rw [n.H0]; rfl
  rw [hδ, hs, single_period_mul_eq_div (by rw [n.H0, n.hh]; omega), ← hs]
  push_cast
  rw [h_loc_9708, matrix_kernel_coordinates, matrix_kernel_coordinates, if_pos rfl, if_neg one_ne_zero, orbit_kernel_pair_formula, ← hs, n.H0, n.hh,
    pow_succ]
  by_cases hx : xl = real_coordinates <;> simp [hx] <;> field_simp <;> ring

private lemma EncodingSizeIdentities.split {E : (𝓛.differential_family_bound → F) → DifferentialHeightData} (hψ : 𝓛.LaurentSeriesSpecialization) {U : (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) → DifferentialHeightData}
    {IntegralFieldRealization : AdmissibleIndexSplitting 𝓛 x}
    (H : ∀ L : (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) → DifferentialHeightData, (∀ z, LieSupportProjector 0 1 (L z)) → ∑ z, isi_100 DifferentialGeneratingSystem.D (L z) ≤ 2 ^ c₁ →
      congruent_at_prime (2 * k₀ / 2 ^ DifferentialGeneratingSystem.s) (local_derivation_defect_le DifferentialGeneratingSystem.H 1 (∑ z, L z * U z))
        (local_derivation_defect_le DifferentialGeneratingSystem.H (1 + k₀) (∑ z, L z * ∑ κ, algebraic_independent_of_adjoin_eq_top (IntegralFieldRealization.good κ) * (IntegralFieldRealization.exists_bounded_multiplicities κ).val E (𝓛.indexed_lattice_pair z))))
    (δ : encoding_index 𝓛) (xl real_coordinates : 𝓛.Adj_101) :
    congruent_at_prime (2 * k₀ / 2 ^ DifferentialGeneratingSystem.s) (local_derivation_defect_le DifferentialGeneratingSystem.H 1 (exists_nonzero_generators_with_one h * U (orbit_matrix_kernel δ xl real_coordinates))) (local_derivation_defect_le DifferentialGeneratingSystem.H (1 + k₀)
      (exists_nonzero_generators_with_one h * IntegralFieldRealization.gram_form_eq_quadratic_of_sum (differential_membership_iff δ) (fun _ z a b => 𝓛.one_le_valuation_of_integral_ratios (indexed_height_data E) z * algebraic_independent_of_adjoin_eq_top (a = b)) xl real_coordinates)) := by
  have hL := H (fun z => algebraic_independent_of_adjoin_eq_top (z = orbit_matrix_kernel δ xl real_coordinates) * exists_nonzero_generators_with_one h)
    (fun z => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (generator_lie_support h))
    (by
      rw [Finset.sum_eq_single (orbit_matrix_kernel δ xl real_coordinates) (fun z _ hz => by simp [indicator_eq_zero_of_not hz]) (by simp)]
      simpa using height_pow_bound_mono (generator_norm_le DifferentialGeneratingSystem.chain_degree_pos h) n.c1)
  simp only [mul_assoc, sum_indicator_eq_mul] at hL
  rw [sum_good_multiplicities IntegralFieldRealization hψ n.cells E] at hL
  have e (s : F) : (fun g p => 𝓛.indexed_lattice_pair (orbit_matrix_kernel δ xl real_coordinates) (g, .inl p.1) (Fin.cons s p.2)) =
      if s = 0 then xl else real_coordinates := matrix_kernel_coordinates δ xl real_coordinates s
  rwa [e, e, if_pos rfl, if_neg one_ne_zero] at hL
end

open is_polynomial_degree_bound in
theorem finite_encoding_criterion {𝓛 : FiniteAdditiveEncoding} {V : Val} {DifferentialGeneratingSystem : Frame} {p : FiniteCountingParameters}
    {y k₀ k₁ r h h₀ x h_loc_12373 c₁ c m monodromy_sup g m₁ m₃ b w complex_transform : ℕ}
    (n : EncodingSizeIdentities 𝓛 V DifferentialGeneratingSystem p y k₀ k₁ r h h₀ x h_loc_12373 c₁ c m monodromy_sup g m₁ m₃ b w complex_transform) {E : (𝓛.differential_family_bound → F) → DifferentialHeightData}
    (hψ : 𝓛.LaurentSeriesSpecialization)
    (hn : 𝓛.finite_family_bound_1 h_loc_12373) (hE : ∀ z, isi_100 DifferentialGeneratingSystem.D (E z) ≤ 2 ^ monodromy_sup ∧ LieSupportProjector 0 (1 + k₀) (E z))
    (paired_bounds_of_iterate_le : ∀ f : (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) → DifferentialHeightData, @has_prescribed_valuation_exponents Val.aeval_zero_of_universal_vanishing _ _ y f →
      ∃ IntegralFieldRealization : AdmissibleIndexSplitting 𝓛 x, ∀ L : (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) → DifferentialHeightData, (∀ z, LieSupportProjector 0 1 (L z)) →
        ∑ z, isi_100 DifferentialGeneratingSystem.D (L z) ≤ 2 ^ c₁ →
        congruent_at_prime (2 * k₀ / 2 ^ DifferentialGeneratingSystem.s) (local_derivation_defect_le DifferentialGeneratingSystem.H 1 (∑ z, L z * f z))
          (local_derivation_defect_le DifferentialGeneratingSystem.H (1 + k₀) (∑ z, L z * ∑ κ, algebraic_independent_of_adjoin_eq_top (IntegralFieldRealization.good κ) * (IntegralFieldRealization.exists_bounded_multiplicities κ).val E (𝓛.indexed_lattice_pair z))))
    (cells : ∀ j : Fin (𝓛.H + 1),
      differential_counting_bound DifferentialGeneratingSystem 𝓛 E h (1 + k₀ + j * k₁) k₁ c m (1 + k₀ + (𝓛.H + 1) * k₁ + 1) r p) : False := by
  unfold differential_counting_bound at cells
  choose mid hR hM hB using cells
  have hj (j : Fin (𝓛.H + 1)) k : j * k + k ≤ (𝓛.H + 1) * k := by nlinarith [j.2]
  have := n.auxiliary_index_lower_bound; have := n.card_budget_le; have := n.height_budget_le; have := Nat.zero_le (h / DifferentialGeneratingSystem.D); have := n.hr
  have h_loc_11024 := fun j : Fin (𝓛.H + 1) => (hB j (1 + k₀ + (𝓛.H + 1) * k₁ + 1 + j * p.f670928)
    (Nat.le_add_right _ _) (by have := hj j p.f670928; omega)).generic_point_degree_comparison 𝓛.AuxiliaryHypotheses n.faces
  choose PolarizedPeriodData h_le_6021 h_le_952 h_subset_119 using h_loc_11024
  obtain ⟨U, hU, h_mem_1269⟩ := n.exists_modular_valuation_family hψ hn h_le_6021
  obtain ⟨IntegralFieldRealization, h_le_7967⟩ := paired_bounds_of_iterate_le U hU
  obtain ⟨δ, hδ⟩ := h_mem_1269 IntegralFieldRealization
  have hT := Nat.mul_le_mul (Nat.le_add_right m p.cm) (le_refl (2 ^ 𝓛.T))
  have hT' := Nat.mul_le_mul (Nat.le_add_left p.cm m) (le_refl (2 ^ 𝓛.T))
  have neg_three_quarters_lt_im : (𝓛.H + 4) * (g + m₃) = (𝓛.H + 3) * (g + m₃) + (g + m₃) := by ring
  have hg : card 𝓛.ConvexEquivariantParametrization ≤ 2 ^ g :=
    card_convex_parametrization ▸ Nat.pow_le_pow_right two_pos
      ((Nat.mul_le_mul (Nat.le_add_right _ _) le_rfl).trans n.g1)
  have hS : card 𝓛.Adj_101 ≤ 2 ^ g :=
    card_adjoint_orbit_approximation ▸ Nat.pow_le_pow_right two_pos
      ((Nat.mul_le_mul (Nat.le_add_left _ _) le_rfl).trans n.g1)
  have nm : ∀ k, m * 2 ^ 𝓛.T ≤ k → ∀ j z (a b : modular_matrix_space 𝓛.T → 𝓛.AuxiliaryHypotheses → F),
      isi_100 DifferentialGeneratingSystem.D (mid j z * algebraic_independent_of_adjoin_eq_top (a = b)) ≤ 2 ^ k := fun k hk j z a b =>
    admissible_product_le_pow (height_pow_bound_mono (hM j z).1 hk) (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _)
  obtain ⟨A, h_le_3989, h_loc_23078, h_loc_13737⟩ := square_corner_bounds_comp (r := r)
    (fun xl real_coordinates => by have := n.split hψ h_le_7967 δ xl real_coordinates; rwa [hδ, n.hr] at this)
    (frame_kernel_iterate IntegralFieldRealization (differential_membership_iff δ) h (r := r) (fun j => diagonal_indicator_congr (hR j)) (by omega) (by omega)
      (fun j z a b => (indexed_height_support_projector (fun z => (hE z).2) z).mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928)
      (fun j z a b => (hM j z).2.mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928)
      (fun j z a b => admissible_product_le_pow (height_pow_bound_mono (indexed_height_card_le (fun z => (hE z).1) z) (by omega))
        (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _)) (nm _ (by omega)) (by omega) hg hS n.height_mul_size_le)
    (orbit_parameter_card_bound IntegralFieldRealization (differential_membership_iff δ) h (by omega)
      (fun j z a b => ((hM j z).2.mono le_rfl (by have := hj j k₁; omega)).mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928)
      (nm m₃ (by omega)) (by omega) hg hS (by rw [n.H1]; omega))
    (frame_kernel_iterate IntegralFieldRealization (differential_membership_iff δ) h (fun j => h_subset_119 j ((𝓛.H + 3) * (g + m₃)) (by omega)) (by omega) n.hr.ge
      (fun j z a b => ((hM j z).2.mono le_rfl (by have := hj j k₁; omega)).mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928)
      (fun j z a b => (h_le_952 j _).2)
      (nm m₃ (by omega))
      (fun j z a b => height_pow_bound_mono (h_le_952 j _).1 (by omega)) (by omega) hg hS le_rfl)
    (by omega)
  refine prime_congruence_error_bound card_adjoint_orbit_approximation A (h_le_3989.trans ?_) h_loc_23078 h_loc_13737 n.acc n.local_exponent_sum_sub_correction
  unfold Frame.ρ; rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right (c := 2 * (r : ℝ)) (by norm_cast; omega)
    (by positivity)).trans (le_of_eq ?_)
  rw [card_convex_parametrization]; push_cast; ring
end
end Ari_102.PolynomialEliminationData
