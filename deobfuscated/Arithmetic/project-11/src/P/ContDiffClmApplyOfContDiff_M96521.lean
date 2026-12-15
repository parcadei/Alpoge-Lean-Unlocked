import P.ScaleJPos_M93290
import P.WeightedSumOnCountFibre_M95182

open scoped NNReal
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

section
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A}

private theorem subspace_filtration_bound (U : A.M.Sub Unit) : weighted_atlas_transform.is_bounded_integral_filtration (Mri_100.algebraic_independent_of_adjoin_eq_top U : A.M.F) 1 := by
  refine ⟨fun a => ?_, Mri_100.step_eq_top_of_nonpos U (by norm_num),
    Mri_100.step_eq_bot_of_one_lt U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_nonpos
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [Mri_100.single_step_apply, h₀, h₁]

private theorem derivation_nat_smul (N : ℕ) (y : A.M.F) :
    d.D ((N : ℝ≥0) • y) = N * d.D y := by
  simpa using d.density_shift_smul (N : ℝ≥0) 0 y

private theorem neg_step_degree_le_total {y : A.M.F} {R : ℕ} (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (hy : weighted_atlas_transform.is_bounded_integral_filtration y R)
    (l : ℤ) : -d.deg (y.step l) ≤ d.D y := by
  have hsum := d.divisor_weight_eq_neg_sum (DenseRationalPlaceSystem.LocalDivisorSpaces.triv A) exists_map_of_commuting_action hy
  simp only [d.log_triv_eq_degree, d.trivial_divisor_degree] at hsum
  have nonneg : ∀ i : ℤ, 0 ≤ -d.deg (y.step i) := fun i => neg_nonneg.2 (d.nonpos _ (exists_map_of_commuting_action.2 _))
  rw [hsum, ← Finset.sum_neg_distrib]
  by_cases hl : l ∈ Finset.Ioc (-(R : ℤ)) R
  · exact Finset.single_le_sum (fun i _ => nonneg i) hl
  · refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun i _ => nonneg i)
    rcases le_or_gt l (-(R : ℤ)) with hle | hgt
    · have mono := y.anti (show ((l : ℤ) : ℝ) ≤ -(R : ℝ) by exact_mod_cast hle)
      rw [hy.2.1, top_le_iff] at mono
      rw [mono, d.degree_top_1, neg_zero]
    · have hR : (R : ℤ) + 1 ≤ l := by
        by_contra hc
        exact hl (Finset.mem_Ioc.2 ⟨hgt, by omega⟩)
      have mono := y.anti (show (R : ℝ) + 1 ≤ ((l : ℤ) : ℝ) by exact_mod_cast hR)
      rw [hy.2.2, le_bot_iff] at mono
      rw [mono, d.degree_bound_of_coordinates_mem, neg_zero]

private theorem distance_add_le_with_log_error {C : ℝ} (hC : d.measure_bound_condition C) {y z : A.M.F} {R : ℕ}
    (hR : 1 ≤ R) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) (hz : weighted_atlas_transform.is_bounded_integral_filtration z R) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + C * R * Real.log (2 * R / 1) := by
  simpa only [d.log_triv_eq_degree] using d.local_divisor_weight_add_le (DenseRationalPlaceSystem.LocalDivisorSpaces.triv A) hC one_pos
    (by exact_mod_cast hR) exists_map_of_commuting_action finite_of_separating_valuations (scale_radius_one_iff.2 hy) (scale_radius_one_iff.2 hz)

end

namespace LevelParameters
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {K : LevelParameters d n}

namespace LargeParameterBounds
variable (h : K.LargeParameterBounds)
include h

private theorem level_log_bound_le_threshold :
    K.level.combined_degree_bound_4 * K.level.unimodular_lift_bound_2 * Real.log (2 * K.level.unimodular_lift_bound_2 / 1) ≤ K.D₀ := by
  have c0 : 0 ≤ K.level.combined_degree_bound_4 := K.level.uniform_box_bounds_1.nonneg
  have maximal_valuation_difference : (1 : ℝ) ≤ K.level.unimodular_lift_bound_2 := by exact_mod_cast K.level.le_floor_1
  have eta_100 : Real.log (2 * K.level.unimodular_lift_bound_2 / 1) ≤ 2 * K.level.unimodular_lift_bound_2 := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc K.level.combined_degree_bound_4 * K.level.unimodular_lift_bound_2 * Real.log (2 * K.level.unimodular_lift_bound_2 / 1)
      ≤ K.level.combined_degree_bound_4 * K.level.unimodular_lift_bound_2 * (2 * K.level.unimodular_lift_bound_2) := by gcongr
    _ = 2 * K.level.combined_degree_bound_4 * (K.level.unimodular_lift_bound_2 : ℝ) ^ 2 := by ring
    _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.height_margin_inequality
    _ ≤ K.J := div_le_self h.scale_j_pos.le (h.one_le_scale_pow_1 60)
    _ ≤ K.D₀ := h.low.2.2.1

private theorem bounded_integral_filtration_at_level {y : A.M.F} {c : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y (c * K.ρ))
    (hc : c ≤ K.Q ^ 60) : weighted_atlas_transform.is_bounded_integral_filtration y K.level.unimodular_lift_bound_2 :=
  hy.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1)

private theorem mul_threshold_le_scaled_threshold {c : ℝ} {i : ℕ} (hc : c ≤ (K.Q : ℝ) ^ i) :
    c * K.D₀ ≤ (K.Q : ℝ) ^ i * K.ρ * K.D₀ := by
  have h_loc_7310 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.one_le_power_representation
  exact mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_right (h.q_pow_pos i).le h_loc_7310))
    h.base_constant_pos.le

private theorem scaled_threshold_mono {i j : ℕ} (hij : i ≤ j) :
    (K.Q : ℝ) ^ i * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ j * K.ρ * K.D₀ := by
  have := h.base_constant_pos
  gcongr
  exact h.one_le_scale_q

end LargeParameterBounds

theorem bounded_field_element.low (h : K.LargeParameterBounds) {c : ℕ} {y : A.M.F} (hy : K.bounded_field_element c y)
    (hc : c ≤ K.Q ^ 60) : K.level.ArithmeticComplexityBounds y :=
  ⟨hy.1, h.bounded_integral_filtration_at_level hy.2.1 hc,
    hy.2.2.trans ((h.mul_threshold_le_scaled_threshold (by exact_mod_cast hc)).trans h.low.2.1)⟩

theorem bounded_field_element.differential_condition_of_bound (h : K.LargeParameterBounds) {c : ℕ} {y : A.M.F} (hy : K.bounded_field_element c y)
    (hc : c ≤ K.Q ^ 10) : K.complex_differential_polynomial_condition y :=
  ⟨hy.1, hy.2.1.mono (Nat.mul_le_mul_right _ hc),
    hy.2.2.trans (h.mul_threshold_le_scaled_threshold (by exact_mod_cast hc))⟩

theorem complex_differential_polynomial_condition.low (h : K.LargeParameterBounds) {y : A.M.F} (hy : K.complex_differential_polynomial_condition y) : K.level.ArithmeticComplexityBounds y :=
  ⟨hy.1, h.bounded_integral_filtration_at_level hy.2.1 (Nat.pow_le_pow_right (by have := h.hundred_le_Q; omega) (by norm_num)),
    hy.2.2.trans ((h.scaled_threshold_mono (by norm_num : 10 ≤ 60)).trans h.low.2.1)⟩

theorem bounded_field_element.mono (h : K.LargeParameterBounds) {c c' : ℕ} {y : A.M.F} (hy : K.bounded_field_element c y)
    (hc : c ≤ c') : K.bounded_field_element c' y :=
  ⟨hy.1, hy.2.1.mono (Nat.mul_le_mul_right _ hc),
    hy.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.base_constant_pos.le)⟩

theorem degree_smul_eq_of_parity (g : configuration_permutation_subgroup) {y : A.M.F} (hy : A.type_a_weight_parity_condition y) : d.D (g • y) = d.D y :=
  d.degree_invariant_of_weight_parity g hy

theorem integral_local_test_projection (g : configuration_permutation_subgroup) {y : A.M.F} (hy : A.type_a_weight_parity_condition y) : isi_100 (g • y).exists_maximal_ideal_of_valuation = isi_100 y.exists_maximal_ideal_of_valuation :=
  coprime_power_twist_height_bound.norm_action_invariant g y

theorem bounded_field_element.smul (h : K.LargeParameterBounds) (g : configuration_permutation_subgroup) {c : ℕ} {y : A.M.F} (hy : K.bounded_field_element c y) :
    K.bounded_field_element c (g • y) :=
  ⟨hy.1.aeval_preserves_congruence g, RealScaleEstimates.bounded_filtration_permute hy.2.1 g, (d.degree_invariant_of_weight_parity g hy.1).trans_le hy.2.2⟩

theorem admissible_field_element.smul (h : K.LargeParameterBounds) (g : configuration_permutation_subgroup) {y : A.M.F} (hf : A.type_a_weight_parity_condition y) (hy : K.admissible_field_element y) :
    K.admissible_field_element (g • y) :=
  ⟨RealScaleEstimates.bounded_filtration_permute hy.1 g, (d.degree_invariant_of_weight_parity g hf).trans_le hy.2⟩

theorem complex_differential_polynomial_condition.smul (h : K.LargeParameterBounds) (g : configuration_permutation_subgroup) {y : A.M.F} (hy : K.complex_differential_polynomial_condition y) :
    K.complex_differential_polynomial_condition (g • y) :=
  ⟨hy.1.aeval_preserves_congruence g, RealScaleEstimates.bounded_filtration_permute hy.2.1 g, (d.degree_invariant_of_weight_parity g hy.1).trans_le hy.2.2⟩

theorem bounded_field_element.large_parameter_bound_add (h : K.LargeParameterBounds) {c c' : ℕ} {y y' : A.M.F} (hy : K.bounded_field_element c y)
    (hy' : K.bounded_field_element c' y') (hc : c + c' ≤ K.Q ^ 60) : K.bounded_field_element (c + c' + 1) (y ⊞₂ y') := by
  obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
  obtain ⟨h_loc_5030, hI', hD'⟩ := hy'
  have hB := distance_add_le_with_log_error K.level.uniform_box_bounds_1.box K.level.le_floor_1 exists_map_of_commuting_action h_loc_5030
    (h.bounded_integral_filtration_at_level hI ((Nat.le_add_right _ _).trans hc))
    (h.bounded_integral_filtration_at_level hI' ((Nat.le_add_left _ _).trans hc))
  have scaled_observable_preserves_invariant_tensors := h.level_log_bound_le_threshold
  have hR : c * K.ρ + c' * K.ρ ≤ (c + c' + 1) * K.ρ := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨exists_map_of_commuting_action.box h_loc_5030, (hI.box hI').mono hR, ?_⟩
  push_cast
  linarith

theorem bounded_field_element.local_data_add_nsmul (h : K.LargeParameterBounds) (N : ℕ) {c : ℕ} {y : A.M.F} (hy : K.bounded_field_element c y) :
    K.bounded_field_element (N * c) ((N : ℝ≥0) • y) := by
  refine ⟨hy.1.smul _, by rw [mul_assoc]; exact hy.2.1.smul N, ?_⟩
  rw [derivation_nat_smul, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hy.2.2 (Nat.cast_nonneg N)

theorem admissible_field_element.prime_condition_smul (h : K.LargeParameterBounds) {y : A.M.F} (hf : A.type_a_weight_parity_condition y)
    (hy : K.admissible_field_element y) : K.bounded_field_element 1 ((K.k : ℝ≥0) • y) := by
  refine ⟨hf.smul _, (hy.1.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
  rw [Nat.cast_one, one_mul, derivation_nat_smul]
  exact (mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg _)).trans h.nodes.2.2

theorem bounded_field_element.con_101 (h : K.LargeParameterBounds) {c : ℕ} {y : A.M.F} (hy : K.bounded_field_element c y) (l : ℤ) :
    A.GeneratedSublattice (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀ :=
  ⟨hy.1.2 l, (neg_step_degree_le_total hy.1 hy.2.1 l).trans hy.2.2⟩

theorem residual_independence_and_differential_condition (h : K.LargeParameterBounds) (N : ℕ) {T : A.M.Sub Unit} {x : A.M.F}
    (hT : A.GeneratedSublattice T) (exists_weighted_homogeneous_monic_relation : -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀) (hN : N ≤ K.ρ) (hx : K.bounded_field_element 1 x) :
    K.complex_differential_polynomial_condition ((N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) ∧ K.complex_differential_polynomial_condition (x ⊞₂ (N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) := by
  obtain ⟨fx, h_loc_23475, hne_103⟩ := hx
  have padic_field_derivation := h.base_constant_pos
  have h_loc_7310 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.one_le_power_representation
  have transform_polynomial_pair : A.type_a_weight_parity_condition ((N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) := (DenseRationalPlaceSystem.type_a_weight_parity_condition.algebraic_independent_of_adjoin_eq_top hT).smul _
  have h_loc_15040 : weighted_atlas_transform.is_bounded_integral_filtration ((N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T : A.M.F) (N * 1) := (subspace_filtration_bound T).smul N
  have h_loc_14607 : d.D ((N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have := h.q_pow_pos 9
    have := neg_nonneg.2 (d.nonpos _ hT)
    rw [derivation_nat_smul, d.residual_rank_eq_neg]
    calc (N : ℝ) * -d.deg T ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := by gcongr
      _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
  have h_le_5239 : 2 ≤ K.Q ^ 10 :=
    le_trans (by norm_num) (h.hundred_mul_pow_le_pow_1 (i := 0) (j := 10) (by norm_num))
  have h_le_6633 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨⟨transform_polynomial_pair, h_loc_15040.mono (by rw [mul_one]; exact hN.trans h_le_6633),
    h_loc_14607.trans (h.scaled_threshold_mono (by norm_num))⟩, ?_⟩
  have h_le_8132 : K.ρ ≤ K.level.unimodular_lift_bound_2 :=
    (Nat.le_mul_of_pos_left _ (h.one_le_scale_pow 60)).trans h.low.1
  have hB := distance_add_le_with_log_error K.level.uniform_box_bounds_1.box K.level.le_floor_1 fx transform_polynomial_pair
    (h_loc_23475.mono (by rw [one_mul]; exact h_le_8132)) (h_loc_15040.mono (by rw [mul_one]; exact hN.trans h_le_8132))
  have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ h_le_5239
  refine ⟨fx.box transform_polynomial_pair, (h_loc_23475.box h_loc_15040).mono (by omega), ?_⟩
  have scaled_observable_preserves_invariant_tensors := h.level_log_bound_le_threshold
  have scaled_corrections_mem_valuation_subring : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left padic_field_derivation.le (one_le_mul_of_one_le_of_one_le (h.one_le_scale_pow_1 9) h_loc_7310)
  have h_loc_20740 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
    have e := h.hundred_mul_pow_le_pow (i := 9) (j := 10) (by norm_num)
    calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by gcongr
  rw [Nat.cast_one, one_mul] at hne_103
  linarith

theorem zero_satisfies_parameter_bounds (h : K.LargeParameterBounds) : K.bounded_field_element 0 0 :=
  ⟨DenseRationalPlaceSystem.type_a_weight_parity_condition.exists_bounded_local_ideal_expansion, by rw [zero_mul]; exact weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion,
    by rw [d.degree_zero_1, Nat.cast_zero, zero_mul]⟩

end LevelParameters

end ExplicitBounds_1.RationalUltrascale
