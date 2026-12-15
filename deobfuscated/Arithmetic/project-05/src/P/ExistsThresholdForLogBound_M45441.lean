module

public import P.ScaleRadiusOneIff_M73340
public import P.DegreeBoundOfCoordinatesMem_M44989
public import P.Bounded_M58991
import P.MaskedCoefficientBot_M86432
import P.BinaryEntropyLeCauchyBound_M36161
import P.HasSumLogPrimeMulValuation_M39212

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace SubspaceDegree
open DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {y z : A.M.F} {δ R : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem integrable_step_of_parity (h : A.type_a_weight_parity_condition y) : Integrable fun a => d.deg (y.step a) :=
  Mri_100.integrable_comp_step_1 h.1 d.deg d.degree_bound_of_coordinates_mem d.degree_top_1
theorem degree_nonneg_of_rank_zero (h : A.type_a_weight_parity_condition y) : 0 ≤ d.D y :=
  neg_nonneg.2 (integral_nonpos fun a => d.nonpos _ (h.2 a))
theorem degree_zero_1 : d.D 0 = 0 := by
  simp only [D, Mri_100.zero_step, apply_ite d.deg, d.degree_top_1, d.degree_bound_of_coordinates_mem, ite_self, integral_zero, neg_zero]
theorem residual_rank_eq_neg {S : A.M.Sub Unit} : d.D (Mri_100.algebraic_independent_of_adjoin_eq_top S) = -d.deg S := by
  have e : (fun a => d.deg ((Mri_100.algebraic_independent_of_adjoin_eq_top S).step a)) = (Set.Ioc 0 1).indicator fun _ => d.deg S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [Mri_100.step_eq_top_of_nonpos S h₀, d.degree_top_1, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [Mri_100.step_indicator S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [Mri_100.step_eq_bot_of_one_lt S h₁, d.degree_bound_of_coordinates_mem, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
theorem degree_invariant_of_weight_parity (g : configuration_permutation_subgroup prime_measure_index) (h : A.type_a_weight_parity_condition y) : d.D (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) = d.D y := by
  simp only [D, NormalizedMeasureAction.action_step, d.act g _ (h.2 _)]
theorem density_shift_smul (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : d.D ((ξ • y).represents_ultralimit_scalar_action c) = ξ * d.D y := by
  have shift : d.D ((ξ • y).represents_ultralimit_scalar_action c) = d.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => d.deg ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.zero_smul', d.degree_zero_1, NNReal.coe_zero, zero_mul]
  · simp only [D, Mri_100.smul_step_bounds hξ]
    rw [Measure.integral_comp_div fun a => d.deg (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem exists_agreeing_functional (h : A.type_a_weight_parity_condition y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, d.D (y.modular_transition δ θ hδ) ≤ d.D y := by
  simpa only [D, integral_neg] using Mri_100.exists_shift_integral_le h.1 hδ (fun S => -d.deg S) (by rw [d.degree_bound_of_coordinates_mem, neg_zero])
    (by rw [d.degree_top_1, neg_zero]) fun a => neg_nonneg.2 (d.nonpos _ (h.2 a))
theorem level_bound_antitone (h : A.type_a_weight_parity_condition y) (a : ℝ≥0) : d.D (y.prime_weight_bound_of_uniform_estimate a) ≤ d.D y := by
  refine neg_le_neg (integral_mono (d.integrable_step_of_parity h) (d.integrable_step_of_parity (h.prime_weight_bound_of_uniform_estimate a)) fun b => ?_)
  simp only [Mri_100.truncated_filtration_step]
  split_ifs
  · exact (d.nonpos _ (h.2 b)).trans_eq d.degree_top_1.symm
  · exact le_rfl
  · exact (d.nonpos _ (h.2 b)).trans_eq d.degree_bound_of_coordinates_mem.symm
theorem eventually_prime_measure_bound : ∀ᶠ C in atTop, d.prime_measure_entropy_condition C := by
  filter_upwards [eventually_ge_atTop ((3 + 4 * √integral_constant) * Real.pi)] with C hC x δ θ hδ a hx
  have fin : A.type_a_weight_parity_condition (((A.F x).modular_transition δ θ hδ).prime_weight_bound_of_uniform_estimate a) := by
    refine ⟨Mri_100.finite_step_range _ θ hδ a, fun b => ?_⟩
    rw [Mri_100.truncated_filtration_step]
    split_ifs
    exacts [generated_sublattice_top_1, generated_sublattice_of_mem ⟨x, _, hx, rfl⟩, generated_sublattice_bot_1]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.place_norm_nonneg hδ
  have bound : ∀ b, -d.deg ((((A.F x).modular_transition δ θ hδ).prime_weight_bound_of_uniform_estimate a).step b) ≤
      (3 + 4 * √integral_constant) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [Mri_100.truncated_filtration_step]
    split_ifs
    · rw [d.degree_top_1, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toNormalizedMeasureAction.eventually_bounded_matrix_ratio hx]
      refine binary_entropy_le_cauchy_bound x.place_norm_nonneg hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.degree_bound_of_coordinates_mem, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.integrable_step_of_parity fin).neg ((integrable_scaled_cauchy_kernel hs).const_mul _) bound
  rw [integral_const_mul, integral_scaled_cauchy_kernel hs] at le
  rw [D, ← integral_neg, (A.toNormalizedMeasureAction.eventual_residue_invariants hx).2]
  exact le.trans (by nlinarith)
theorem exists_threshold_for_log_bound : ∀ᶠ C in atTop, d.measure_bound_condition C := by
  filter_upwards [eventually_ge_atTop 96] with C hC y z δ R hδ hR exists_map_of_commuting_action finite_of_separating_valuations hy hz
  have h := d.weighted_prime_sum_estimate hδ hR exists_map_of_commuting_action finite_of_separating_valuations hy hz d.deg d.degree_bound_of_coordinates_mem d.degree_top_1 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.generated_sup_and_bound hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [profile_distance, D]
  linarith

include d in
theorem local_gradient_error_le (hδ : 0 < δ) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R)
    (ℓ : Nat.Primes) (n : A.X ℓ) (hn : (A.pl ℓ).compact_chart_density_gluing n = 0) :
    (A.pl ℓ).b y n + (A.pl ℓ).b z n - A.homogeneous_gradient_estimate ℓ y z ≤ (A.pl ℓ).b (y ⊞₂ z) n := by
  classical
  have log : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have h := d.weighted_prime_sum_estimate hδ (le_max_right R δ) exists_map_of_commuting_action finite_of_separating_valuations (hy.scale_radius_mono (le_max_left R δ))
    (hz.scale_radius_mono (le_max_left R δ)) (fun S => A.local_subspace_mass ℓ S n) (masked_coefficient_bot ℓ n) (top_coeff_eq_zero_of_density_eq_zero ℓ hn)
    (fun galois_coordinate_eq => if galois_coordinate_eq = ℓ then -1 else 0) (Real.log ℓ)⁻¹ (fun galois_coordinate_eq => ?_) 0 le_rfl fun S S' hS hS' => ?_
  · simp only [ite_mul, zero_mul, tsum_ite_eq] at h
    rw [eq_step_integral_of_vanishing ℓ exists_map_of_commuting_action.1 hn, eq_step_integral_of_vanishing ℓ finite_of_separating_valuations.1 hn, eq_step_integral_of_vanishing ℓ (exists_map_of_commuting_action.box finite_of_separating_valuations).1 hn]
    linarith
  · split_ifs with e
    · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
    · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))
  · simp only [ite_mul, zero_mul, tsum_ite_eq]
    linarith [local_mass_supermodular ℓ d hS hS' n]
include d in
theorem gradient_square_bound (hδ : 0 < δ) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R) (P : Nat.Primes) :
    dist (A.map_105 P (y ⊞₂ z)) (A.map_105 P y ⊞₂ A.map_105 P z) ^ 2 ≤ 8 * R * A.homogeneous_gradient_estimate P y z ∧
      matrix_family_bilinear_form (A.map_105 P y) (A.map_105 P z) ≤ matrix_family_bilinear_form y z + 4 * R * A.homogeneous_gradient_estimate P y z := by
  have hR : 0 ≤ R := not_lt.1 fun hR => by
    have e := congrArg Fin_101.eta_100 (hy.2.1.symm.trans (hy.2.2 (-R) (by linarith)))
    rw [Fin_101.bottom_weight_eq_zero, ← Fin_101.paired_integrals_eq_diagonal, A.mass] at e
    exact one_ne_zero e
  obtain ⟨h₁, h₂⟩ := Mri_100.second_moment_sub_le_integral_dist (scale_radius_condition_map_residue P (hy.box hδ hz)).exists_computable_growth_exponent
    ((scale_radius_condition_map_residue P hy).box hδ (scale_radius_condition_map_residue P hz)).exists_computable_growth_exponent
  have h₃ := mul_le_mul_of_nonneg_left (d.residue_map_add_error hδ exists_map_of_commuting_action finite_of_separating_valuations hy hz P) (by linarith : 0 ≤ 2 * (R + R))
  rw [integrality_test_map_residue, norm_add_sq_1, norm_add_sq_1, integrality_test_map_residue, integrality_test_map_residue] at h₂
  constructor <;> linarith

variable (ν : LocalDivisorSpaces A) {S : A.M.Sub ι}
include d in
theorem lattice_energy_nonneg (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (hS : A.GeneratedSublattice S) (n : A.X ℓ) :
    0 ≤ A.prime_matrix_weight ℓ t S n := by
  have pure := (A.prime_congruence_1 ℓ (local_bound_matrix_image t S)).1
  rw [map_inf_int_matrix_ker] at pure
  have h := Closed_1.relative_subobject_weight_le t (A.prime_congruence_1 ℓ S).1 pure (A.prime_congruence_1 ℓ (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t S)).1 (A.local_subspace_map ℓ t S)
    (prime_bound_sum_ne_top ℓ (d.summable t S hS)) n.pt.2
  simp only [prime_matrix_weight, prime_subspace_weight, local_subspace_mass, map_inf_int_matrix_ker]
  linarith
theorem _root_.Ari_102.DenseRationalPlaceSystem.local_term_zero_of_left_inverse [DecidableEq ι] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1) (S : A.M.Sub ι) (n : A.X ℓ) : A.prime_matrix_weight ℓ t S n = 0 := by
  rw [prime_matrix_weight, matrix_weight_eq_to_real, matrix_defect_eq_zero_of_left_inverse ℓ h, local_bound_image_eq_bot_of_left_inverse h, masked_coefficient_bot, local_subspace_mass_unit_invariant ℓ h]
  simp
theorem local_global_sum_decomposition (t : Matrix κ ι ℤ) (hS : A.GeneratedSublattice S) :
    d.compact_chart_density_gluing S t = d.local_divisor_weight_1 ν S - d.local_divisor_weight_1 ν (local_bound_matrix_image t S) - d.local_divisor_weight_1 ν (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t S) +
      (∑ ℓ ∈ ν.supp, Real.log ℓ * A.prime_matrix_weight ℓ t S (ν.n ℓ) +
        ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, Real.log ℓ.1 * A.prime_subspace_weight ℓ.1 t S) := by
  rw [compact_chart_density_gluing, DenseRationalPlaceSystem.local_component_lifting, ← (summable_log_prime_matrix_measure (d.summable t S hS)).sum_add_tsum_subtype_compl ν.supp]
  simp only [local_divisor_weight_1, prime_matrix_weight, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring
theorem sum_log_prime_weight_le (t : Matrix κ ι ℤ) (hS : A.GeneratedSublattice S) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    d.local_divisor_weight_1 ν S - d.local_divisor_weight_1 ν (local_bound_matrix_image t S) - d.local_divisor_weight_1 ν (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t S) + ∑ ℓ ∈ s, Real.log ℓ * A.prime_subspace_weight ℓ t S ≤
      d.compact_chart_density_gluing S t := by
  classical
  have tau : ∑ ℓ ∈ s, Real.log ℓ * A.prime_subspace_weight ℓ t S + ∑ ℓ ∈ ν.supp, Real.log ℓ * A.prime_subspace_weight ℓ t S ≤ A.local_component_lifting t S := by
    rw [← Finset.sum_union hs]
    exact (summable_log_prime_matrix_measure (d.summable t S hS)).sum_le_tsum _ fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have exists_ring_maps_with_nilpotent_images : 0 ≤ ∑ ℓ ∈ ν.supp, Real.log ℓ * A.prime_matrix_weight ℓ t S (ν.n ℓ) :=
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (d.lattice_energy_nonneg ℓ t hS _)
  simp only [prime_matrix_weight, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at exists_ring_maps_with_nilpotent_images
  simp only [compact_chart_density_gluing, local_divisor_weight_1]
  linarith
theorem trivial_divisor_degree (S : A.M.Sub ι) : d.local_divisor_weight_1 (LocalDivisorSpaces.triv A) S = d.deg S := by simp [local_divisor_weight_1, LocalDivisorSpaces.triv]
theorem log_triv_eq_degree (y : A.M.F) : d.local_divisor_weight (LocalDivisorSpaces.triv A) y = d.D y := by simp [local_divisor_weight, LocalDivisorSpaces.triv]
theorem local_divisor_weight_bot : d.local_divisor_weight_1 ν (⊥ : A.M.Sub ι) = 0 := by simp [local_divisor_weight_1, d.degree_bound_of_coordinates_mem, masked_coefficient_bot]
theorem local_divisor_weight_top : d.local_divisor_weight_1 ν (⊤ : A.M.Sub ι) = 0 := by simp [local_divisor_weight_1, d.degree_top_1, top_coeff_eq_zero_of_density_eq_zero _ (ν.compact_chart_density_gluing _)]
theorem split_matrix_decomposition [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : A.GeneratedSublattice S) :
    d.compact_chart_density_gluing S t = d.local_divisor_weight_1 ν S - d.local_divisor_weight_1 ν (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t S) := by
  rw [d.local_global_sum_decomposition ν t hS, local_bound_image_eq_bot_of_left_inverse h, d.local_divisor_weight_bot]
  simp [local_term_zero_of_left_inverse _ h, matrix_weight_eq_to_real, matrix_defect_eq_zero_of_left_inverse _ h]
theorem local_divisor_weight_add {S' : A.M.Sub κ} (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') :
    d.local_divisor_weight_1 ν (is_big_o_finset_sum S S') = d.local_divisor_weight_1 ν S + d.local_divisor_weight_1 ν S' := by
  simp only [local_divisor_weight_1, d.sum_index_submodule S S' hS hS', local_subspace_mass_add, mul_add, Finset.sum_add_distrib]
  ring
theorem local_weight_generated_sum {U : ι → A.M.Sub Unit} (h : ∀ j, A.GeneratedSublattice (U j)) :
    d.local_divisor_weight_1 ν (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = ∑ j, d.local_divisor_weight_1 ν (U j) := by
  simp only [local_divisor_weight_1, d.sum_transform_degree h, local_mass_direct_sum, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
theorem local_divisor_weight_eq_neg_integral (h : A.type_a_weight_parity_condition y) : d.local_divisor_weight ν y = -∫ a, d.local_divisor_weight_1 ν (y.step a) := by
  have int : ∀ ℓ : Nat.Primes, Integrable fun a => Real.log ℓ * A.local_subspace_mass ℓ (y.step a) (ν.n ℓ) := fun ℓ =>
    (Mri_100.integrable_comp_step_1 h.1 (fun S => A.local_subspace_mass ℓ S (ν.n ℓ)) (masked_coefficient_bot ℓ _) (top_coeff_eq_zero_of_density_eq_zero ℓ (ν.compact_chart_density_gluing ℓ))).const_mul _
  simp only [local_divisor_weight, D, local_divisor_weight_1, eq_step_integral_of_vanishing _ h.1 (ν.compact_chart_density_gluing _)]
  rw [integral_add (d.integrable_step_of_parity h) (integrable_finsetSum _ fun ℓ _ => int ℓ),
    integral_finsetSum _ fun ℓ _ => int ℓ]
  simp only [integral_const_mul]
  ring
theorem divisor_weight_eq_neg_sum (h : A.type_a_weight_parity_condition y) {R : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) :
    d.local_divisor_weight ν y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.local_divisor_weight_1 ν (y.step i) := by
  rw [d.local_divisor_weight_eq_neg_integral ν h, (scale_radius_one_iff.2 hy).integral_step_eq_sum_1 one_pos (d.local_divisor_weight_1 ν) (d.local_divisor_weight_bot ν)
    (d.local_divisor_weight_top ν) (mul_one _).ge]
  simp
theorem _root_.Ari_102.DenseRationalPlaceSystem.local_mass_eq_sum_steps (ℓ : Nat.Primes) {R : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) (n : A.X ℓ)
    (hn : (A.pl ℓ).compact_chart_density_gluing n = 0) : (A.pl ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.local_subspace_mass ℓ (y.step i) n := by
  have hy' := scale_radius_one_iff.2 hy
  rw [eq_step_integral_of_vanishing ℓ (hy'.finite_range_of_map_mem_finset one_pos) hn,
    hy'.integral_step_eq_sum_1 one_pos (fun S => A.local_subspace_mass ℓ S n) (masked_coefficient_bot ℓ n) (top_coeff_eq_zero_of_density_eq_zero ℓ hn) (mul_one _).ge]
  simp
theorem local_divisor_weight_add_le {C : ℝ} (hC : d.measure_bound_condition C) (hδ : 0 < δ) (hR : δ ≤ R) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z)
    (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R) :
    d.local_divisor_weight ν (y ⊞₂ z) ≤ d.local_divisor_weight ν y + d.local_divisor_weight ν z + C * R * Real.log (2 * R / δ) := by
  have box := hC y z δ R hδ hR exists_map_of_commuting_action finite_of_separating_valuations hy hz
  have part := (d.summable_log_prime_weights hδ exists_map_of_commuting_action finite_of_separating_valuations hy hz).sum_le_tsum ν.supp fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (scale_expression_nonneg ℓ y z)
  have col := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.local_gradient_error_le hδ exists_map_of_commuting_action finite_of_separating_valuations hy hz ℓ (ν.n ℓ) (ν.compact_chart_density_gluing ℓ)) (Real.log_natCast_nonneg ℓ)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at col
  simp only [profile_distance] at box
  simp only [local_divisor_weight]
  linarith
theorem _root_.Ari_102.DenseRationalPlaceSystem.weighted_bound_eq_prime_sum {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) (s : Finset Nat.Primes)
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) : A.local_exponent_sum_sub_correction u y z = ∑ ℓ ∈ s, A.prime_shift_pairing ℓ u y z := by
  refine finsum_eq_sum_of_support_subset _ fun ℓ hℓ => hs ℓ (by_contra fun h => hℓ ?_)
  change A.prime_shift_pairing ℓ u y z = 0
  rw [prime_shift_pairing, padicValInt.eq_zero_of_not_dvd h, Nat.cast_zero, ((A.pl ℓ).filtration_projection_properties z z).2.2.2.1, Place_1.base_value_eq_zero, mul_zero]
theorem _root_.Ari_102.DenseRationalPlaceSystem.abs_weighted_bound_le_log {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) :
    |A.local_exponent_sum_sub_correction u y z| ≤ Real.log |(u : ℝ)| * (isi_100 z.exists_maximal_ideal_of_valuation * isi_100 y.exists_maximal_ideal_of_valuation) := by
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  have one : ∀ ℓ : Nat.Primes, |A.prime_shift_pairing ℓ u y z| ≤
      Real.log ℓ * padicValInt ℓ u * (isi_100 z.exists_maximal_ideal_of_valuation * isi_100 y.exists_maximal_ideal_of_valuation) := fun ℓ => by
    obtain ⟨-, -, difference_eq_sum_self_pairings, base, -⟩ := (A.pl ℓ).filtration_projection_properties z z
    have h := (A.pl ℓ).abs_coordinate_le_mul_dist y ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ u : ℝ≥0) • z))
    rw [← base, difference_eq_sum_self_pairings (padicValInt ℓ u) 0, NNReal.coe_zero, sub_zero, NNReal.abs_eq, NNReal.coe_natCast] at h
    rw [prime_shift_pairing, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)
  rw [weighted_bound_eq_prime_sum hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ℓ _ => one ℓ).trans ?_)
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (matrix_norm_nonneg _) (matrix_norm_nonneg _))
  exact sum_le_hasSum _ (fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    (has_sum_log_prime_mul_valuation u)

end SubspaceDegree
end Ari_102
