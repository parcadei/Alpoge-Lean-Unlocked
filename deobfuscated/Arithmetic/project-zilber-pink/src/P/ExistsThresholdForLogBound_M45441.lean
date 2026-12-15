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
private theorem log_prime_nonneg (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ :=
  Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
private theorem sum_neg_indicator_mul (ℓ : Nat.Primes) (X : Nat.Primes → ℝ) :
    ∑' galois_coordinate_eq, (if galois_coordinate_eq = ℓ then (-1 : ℝ) else 0) * X galois_coordinate_eq = -X ℓ := by
  rw [tsum_eq_single ℓ fun b hb => by simp [hb]]
  simp
private theorem radius_nonneg_of_is_rat (hy : scale_radius_condition_1 y δ R) : 0 ≤ R := by
  by_contra hR
  have h := congrArg Con_101.val (hy.2.1.symm.trans (hy.2.2 (-R) (by linarith)))
  have hm : Con_101.val (⊤ : A.M.Sub Unit) = 1 := Fin_101.weight_integral_eq_double_sum.trans A.mass
  rw [CompleteValuedLattice.val_bot, hm] at h
  exact one_ne_zero h

theorem integrable_step_of_parity (h : A.type_a_weight_parity_condition y) : Integrable fun a => d.deg (y.step a) :=
  Mri_100.integrable_comp_step_1 h.1 (fun S => d.deg S) d.degree_bound_of_coordinates_mem d.degree_top_1
theorem degree_nonneg_of_rank_zero (h : A.type_a_weight_parity_condition y) : 0 ≤ d.D y :=
  neg_nonneg.2 (integral_nonpos fun a => d.nonpos _ (h.2 a))
theorem degree_zero_1 : d.D 0 = 0 := by
  simp [D, Mri_100.zero_step, apply_ite d.deg, degree_top_1, degree_bound_of_coordinates_mem]
theorem residual_rank_eq_neg {S : A.M.Sub Unit} : d.D (Mri_100.algebraic_independent_of_adjoin_eq_top S) = -d.deg S := by
  have : (fun a => d.deg ((Mri_100.algebraic_independent_of_adjoin_eq_top S).step a)) = (Set.Ioc 0 1).indicator fun _ => d.deg S := by
    ext a
    simp only [Mri_100.single_step_apply, Set.indicator_apply, Set.mem_Ioc]
    by_cases h0 : a ≤ 0
    · simp [h0, not_lt.2 h0, degree_top_1]
    · by_cases h1 : a ≤ 1 <;> simp [h0, h1, lt_of_not_ge h0, degree_bound_of_coordinates_mem]
  simp [D, this, integral_indicator_const _ measurableSet_Ioc]
theorem degree_invariant_of_weight_parity (g : configuration_permutation_subgroup prime_measure_index) (h : A.type_a_weight_parity_condition y) : d.D (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) = d.D y := by
  simp only [D, NormalizedMeasureAction.action_step, d.act g _ (h.2 _)]
theorem density_shift_smul (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : d.D ((ξ • y).represents_ultralimit_scalar_action c) = ξ * d.D y := by
  rw [show d.D ((ξ • y).represents_ultralimit_scalar_action c) = d.D (ξ • y) from
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => d.deg ((ξ • y).step a)) c)]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.zero_smul', degree_zero_1, NNReal.coe_zero, zero_mul]
  · simp only [D, Mri_100.smul_step_bounds hξ]
    rw [Measure.integral_comp_div (fun a => d.deg (y.step a)) (ξ : ℝ), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem exists_agreeing_functional (h : A.type_a_weight_parity_condition y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, d.D (y.modular_transition δ θ hδ) ≤ d.D y := by
  obtain ⟨θ, hθ, hle⟩ := Mri_100.exists_shift_integral_le h.1 hδ (fun S => -d.deg S) (by simp [degree_bound_of_coordinates_mem]) (by simp [degree_top_1])
    fun a => neg_nonneg.2 (d.nonpos _ (h.2 a))
  exact ⟨θ, hθ, by simpa only [D, integral_neg] using hle⟩
theorem level_bound_antitone (h : A.type_a_weight_parity_condition y) (a : ℝ≥0) : d.D (y.prime_weight_bound_of_uniform_estimate a) ≤ d.D y := by
  simp only [D, neg_le_neg_iff]
  refine integral_mono (d.integrable_step_of_parity h) (d.integrable_step_of_parity (h.prime_weight_bound_of_uniform_estimate a)) fun b => ?_
  simp only [Mri_100.truncated_filtration_step]
  split_ifs <;> simp [degree_top_1, degree_bound_of_coordinates_mem, d.nonpos _ (h.2 b)]
theorem eventually_prime_measure_bound : ∀ᶠ C in atTop, d.prime_measure_entropy_condition C := by
  filter_upwards [eventually_ge_atTop ((3 + 4 * √integral_constant) * Real.pi)] with C hC x δ θ hδ a hx
  have hσ : 0 ≤ x.norm := (A.toNormalizedMeasureAction.eventual_residue_invariants hx).2 ▸ matrix_norm_nonneg _
  have exists_square_parameter_configuration : ∀ b, (((A.F x).modular_transition δ θ hδ).prime_weight_bound_of_uniform_estimate a).step b = ⊤ ∨ (((A.F x).modular_transition δ θ hδ).prime_weight_bound_of_uniform_estimate a).step b = ⊥ ∨
      ∃ b', |b' - b| ≤ δ ∧ (((A.F x).modular_transition δ θ hδ).prime_weight_bound_of_uniform_estimate a).step b = (A.F x).step b' := by
    intro b
    simp only [Mri_100.truncated_filtration_step, Mri_100.rounded_filtration_step]
    split_ifs
    · exact .inl rfl
    · refine .inr (.inr ⟨_, ?_, rfl⟩)
      have e : δ * ((b - θ) / δ) = b - θ := mul_div_cancel₀ _ hδ.ne'
      have h1 := mul_le_mul_of_nonneg_left (Int.le_ceil ((b - θ) / δ)) hδ.le
      have h2 := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((b - θ) / δ)) hδ
      rw [abs_le]
      constructor <;> linarith
    · exact .inr (.inl rfl)
  have fin : A.type_a_weight_parity_condition (((A.F x).modular_transition δ θ hδ).prime_weight_bound_of_uniform_estimate a) := ⟨Mri_100.finite_step_range _ θ hδ a, fun b => by
    rcases exists_square_parameter_configuration b with e | e | ⟨b', -, e⟩ <;> rw [e]
    exacts [DenseRationalPlaceSystem.generated_sublattice_top_1, DenseRationalPlaceSystem.generated_sublattice_bot_1, DenseRationalPlaceSystem.generated_sublattice_of_mem ⟨x, b', hx, rfl⟩]⟩
  refine ⟨fin, ?_⟩
  have hs : 0 < x.norm + δ := by linarith
  have hle : d.D (((A.F x).modular_transition δ θ hδ).prime_weight_bound_of_uniform_estimate a) ≤
      ∫ b, (3 + 4 * √integral_constant) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by
    rw [D, ← integral_neg]
    refine integral_mono (d.integrable_step_of_parity fin).neg ((integrable_scaled_cauchy_kernel hs).const_mul _) fun b => ?_
    have hpos : 0 ≤ (3 + 4 * √integral_constant) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by positivity
    rcases exists_square_parameter_configuration b with e | e | ⟨b', hb, e⟩
    · rw [e, degree_top_1, neg_zero]
      exact hpos
    · rw [e, degree_bound_of_coordinates_mem, neg_zero]
      exact hpos
    · have h1 := d.step _ ⟨x, b', hx, rfl⟩
      rw [A.toNormalizedMeasureAction.eventually_bounded_matrix_ratio hx] at h1
      have h2 := binary_entropy_le_cauchy_bound hσ hδ hb
      rw [e]
      linarith
  rw [integral_const_mul, integral_scaled_cauchy_kernel hs] at hle
  rw [(A.toNormalizedMeasureAction.eventual_residue_invariants hx).2]
  have := mul_le_mul_of_nonneg_right hC hs.le
  linarith
theorem exists_threshold_for_log_bound : ∀ᶠ C in atTop, d.measure_bound_condition C := by
  filter_upwards [eventually_ge_atTop 96] with C hC y z δ R hδ hR exists_map_of_commuting_action finite_of_separating_valuations hy hz
  have hL : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key := d.weighted_prime_sum_estimate hδ hR exists_map_of_commuting_action finite_of_separating_valuations hy hz (fun S => d.deg S) d.degree_bound_of_coordinates_mem d.degree_top_1 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by simp [abs_of_nonneg (log_prime_nonneg ℓ)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.generated_sup_and_bound hS hS'
  have := mul_le_mul_of_nonneg_right hC hL
  simp only [profile_distance, D]
  linarith

include d in
theorem local_gradient_error_le (hδ : 0 < δ) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R)
    (ℓ : Nat.Primes) (n : A.X ℓ) (hn : (A.pl ℓ).compact_chart_density_gluing n = 0) :
    (A.pl ℓ).b y n + (A.pl ℓ).b z n - A.homogeneous_gradient_estimate ℓ y z ≤ (A.pl ℓ).b (y ⊞₂ z) n := by
  have key := d.weighted_prime_sum_estimate hδ (le_max_right R δ) exists_map_of_commuting_action finite_of_separating_valuations (hy.scale_radius_mono (le_max_left R δ))
    (hz.scale_radius_mono (le_max_left R δ)) (fun S => A.local_subspace_mass ℓ S n) (DenseRationalPlaceSystem.masked_coefficient_bot ℓ n) (DenseRationalPlaceSystem.top_coeff_eq_zero_of_density_eq_zero ℓ hn)
    (fun galois_coordinate_eq => if galois_coordinate_eq = ℓ then -1 else 0) (1 / Real.log 2) (fun galois_coordinate_eq => ?_) 0 le_rfl fun S S' hS hS' => ?_
  · simp only [sum_neg_indicator_mul, mul_zero, sub_zero] at key
    rw [DenseRationalPlaceSystem.eq_step_integral_of_vanishing ℓ exists_map_of_commuting_action.1 hn, DenseRationalPlaceSystem.eq_step_integral_of_vanishing ℓ finite_of_separating_valuations.1 hn,
      DenseRationalPlaceSystem.eq_step_integral_of_vanishing ℓ (exists_map_of_commuting_action.box finite_of_separating_valuations).1 hn]
    linarith
  · have h2 : Real.log 2 ≤ Real.log galois_coordinate_eq := Real.log_le_log two_pos (by exact_mod_cast galois_coordinate_eq.2.two_le)
    split_ifs
    · rw [abs_neg, abs_one, one_div, inv_mul_eq_div, le_div_iff₀ (Real.log_pos one_lt_two), one_mul]
      exact h2
    · rw [abs_zero]
      positivity
  · simp only [sum_neg_indicator_mul]
    linarith [DenseRationalPlaceSystem.local_mass_supermodular ℓ d hS hS' n]
include d in
theorem gradient_square_bound (hδ : 0 < δ) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R) (P : Nat.Primes) :
    dist (A.map_105 P (y ⊞₂ z)) (A.map_105 P y ⊞₂ A.map_105 P z) ^ 2 ≤ 8 * R * A.homogeneous_gradient_estimate P y z ∧
      matrix_family_bilinear_form (A.map_105 P y) (A.map_105 P z) ≤ matrix_family_bilinear_form y z + 4 * R * A.homogeneous_gradient_estimate P y z := by
  have hR := radius_nonneg_of_is_rat hy
  have hl := mul_le_mul_of_nonneg_left (d.residue_map_add_error hδ exists_map_of_commuting_action finite_of_separating_valuations hy hz P) (by linarith : 0 ≤ 2 * (R + R))
  obtain ⟨h1, h2⟩ := Mri_100.second_moment_sub_le_integral_dist (DenseRationalPlaceSystem.scale_radius_condition_map_residue P (scale_radius_condition_1.box hδ hy hz)).exists_computable_growth_exponent
    (scale_radius_condition_1.box hδ (DenseRationalPlaceSystem.scale_radius_condition_map_residue P hy) (DenseRationalPlaceSystem.scale_radius_condition_map_residue P hz)).exists_computable_growth_exponent
  have e1 := norm_add_sq_1 y z
  have e2 := norm_add_sq_1 (A.map_105 P y) (A.map_105 P z)
  rw [DenseRationalPlaceSystem.integrality_test_map_residue, DenseRationalPlaceSystem.integrality_test_map_residue] at e2
  rw [DenseRationalPlaceSystem.integrality_test_map_residue] at h2
  constructor <;> linarith

variable (ν : LocalDivisorSpaces A) {S : A.M.Sub ι}
include d in
theorem lattice_energy_nonneg (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (hS : A.GeneratedSublattice S) (n : A.X ℓ) :
    0 ≤ A.prime_matrix_weight ℓ t S n := by
  have hK : (A.pl ℓ).T.PrincipalPartBasis (A.disjoint_average_norm_dist_bounds ℓ S ⊓ int_102.Sub.exi_108 t ⊥) := by
    rw [← DenseRationalPlaceSystem.map_inf_int_matrix_ker]
    exact (A.prime_congruence_1 ℓ _).1
  have := (A.pl ℓ).T.relative_subobject_weight_le (n := n.pt.1) t (A.prime_congruence_1 ℓ S).1 hK (A.prime_congruence_1 ℓ (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t S)).1
    (A.local_subspace_map ℓ t S) (DenseRationalPlaceSystem.prime_bound_sum_ne_top ℓ (d.summable t S hS)) n.pt.2
  rw [← DenseRationalPlaceSystem.map_inf_int_matrix_ker] at this
  simp only [DenseRationalPlaceSystem.prime_matrix_weight, DenseRationalPlaceSystem.local_subspace_mass, DenseRationalPlaceSystem.prime_subspace_weight]
  linarith
theorem _root_.Ari_102.DenseRationalPlaceSystem.local_term_zero_of_left_inverse [DecidableEq ι] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1) (S : A.M.Sub ι) (n : A.X ℓ) : A.prime_matrix_weight ℓ t S n = 0 := by
  simp [DenseRationalPlaceSystem.prime_matrix_weight, DenseRationalPlaceSystem.matrix_weight_eq_to_real, DenseRationalPlaceSystem.matrix_defect_eq_zero_of_left_inverse ℓ h, DenseRationalPlaceSystem.local_bound_image_eq_bot_of_left_inverse h, DenseRationalPlaceSystem.masked_coefficient_bot,
    DenseRationalPlaceSystem.local_subspace_mass_unit_invariant ℓ h]
theorem local_global_sum_decomposition (t : Matrix κ ι ℤ) (hS : A.GeneratedSublattice S) :
    d.compact_chart_density_gluing S t = d.local_divisor_weight_1 ν S - d.local_divisor_weight_1 ν (local_bound_matrix_image t S) - d.local_divisor_weight_1 ν (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t S) +
      (∑ ℓ ∈ ν.supp, Real.log ℓ * A.prime_matrix_weight ℓ t S (ν.n ℓ) +
        ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, Real.log ℓ.1 * A.prime_subspace_weight ℓ.1 t S) := by
  have h2 := (DenseRationalPlaceSystem.summable_log_prime_matrix_measure (d.summable t S hS)).sum_add_tsum_compl (s := ν.supp)
  change _ + ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, _ = _ at h2
  simp only [compact_chart_density_gluing, local_divisor_weight_1, DenseRationalPlaceSystem.local_component_lifting, DenseRationalPlaceSystem.prime_matrix_weight, ← h2, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring
theorem sum_log_prime_weight_le (t : Matrix κ ι ℤ) (hS : A.GeneratedSublattice S) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    d.local_divisor_weight_1 ν S - d.local_divisor_weight_1 ν (local_bound_matrix_image t S) - d.local_divisor_weight_1 ν (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t S) + ∑ ℓ ∈ s, Real.log ℓ * A.prime_subspace_weight ℓ t S ≤
      d.compact_chart_density_gluing S t := by
  have hsum := DenseRationalPlaceSystem.summable_log_prime_matrix_measure (d.summable t S hS)
  have h1 := hsum.sum_le_tsum (ν.supp ∪ s) fun ℓ _ =>
    mul_nonneg (log_prime_nonneg ℓ) (by rw [DenseRationalPlaceSystem.matrix_weight_eq_to_real]; exact ENNReal.toReal_nonneg)
  rw [Finset.sum_union hs.symm] at h1
  have h2 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.lattice_energy_nonneg ℓ t hS (ν.n ℓ)) (log_prime_nonneg ℓ)
  simp only [DenseRationalPlaceSystem.prime_matrix_weight, mul_zero, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const_zero] at h2
  simp only [local_divisor_weight_1, compact_chart_density_gluing, DenseRationalPlaceSystem.local_component_lifting] at h1 ⊢
  linarith
theorem trivial_divisor_degree (S : A.M.Sub ι) : d.local_divisor_weight_1 (LocalDivisorSpaces.triv A) S = d.deg S := by
  simp [local_divisor_weight_1, LocalDivisorSpaces.triv]
theorem log_triv_eq_degree (y : A.M.F) : d.local_divisor_weight (LocalDivisorSpaces.triv A) y = d.D y := by
  simp [local_divisor_weight, LocalDivisorSpaces.triv]
theorem local_divisor_weight_bot : d.local_divisor_weight_1 ν (⊥ : A.M.Sub ι) = 0 := by
  simp [local_divisor_weight_1, degree_bound_of_coordinates_mem, DenseRationalPlaceSystem.masked_coefficient_bot]
theorem local_divisor_weight_top : d.local_divisor_weight_1 ν (⊤ : A.M.Sub ι) = 0 := by
  simp [local_divisor_weight_1, degree_top_1, DenseRationalPlaceSystem.top_coeff_eq_zero_of_density_eq_zero _ (ν.compact_chart_density_gluing _)]
theorem split_matrix_decomposition [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : A.GeneratedSublattice S) :
    d.compact_chart_density_gluing S t = d.local_divisor_weight_1 ν S - d.local_divisor_weight_1 ν (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t S) := by
  simp [compact_chart_density_gluing, local_divisor_weight_1, DenseRationalPlaceSystem.local_bound_image_eq_bot_of_left_inverse h, degree_bound_of_coordinates_mem, DenseRationalPlaceSystem.local_subspace_mass_unit_invariant _ h, DenseRationalPlaceSystem.local_component_lifting, DenseRationalPlaceSystem.matrix_weight_eq_to_real,
    DenseRationalPlaceSystem.matrix_defect_eq_zero_of_left_inverse _ h]
theorem local_divisor_weight_add {S' : A.M.Sub κ} (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') :
    d.local_divisor_weight_1 ν (is_big_o_finset_sum S S') = d.local_divisor_weight_1 ν S + d.local_divisor_weight_1 ν S' := by
  simp only [local_divisor_weight_1, d.sum_index_submodule S S' hS hS', DenseRationalPlaceSystem.local_subspace_mass_add, mul_add, Finset.sum_add_distrib]
  ring
theorem local_weight_generated_sum {U : ι → A.M.Sub Unit} (h : ∀ j, A.GeneratedSublattice (U j)) :
    d.local_divisor_weight_1 ν (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = ∑ j, d.local_divisor_weight_1 ν (U j) := by
  simp only [local_divisor_weight_1, d.sum_transform_degree h, DenseRationalPlaceSystem.local_mass_direct_sum, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
theorem local_divisor_weight_eq_neg_integral (h : A.type_a_weight_parity_condition y) : d.local_divisor_weight ν y = -∫ a, d.local_divisor_weight_1 ν (y.step a) := by
  have hb (ℓ : Nat.Primes) : Integrable fun a => A.local_subspace_mass ℓ (y.step a) (ν.n ℓ) :=
    Mri_100.integrable_comp_step_1 h.1 (A.local_subspace_mass ℓ · (ν.n ℓ)) (DenseRationalPlaceSystem.masked_coefficient_bot ℓ _) (DenseRationalPlaceSystem.top_coeff_eq_zero_of_density_eq_zero ℓ (ν.compact_chart_density_gluing ℓ))
  simp only [local_divisor_weight, D, local_divisor_weight_1, DenseRationalPlaceSystem.eq_step_integral_of_vanishing _ h.1 (ν.compact_chart_density_gluing _)]
  rw [integral_add (d.integrable_step_of_parity h) (integrable_finsetSum _ fun ℓ _ => (hb ℓ).const_mul _),
    integral_finsetSum _ fun ℓ _ => (hb ℓ).const_mul _]
  simp only [integral_const_mul]
  ring
theorem divisor_weight_eq_neg_sum (h : A.type_a_weight_parity_condition y) {R : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) :
    d.local_divisor_weight ν y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.local_divisor_weight_1 ν (y.step i) := by
  rw [d.local_divisor_weight_eq_neg_integral ν h, (scale_radius_one_iff.2 hy).integral_step_eq_sum_1 one_pos _ (d.local_divisor_weight_bot ν) (d.local_divisor_weight_top ν)
    (r := R) (by simp)]
  simp
theorem _root_.Ari_102.DenseRationalPlaceSystem.local_mass_eq_sum_steps (ℓ : Nat.Primes) {R : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) (n : A.X ℓ)
    (hn : (A.pl ℓ).compact_chart_density_gluing n = 0) : (A.pl ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.local_subspace_mass ℓ (y.step i) n := by
  have hm := scale_radius_one_iff.2 hy
  rw [DenseRationalPlaceSystem.eq_step_integral_of_vanishing ℓ (hm.finite_range_of_map_mem_finset one_pos) hn,
    hm.integral_step_eq_sum_1 one_pos (fun S => A.local_subspace_mass ℓ S n) (DenseRationalPlaceSystem.masked_coefficient_bot ℓ n) (DenseRationalPlaceSystem.top_coeff_eq_zero_of_density_eq_zero ℓ hn) (r := R) (by simp)]
  simp
theorem local_divisor_weight_add_le {C : ℝ} (hC : d.measure_bound_condition C) (hδ : 0 < δ) (hR : δ ≤ R) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z)
    (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R) :
    d.local_divisor_weight ν (y ⊞₂ z) ≤ d.local_divisor_weight ν y + d.local_divisor_weight ν z + C * R * Real.log (2 * R / δ) := by
  have hb := hC y z δ R hδ hR exists_map_of_commuting_action finite_of_separating_valuations hy hz
  have hc := (d.summable_log_prime_weights hδ exists_map_of_commuting_action finite_of_separating_valuations hy hz).sum_le_tsum ν.supp fun ℓ _ =>
    mul_nonneg (log_prime_nonneg ℓ) (DenseRationalPlaceSystem.scale_expression_nonneg ℓ y z)
  have hl := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.local_gradient_error_le hδ exists_map_of_commuting_action finite_of_separating_valuations hy hz ℓ _ (ν.compact_chart_density_gluing ℓ)) (log_prime_nonneg ℓ)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hl
  simp only [local_divisor_weight, profile_distance] at hb ⊢
  linarith
theorem _root_.Ari_102.DenseRationalPlaceSystem.weighted_bound_eq_prime_sum {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) (s : Finset Nat.Primes)
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) : A.local_exponent_sum_sub_correction u y z = ∑ ℓ ∈ s, A.prime_shift_pairing ℓ u y z :=
  finsum_eq_sum_of_support_subset _ fun ℓ hℓ =>
    Classical.byContradiction fun hns => Function.mem_support.1 hℓ <| by
    rw [DenseRationalPlaceSystem.prime_shift_pairing, padicValInt.eq_zero_of_not_dvd fun hdvd => hns (hs ℓ hdvd), Nat.cast_zero,
      ((A.pl ℓ).filtration_projection_properties z z).2.2.2.1, Place_1.base_value_eq_zero, mul_zero]
theorem _root_.Ari_102.DenseRationalPlaceSystem.abs_weighted_bound_le_log {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) :
    |A.local_exponent_sum_sub_correction u y z| ≤ Real.log |(u : ℝ)| * (isi_100 z.exists_maximal_ideal_of_valuation * isi_100 y.exists_maximal_ideal_of_valuation) := by
  classical
  set s : Finset Nat.Primes := u.natAbs.primeFactors.subtype Nat.Prime
  have hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s := fun ℓ hℓ =>
    Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd.1 hℓ, Int.natAbs_ne_zero.2 hu⟩)
  set f : Nat.Primes → ℝ := fun ℓ => Real.log ℓ * (padicValInt ℓ u : ℝ)
  have hsum : ∑ ℓ ∈ s, f ℓ = Real.log |(u : ℝ)| := by
    refine (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique (has_sum_log_prime_mul_valuation u)
    simp [f, padicValInt.eq_zero_of_not_dvd fun h => hℓ (hs ℓ h)]
  have hloc : ∀ ℓ : Nat.Primes, |A.prime_shift_pairing ℓ u y z| ≤ f ℓ * (isi_100 z.exists_maximal_ideal_of_valuation * isi_100 y.exists_maximal_ideal_of_valuation) := fun ℓ => by
    have h_mem_2089 := ((A.pl ℓ).filtration_projection_properties z z).2.2.1 (padicValInt ℓ u) 0
    simp only [((A.pl ℓ).filtration_projection_properties z z).2.2.2.1] at h_mem_2089
    have hb := (A.pl ℓ).abs_coordinate_le_mul_dist y ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ u : ℝ≥0) • z))
    rw [h_mem_2089, NNReal.coe_zero, sub_zero, NNReal.abs_eq, NNReal.coe_natCast] at hb
    rw [DenseRationalPlaceSystem.prime_shift_pairing, abs_mul, abs_of_nonneg (log_prime_nonneg ℓ)]
    exact (mul_le_mul_of_nonneg_left hb (log_prime_nonneg ℓ)).trans_eq (by ring)
  rw [DenseRationalPlaceSystem.weighted_bound_eq_prime_sum hu y z s hs, ← hsum, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => hloc ℓ)

end SubspaceDegree
end Ari_102
