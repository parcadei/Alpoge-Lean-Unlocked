import P.CutoffDistLeOfRowBounds_M60317
import P.SuccessorIndexLeft_M78515
import P.LargeParameterBoundAdd_M40161
import P.PrimeLipschitzCriteria_M44023

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem dist_scaled_local_images_le (q : Nat.Primes) (m : ℕ) (y y' : A.M.F) :
    dist ((A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) ((A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.pl q).filtration_projection_properties _ _).1.trans ?_
  rw [Mri_100.filtration_value_smul, Mri_100.filtration_value_smul, MetricCone.dist_smul_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Mri_100.dist_normalize_le_of_zero (A.pl q).pairing_singleton_eq_integral y y') (Nat.cast_nonneg m)

private theorem dist_scaled_action_le (q : Nat.Primes) (g : configuration_permutation_subgroup) (m : ℕ) (y : A.M.F) :
    dist (g • (A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) ((A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) ≤
      m * dist (g • y) y := by
  rw [← (A.action_equivariant_and_weight_invariant q g _ y ((A.pl q).exists_fixed_tripotent_of_idempotent y)).1, A.toNormalizedMeasureAction.permutation_smul]
  exact dist_scaled_local_images_le q m (g • y) y

private theorem mul_log_le_quadratic {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have exh_100 : Real.log (2 * R) ≤ 2 * R :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := by gcongr
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

omit [Fintype ι] [DecidableEq ι] in
private theorem two_le_parameter_pow (h : K.LargeParameterBounds) : 1 + 1 ≤ K.Q ^ 59 := by
  have := h.hundred_mul_pow_le_pow_1 (i := 0) (j := 59) (by norm_num)
  rw [pow_zero] at this
  omega

namespace PrimePowerLogWindow
variable {R : PrimeMeasureConfiguration K dep τ} {q : Nat.Primes} {m : ℕ}

theorem prime_power_condition_of_log_window (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (hg : PrimePowerLogWindow R q m) :
    R.prime_level_condition_3 q m := by
  have hloc : ∀ α, Loc (R.Z α) := R.finite_index_condition_3.1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have extended_function_family := (K.smooth_homogeneous_pair h (Z' := R.Z) 1 R.finite_index_condition_3 (fun α => (tagged_coordinate_size_and_weight h α).2)
    (coordinate_card_bounds h hs).1).2.1
  have hc := two_le_parameter_pow h
  have hy := (LevelParameters.weighted_residue_condition_1.large_parameter_comparison h extended_function_family R.representation_data R.local_section_value_2.2 (by norm_num) (by norm_num)
    hc).1
  have hd : dist ((A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • R.yp)) (R.dis_101 q m) ≤
      m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.prime_sum_constant + (K.number_field_rank_parameter 60 + K.number_field_rank_parameter 60 + 1)) := by
    refine (dist_scaled_local_images_le q m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left ?_ hm)
    rw [dist_comm]
    linarith [(abs_le.1 hy).2, prime_sum_le_quadratic h hs]
  have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
    rw [h.cancel_scale_powers K.π (a := 15) (i := 5) (j := 20) rfl]
    have := h.hundred_mul_pow_le_pow (i := 0) (j := 5) (by norm_num)
    rw [pow_zero] at this
    exact div_le_div_of_nonneg_left h.analytic_component_size.1.le (by norm_num) (by linarith)
  have e1 : (K.Q : ℝ) ^ 15 * (m * K.number_field_rank_parameter 59) = m * K.number_field_rank_parameter 44 := by
    rw [mul_left_comm, h.pow_mul_log_bound_shift (a := 15) (i := 44) rfl]
  have h_le_3344 := h.hundred_mul_pow_le_pow (i := 0) (j := 2) (by norm_num)
  have h_le_3210 := h.log_scale_antitone (i := 0) (j := 44) (by norm_num)
  have h_le_2297 := h.log_scale_antitone (i := 0) (j := 60) (by norm_num)
  rw [K.log_bound_zero] at h_le_3210 h_le_2297
  have hunit : K.number_field_rank_parameter 44 +
      2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.prime_sum_constant + (K.number_field_rank_parameter 60 + K.number_field_rank_parameter 60 + 1)) ≤
      2 * (K.Q : ℝ) ^ 2 * K.prime_sum_constant := by
    nlinarith [h.one_le_prime_sum_constant]
  refine ((generator_depth_estimate h hs hloc (div_nonneg h.analytic_component_size.1.le (h.q_pow_pos 20).le)
    (mul_nonneg hm (h.log_scale_pos 59).le) hg.step).prime_condition_change_point (R.dis_101 q m)).mono hp ?_
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left hunit hm]

theorem discrete_coordinate_log_bound (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ)
    (hg : PrimePowerLogWindow R q m) (g : configuration_permutation_subgroup) (hoff : residue_family_comparison_1 (permute_configuration_1 g (R.Z ∘ Sum.inl)) (R.Z ∘
        Sum.inl) K.π) :
    dist (g • R.dis_101 q m) (R.dis_101 q m) ≤ m * (3 * K.number_field_rank_parameter 60) := by
  have h_loc_16461 : modular_profile_condition (R.Z ∘ Sum.inl) (tagged_coordinate_weight K dep ∘ Sum.inl) 0 :=
    auxiliary_arithmetic_condition_holds.1 R.Z (tagged_coordinate_weight K dep) 0 R.finite_index_condition_3 ⟨Sum.inl, Sum.inl_injective⟩
  have extended_function_family := (K.smooth_homogeneous_pair h (Z' := R.Z ∘ Sum.inl) 1 h_loc_16461 (fun α => (tagged_coordinate_size_and_weight h _).2)
    (coordinate_card_bounds h hs).2.1).2.1
  have hc := two_le_parameter_pow h
  have h_cont_63 := (R.left_representation.smul h g fun α => R.finite_index_condition_3.1 (Sum.inl α)).residue_condition_of_succ h (i := 99) hoff
  have hy := (LevelParameters.weighted_residue_condition_1.large_parameter_comparison h extended_function_family h_cont_63 R.left_representation (by norm_num) (by norm_num) hc)
  have : dist (g • R.y₀) R.y₀ ≤ 3 * K.number_field_rank_parameter 60 := by
    linarith [(abs_le.1 hy.1).2, hy.2.2.2.2, h.one_le_number_field_log_bound_of_le_sixty (i := 60) le_rfl]
  exact (dist_scaled_action_le q g m R.y₀).trans (mul_le_mul_of_nonneg_left this m.cast_nonneg)

theorem log_bound_of_prime_power_window (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (hg : PrimePowerLogWindow R q m) :
    residue_weight_condition K q (R.dis_101 q m) := by
  have extended_function_family := (K.smooth_homogeneous_pair h (Z' := R.Z) 1 R.finite_index_condition_3 (fun α => (tagged_coordinate_size_and_weight h α).2)
    (coordinate_card_bounds h hs).1).2.1
  have hc := two_le_parameter_pow h
  have hy := (LevelParameters.weighted_residue_condition_1.large_parameter_comparison h extended_function_family R.representation_data R.representation_data (by norm_num) (by norm_num)
    hc).2.2.1
  have hN : 0 ≤ isi_100 R.y₀.exists_maximal_ideal_of_valuation := by
    rw [← Place_1.dist_basepoint_eq_filtration_value (A.pl q)]
    exact dist_nonneg
  have hlu : m * Real.log (q : ℕ) ≤ K.prime_sum_constant_3 := by linarith [hg.hi, h.degree_cost_le_iterate.1]
  have h_le_1325 : K.number_field_rank_parameter 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.prime_sum_constant / 2 * K.J := by
    have h1 := h.log_scale_antitone (i := 0) (j := 73) (by norm_num)
    have h2 := h.hundred_mul_pow_le_pow (i := 0) (j := 8) (by norm_num)
    rw [K.log_bound_zero, pow_zero] at *
    exact mul_le_mul_of_nonneg_right (by nlinarith [h.prime_constant_pos]) h.scale_j_pos.le
  unfold residue_weight_condition PrimeMeasureConfiguration.dis_101
  rw [Place_1.dist_basepoint_eq_filtration_value, Mri_100.filtration_value_smul, gauss_valuation_smul, NNReal.coe_natCast]
  calc Real.log (q : ℕ) * (m * isi_100 R.y₀.exists_maximal_ideal_of_valuation) = (m * Real.log (q : ℕ)) * isi_100 R.y₀.exists_maximal_ideal_of_valuation := by ring
    _ ≤ K.prime_sum_constant_3 * (meromorphic_valuation_condition_2.prime_cutoff_pairing K.level (extend_weight_by_zero K dep τ) 0 + K.number_field_rank_parameter                                60) :=
        by
        gcongr
        · exact h.prime_sum_constant_pos.le
        · linarith [(abs_le.1 hy).2]
    _ = K.prime_sum_constant_3 * meromorphic_valuation_condition_2.prime_cutoff_pairing K.level (extend_weight_by_zero K dep τ) 0 + K.number_field_rank_parameter                                 73 *
        K.J := by
        rw [mul_add, K.log_bound_shift_identity]
    _ ≤ (K.Q : ℝ) ^ 8 * K.prime_sum_constant * K.J := by
        linarith [extended_weight_sum_le h hs]

theorem finsum_over_fiber_eq_base_add_ite (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (hg : PrimePowerLogWindow R q m) :
    PrimeConfigurations.AlmostSuperadditiveObservable K.level R.I (fun y => -PrimeCounting_1.prime_fiber_weight d q (R.dis_101 q m) y)
      ((K.Q : ℝ) ^ 8 * K.prime_sum_constant * K.J) (K.number_field_rank_parameter 60 * K.J) (K.J / (K.Q : ℝ) ^ 60) := by
  have hvol : (A.pl q).compact_chart_density_gluing (R.dis_101 q m) = 0 := ((A.pl q).filtration_projection_properties _ 0).2.1
  refine ⟨fun y z hy hz => ?_, fun g y hg' hy => ?_, fun y hy => ?_⟩
  · have := (PrimeCounting_1.prime_lipschitz_criteria.large_parameter_bound_add A d q (R.dis_101 q m) hvol).2 K.level.combined_degree_bound_4 y z
      K.level.unimodular_lift_bound_2 K.level.uniform_box_bounds_1.box
      K.level.le_floor_1 hy.1 hz.1 hy.2.1 hz.2.1
    have := mul_log_le_quadratic K.level.uniform_box_bounds_1.nonneg K.level.le_floor_1
    linarith [h.height_margin_inequality]
  · obtain ⟨I', hdisj, h_loc_25116⟩ := hg'
    have h_le_267 : residue_family_comparison_1 (permute_configuration_1 g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π := by
      rw [show permute_configuration_1 g (R.Z ∘ Sum.inl) = R.Z ∘ Sum.inl from
        funext fun x => PrimeLocalAnalysis.Renaming.reindex_eq_self_of_depends_on h_loc_25116 hdisj.symm (R.left_depends_on_primes x)]
      exact (show residue_family_comparison_1 (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) 0 by simp [residue_family_comparison_1, PrimeLocalAnalysis.thi_100]).trans
        h.analytic_component_size.1.le
    have hd := hg.discrete_coordinate_log_bound h hs g h_le_267
    have e1 := (PrimeCounting_1.prime_lipschitz_criteria.intermediate_field_valuation_spec A d q g (g⁻¹ • R.dis_101 q m)).2.2.1 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (PrimeCounting_1.prime_lipschitz_criteria.lipschitz A d q (g⁻¹ • R.dis_101 q m) (R.dis_101 q m)
      ((A.density_smul q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.dis_101 q m) (R.dis_101 q m) =
        dist (g • R.dis_101 q m) (R.dis_101 q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have hn : 0 ≤ isi_100 y.exists_maximal_ideal_of_valuation := dist_nonneg
    have thr_100 : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have := h.hundred_mul_pow_le_pow (i := 0) (j := 13) (by norm_num)
      have := h.power_mul_prime_sum_constant_eq_target
      nlinarith [hg.hi, h.degree_cost_le_iterate.1, h.prime_sum_constant_pos]
    have exists_square_parameter_configuration : Real.log ((q : ℕ) : ℝ) * (isi_100 y.exists_maximal_ideal_of_valuation * dist (g⁻¹ • R.dis_101 q m) (R.dis_101 q m))
        ≤ K.number_field_rank_parameter 60 * K.J * isi_100 y.exists_maximal_ideal_of_valuation := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (isi_100 y.exists_maximal_ideal_of_valuation * dist (g • R.dis_101 q m) (R.dis_101 q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (isi_100 y.exists_maximal_ideal_of_valuation * (m * (3 * K.number_field_rank_parameter 60))) := by gcongr
        _ = K.number_field_rank_parameter 60 * isi_100 y.exists_maximal_ideal_of_valuation * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.number_field_rank_parameter 60 * isi_100 y.exists_maximal_ideal_of_valuation * K.J := by
          gcongr
          exact mul_nonneg (h.log_scale_pos 60).le hn
        _ = K.number_field_rank_parameter 60 * K.J * isi_100 y.exists_maximal_ideal_of_valuation := by ring
    change -PrimeCounting_1.prime_fiber_weight d q (R.dis_101 q m) y - K.number_field_rank_parameter 60 * K.J * isi_100 y.exists_maximal_ideal_of_valuation ≤
      -PrimeCounting_1.prime_fiber_weight d q (R.dis_101 q m) (A.toNormalizedMeasureAction.aeval_preserves_congruence g y)
    rw [e1]
    linarith [(abs_le.1 e2).2]
  · calc -PrimeCounting_1.prime_fiber_weight d q (R.dis_101 q m) y
        ≤ Real.log ((q : ℕ) : ℝ) * dist (R.dis_101 q m) ProjectiveKobayashiChain.o * isi_100 y.exists_maximal_ideal_of_valuation :=
          (PrimeCounting_1.prime_lipschitz_criteria.lipschitz A d q _ _ hvol hvol).2.2.2.1 y hy.1
      _ ≤ (K.Q : ℝ) ^ 8 * K.prime_sum_constant * K.J * isi_100 y.exists_maximal_ideal_of_valuation :=
          mul_le_mul_of_nonneg_right (hg.log_bound_of_prime_power_window h hs) dist_nonneg

end PrimePowerLogWindow

end ExplicitBounds_1.RationalUltrascale
