module

public import P.HypersurfacePresentationInr_M57269
public import P.SmallRangeEquivariantBound_M02534
public import P.LeExpShiftIffMulLeExp_M22597
public import P.EventuallyMulLogLeSq_M77737
public import P.ConfigurationMapNormalization_M39691
public import P.UniformizationOfCompatibility_M82972
public import P.FiniteWeightedFiberBound_M12591
public import P.WeightedFiberComparison_M05796
public import P.PrimeParameterGrowthBound_M34292
public import P.UniformCoordinatesAtGoodPrime_M47719
public import P.SiegelUniformizationUnit_M46797

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open LocalFieldMeasures.RealLogEstimate

namespace LocalFieldMeasures.AdelicIntegration_3


set_option maxHeartbeats 800000 in
theorem auxiliary_measure_parameter_bound (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
    ∀ bi : Fin GeneratedFunctionAlgebra.I × Fin R.exists_denominator_dual_derivation_basis,
      (haveI := GeneratedFunctionAlgebra.modulus_ne_zero; R.ℛ.pow_100 (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S (.inr bi))) GeneratedFunctionAlgebra.q (X (.inr bi))).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      GeneratedFunctionAlgebra.w.WeightedFiberEstimate (haveI := GeneratedFunctionAlgebra.modulus_ne_zero; R.ℛ.pow_100 (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S (.inr bi))) GeneratedFunctionAlgebra.q (X (.inr bi)))
        (GeneratedFunctionAlgebra.x ^ ((a + 12) * (cH + 1))) (GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x ^ (-(10 * a + 70))) (GeneratedFunctionAlgebra.x ^ (-(2 * a + 20))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := AuxiliaryParameterBounds.configuration_map_normalization (L := L) β₀ A a K₀ Q cH
  obtain ⟨cG, hG⟩ := NumberFieldMeasure_14.eventually_auxiliary_arithmetic_bound (L := L) β₀ A a K₀ Q cH
  obtain ⟨relation_idempotent_presentation, blo_104⟩ := NumberFieldLattice.auxiliary_arithmetic_estimate hH β₀ A a K₀ Q cH
  refine ⟨max cF (max cG relation_idempotent_presentation), fun h_arg_5990 hc eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨modular_invariant_identity, fintype_matrix_fiber⟩ := hF h_arg_5990 (le_trans (le_max_left _ _) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨h_loc_23127, h_loc_3277⟩ := hG h_arg_5990 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨h_le_8477, h_loc_4494⟩ := blo_104 h_arg_5990 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max (max modular_invariant_identity h_loc_23127) (max h_le_8477 (100000 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1))),
    fun GeneratedFunctionAlgebra R hx X SiegelGeometryCoreHypotheses h_le_664 bi => ?_⟩
  have := GeneratedFunctionAlgebra.modulus_ne_zero
  have hxF : modular_invariant_identity ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_loc_22605 : h_loc_23127 ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxJ : h_le_8477 ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxd : 100000 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ GeneratedFunctionAlgebra.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  rw [← hd] at hxd
  obtain ⟨-, -, -, h_loc_14658, h_loc_5708, -⟩ := fintype_matrix_fiber GeneratedFunctionAlgebra R hxF
  obtain ⟨g, -, -, -, -, h_mem_1067⟩ := h_loc_3277 GeneratedFunctionAlgebra R h_loc_22605 bi
  have J := fun τ => (h_loc_4494 GeneratedFunctionAlgebra R hxJ bi τ).some
  have h_loc_20584 : siegel_uniformization_1 (X (.inr bi)) := R.uniformization_of_compatibility h_le_664 (.inr bi)
  have h_le_4383 : 1 ≤ d := by rw [hd]; exact Fintype.card_pos
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast h_le_4383
  have hx1 : 1 ≤ GeneratedFunctionAlgebra.x := by linarith
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have hdx : 8 * (d : ℝ) ≤ GeneratedFunctionAlgebra.x := by linarith
  have ha : 0 ≤ a := R.parameter_nonneg
  have hD1 : (1 : ℝ) ≤ Fintype.card GeneratedFunctionAlgebra.w.D := by exact_mod_cast GeneratedFunctionAlgebra.w.one_le_card_domain
  have h_loc_17554 : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) ≤ GeneratedFunctionAlgebra.w.extension_set_of_finset := GeneratedFunctionAlgebra.w.card_domain_le_bound
  have h_ne_85 : 1 ≤ GeneratedFunctionAlgebra.w.extension_set_of_finset := hD1.trans h_loc_17554
  have h_loc_23286 : Real.log GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have h_le_2120 : GeneratedFunctionAlgebra.w.extension_set_of_finset ≤ GeneratedFunctionAlgebra.x := by
    have h1 : GeneratedFunctionAlgebra.w.extension_set_of_finset ≤ GeneratedFunctionAlgebra.w.extension_set_of_finset ^ 10 := le_self_pow₀ h_ne_85 (by norm_num)
    have h2 := GeneratedFunctionAlgebra.exists_normal_closure_valuations.extension_set_le
    linarith
  have hne_103 : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) ≤ GeneratedFunctionAlgebra.x := h_loc_17554.trans h_le_2120
  have h_le_5451 : 100 ≤ R.Z := R.number_field_measure_eq
  have map_zeta_ratio : 1 ≤ R.Z := by linarith
  have hh : R.Z ^ 100 ≤ GeneratedFunctionAlgebra.h := (pow_le_pow_right₀ map_zeta_ratio (by omega)).trans R.scale_pow_le_height
  have h_le_3732 : 1 ≤ GeneratedFunctionAlgebra.h := (one_le_pow₀ map_zeta_ratio).trans hh
  have hc1 : 1 ≤ c := R.one_le_height_constant.trans R.height_constant_le
  have h_loc_22210 : 100 ≤ GeneratedFunctionAlgebra.sc.T := GeneratedFunctionAlgebra.sc.hundred_le_thirtieth_power
  have h_loc_7722 : 1 ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 (by linarith)
  have h_loc_21429 : GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.sc.T ≤ GeneratedFunctionAlgebra.sc.G := (le_self_pow₀ h_loc_7722 (by omega)).trans GeneratedFunctionAlgebra.exists_normal_closure_valuations.bound_eq_trans
  have h_le_4297 : GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.sc.T ≤ GeneratedFunctionAlgebra.sc.lo := (le_self_pow₀ h_loc_7722 (by omega)).trans GeneratedFunctionAlgebra.exists_normal_closure_valuations.lower_scale_ge
  have h_le_4055 : 1 ≤ GeneratedFunctionAlgebra.sc.ω.Λ := (one_le_pow₀ h_loc_7722).trans GeneratedFunctionAlgebra.exists_normal_closure_valuations.bound_trans_eq
  have h_le_4740 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.one_lt.le
  have hxp : 1 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have h_le_1232 : GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ h_le_4740
    calc GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_left (by linarith) h1
      _ ≤ R.Z := R.power_product_le_z
  have h_loc_21712 : GeneratedFunctionAlgebra.x ≤ R.Z := by
    have : GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := by
      conv_lhs => rw [← Real.rpow_one GeneratedFunctionAlgebra.x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith
  have h_le_3848 : 0 ≤ 4 * (a + 30) := by linarith
  have h_loc_4302 : GeneratedFunctionAlgebra.x ^ (10 * a + 70) ≤ R.Z ^ 3 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (pow_mul_le_pow hx1 h_le_3848 h_le_1232 3)
  have h_loc_11658 : GeneratedFunctionAlgebra.x ^ (20 * (a + 12)) ≤ R.Z ^ 5 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (pow_mul_le_pow hx1 h_le_3848 h_le_1232 5)
  have hP2 : GeneratedFunctionAlgebra.x ^ (8 * a + 240) ≤ R.Z ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (pow_mul_le_pow hx1 h_le_3848 h_le_1232 2)
  have h_le_4069 : GeneratedFunctionAlgebra.x ^ ((a + 12) * cH) ≤ R.q₀ :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans R.generator_pow_le_threshold
  have h_loc_25127 : (R.q₀ : ℝ) ≤ R.Z := by
    have h1 : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      le_self_pow₀ h_le_4740 (by have := Fintype.card_pos (α := L ≃ₐ[ℚ] L); omega)
    calc (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := h1
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_right (by positivity) hxp
      _ ≤ R.Z := R.power_product_le_z
  have h_le_6192 : GeneratedFunctionAlgebra.x ^ ((a + 12) * cH) ≤ R.Z := h_le_4069.trans h_loc_25127
  have h_loc_12370 : 1 ≤ GeneratedFunctionAlgebra.x ^ ((a + 12) * cH) :=
    Real.one_le_rpow hx1 (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have h_le_6995 : 100 ≤ R.sc'.T := R.sc'.hundred_le_thirtieth_power
  have hlo_132 : 0 < R.sc'.T := by linarith
  have h_loc_6340 : 1 ≤ eq_zero_of_forall_lie_eq_zero := by
    rcases Nat.eq_zero_or_pos eq_zero_of_forall_lie_eq_zero with h0 | h0
    · have key : ∀ k : ℕ, k = 0 → R.Z ^ k = 1 := fun k hk => by rw [hk, pow_zero]
      have h := R.sc'.hundred_le_thirtieth_power
      have h2 : R.sc'.T = 1 := R.scale_eq_pow.trans (key eq_zero_of_forall_lie_eq_zero h0)
      linarith
    · exact h0
  have h_le_8227 : R.Z ≤ R.sc'.T := by rw [R.scale_eq_pow]; exact le_self_pow₀ map_zeta_ratio (by omega)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = R.sc'.T⁻¹ := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have h_loc_23778 : s * R.sc'.T = 1 := by rw [hs]; exact inv_mul_cancel₀ hlo_132.ne'
  have hs1 : s ≤ 1 / 100 := by rw [hs, one_div]; exact inv_anti₀ (by norm_num) h_le_6995
  have h_le_3224 : R.sc'.e ≤ s := by rw [hs, ← one_div]; exact R.sc'.linear_count_le_log_cube
  have h_mem_2368 : R.sc'.τ ≤ s ^ 8 := by
    have h1 : R.sc'.e / R.sc'.T ≤ s ^ 2 := by
      rw [div_eq_mul_inv, ← hs, sq]; exact mul_le_mul_of_nonneg_right h_le_3224 hs0.le
    have h2 : 0 ≤ R.sc'.e / R.sc'.T := div_nonneg R.sc'.ramification_index_pos.le hlo_132.le
    calc R.sc'.τ ≤ (R.sc'.e / R.sc'.T) ^ 4 := R.sc'.tau_eq_1
      _ ≤ (s ^ 2) ^ 4 := pow_le_pow_left₀ h2 h1 4
      _ = s ^ 8 := by rw [← pow_mul]
  have h_loc_11946 : com_125.exists_uniform_approximation_exponent (2 * R.sc'.τ) R.sc'.T ≤ 4 * s ^ 2 :=
    approximation_exponent_le_four_sq R.sc'.tau_pos.le hs0 hs1 h_loc_23778 h_mem_2368
  have h_le_2790 : R.sc'.e ≤ s ^ 4 := by
    rw [R.e'_eq, hs, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) R.four_le_parameter)
  have h_loc_6344 : R.sc'.e * R.sc'.T ^ 2 ≤ s ^ 2 := by
    have h : s ^ 4 * R.sc'.T ^ 2 = s ^ 2 := by
      calc s ^ 4 * R.sc'.T ^ 2 = s ^ 2 * (s * R.sc'.T) ^ 2 := by ring
        _ = s ^ 2 := by rw [h_loc_23778]; ring
    rw [← h]; exact mul_le_mul_of_nonneg_right h_le_2790 (by positivity)
  have det_eq_weight_two_minor : s ^ 2 ≤ GeneratedFunctionAlgebra.x ^ (-(8 * a + 240)) := by
    rw [Real.rpow_neg hx0.le, hs, inv_pow]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) (hP2.trans (pow_le_pow_left₀ (by linarith) h_le_8227 2))
  have hn : GeneratedFunctionAlgebra.sc.n ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by
    have h_loc_12726 : 1 ≤ Real.log GeneratedFunctionAlgebra.x := by
      rw [Real.le_log_iff_exp_le hx0]
      have := Real.exp_one_lt_d9
      linarith
    have h1 : GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 := le_mul_of_one_le_right hx0.le (one_le_pow₀ h_loc_12726)
    rw [GeneratedFunctionAlgebra.exists_normal_closure_valuations.n_eq]
    exact Nat.ceil_mono h1
  have h_le_8054 : R.sc'.lo⁻¹ ≤ R.sc'.τ := by
    have h_ne_zero_1056 : 0 < R.finite_ball_data.β := by
      refine lt_of_lt_of_le ?_ R.ratio_le_beta
      have : 0 < (R.q₀ : ℝ) := by linarith
      positivity
    have hxq : GeneratedFunctionAlgebra.x ≤ (R.q₀ : ℝ) ^ 2 := by
      have h1 : GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x ^ ((a + 12) * cH + 10 * (a + 8)) := by
        conv_lhs => rw [← Real.rpow_one GeneratedFunctionAlgebra.x]
        exact Real.rpow_le_rpow_of_exponent_le hx1
          (by have := mul_nonneg (by linarith : (0 : ℝ) ≤ a + 12) (Nat.cast_nonneg (α := ℝ) cH); linarith)
      exact h1.trans (R.generator_pow_le_threshold.trans (le_self_pow₀ h_le_4740 (by norm_num)))
    have h_le_6179 : R.finite_ball_data.β ≤ R.sc'.lo := by
      rw [R.lower_scale_eq]
      have rat_norm_inv_two_le_one : 0 < (R.q₀ : ℝ) ^ 2 := by positivity
      have h1 : GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x / (R.q₀ : ℝ) ^ 2 ≤ GeneratedFunctionAlgebra.h := by
        rw [div_le_iff₀ rat_norm_inv_two_le_one]; nlinarith
      have h2 : GeneratedFunctionAlgebra.h ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
      linarith [R.beta_le]
    exact (inv_anti₀ h_ne_zero_1056 h_le_6179).trans R.weight_condition_1.1.1.2
  have h_loc_11213 : ∀ P ∈ R.sc'.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ GeneratedFunctionAlgebra.sc.n),
      GeneratedFunctionAlgebra.w.prime_power_lift_condition_1 P GeneratedFunctionAlgebra.sc.n R.sc'.τ E (GeneratedFunctionAlgebra.w.conjugate_integer_family τ (X (.inr bi))) := by
    intro P hP τ
    have : NeZero ((P : ℕ) ^ GeneratedFunctionAlgebra.sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have h_loc_14536 : P ∈ GeneratedFunctionAlgebra.w.GermExpressionBound := GeneratedFunctionAlgebra.exists_normal_closure_valuations.index_condition_1.2.1 (by rw [← R.omega_eq_1]; exact hP)
    have h_loc_19448 : (P : ℝ) ≤ R.sc'.Y := (R.sc'.exists_computable_growth_exponent P hP).2
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
    have h_le_6454 : 1 ≤ R.sc'.Y := hP1.trans h_loc_19448
    have h_le_1780 : 1 ≤ R.sc'.lo := by rw [R.lower_scale_eq]; linarith
    have h_mem_1963 : ((P : ℝ) ^ GeneratedFunctionAlgebra.sc.n) * R.sc'.lo ≤ GeneratedFunctionAlgebra.q :=
      (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by linarith) h_loc_19448 _).trans (pow_le_pow_right₀ h_le_6454 hn))
        (by linarith)).trans h_loc_5708.1
    have h_ne_zero_1186 : 0 ≤ (P : ℝ) ^ GeneratedFunctionAlgebra.sc.n := by positivity
    have hm : (P : ℕ) ^ GeneratedFunctionAlgebra.sc.n ≤ GeneratedFunctionAlgebra.q := by
      have h : ((P : ℝ) ^ GeneratedFunctionAlgebra.sc.n) ≤ GeneratedFunctionAlgebra.q := (le_mul_of_one_le_right h_ne_zero_1186 h_le_1780).trans h_mem_1963
      exact_mod_cast h
    obtain ⟨E, h_loc_22855, h_arg_6789⟩ := com_125.Field.Quantitative_1.uniform_coordinates_at_good_prime GeneratedFunctionAlgebra.w (β := τ) (σ := Unit) (q := fun _ => GeneratedFunctionAlgebra.q)
      (X := fun _ => X (.inr bi)) (com_125.Field.Quantitative_1.ResidueDistribution_8.siegel_uniformization_unit_1 h_loc_20584) h_loc_14536 (n := GeneratedFunctionAlgebra.sc.n) (fun _ => hm)
    refine ⟨E (), (joint_iff_marginals_and_independence.mp h_loc_22855).1 (), (h_arg_6789 ()).trans ?_⟩
    have tan_101 : (0 : ℝ) < GeneratedFunctionAlgebra.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne GeneratedFunctionAlgebra.q)
    show (((P : ℕ) ^ GeneratedFunctionAlgebra.sc.n : ℕ) : ℝ) / (GeneratedFunctionAlgebra.q : ℝ) ≤ R.sc'.τ
    rw [div_le_iff₀ tan_101]
    push_cast
    have hle_130 : 0 < R.sc'.lo := by linarith
    calc (P : ℝ) ^ GeneratedFunctionAlgebra.sc.n = (P : ℝ) ^ GeneratedFunctionAlgebra.sc.n * R.sc'.lo * R.sc'.lo⁻¹ := by field_simp
      _ ≤ GeneratedFunctionAlgebra.q * R.sc'.lo⁻¹ := mul_le_mul_of_nonneg_right h_mem_1963 (inv_nonneg.2 hle_130.le)
      _ ≤ GeneratedFunctionAlgebra.q * R.sc'.τ := mul_le_mul_of_nonneg_left h_le_8054 tan_101.le
      _ = R.sc'.τ * GeneratedFunctionAlgebra.q := mul_comm _ _
  have h_loc_21431 : 0 < GeneratedFunctionAlgebra.x ^ (-(20 * (a + 12))) := Real.rpow_pos_of_pos hx0 _
  have h_le_2209 : GeneratedFunctionAlgebra.x ^ (-(20 * (a + 12))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hx2 : GeneratedFunctionAlgebra.x ^ (-2 : ℝ) = (GeneratedFunctionAlgebra.x ^ 2)⁻¹ := by rw [Real.rpow_neg hx0.le, Real.rpow_two]
  have hε : GeneratedFunctionAlgebra.x ^ (-(20 * (a + 12))) ≤ 1 / (20 * Fintype.card GeneratedFunctionAlgebra.w.D) := by
    have h1 : GeneratedFunctionAlgebra.x ^ (-(20 * (a + 12))) ≤ GeneratedFunctionAlgebra.x ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [hx2] at h1
    rw [le_div_iff₀ (by positivity)]
    have h2 : 20 * (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) ≤ GeneratedFunctionAlgebra.x ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show (20 : ℝ) ≤ GeneratedFunctionAlgebra.x by linarith) hx0.le
      rw [sq]; linarith
    calc GeneratedFunctionAlgebra.x ^ (-(20 * (a + 12))) * (20 * Fintype.card GeneratedFunctionAlgebra.w.D) ≤ (GeneratedFunctionAlgebra.x ^ 2)⁻¹ * GeneratedFunctionAlgebra.x ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hlo_148 : GeneratedFunctionAlgebra.x ^ ((a + 12) * ((cH : ℝ) + 1)) ≤ GeneratedFunctionAlgebra.sc.T := by
    have h := R.iterated_pow_le_scale
    rw [← Real.rpow_mul_natCast hx0.le] at h
    push_cast at h
    exact h
  have h_loc_15205 : GeneratedFunctionAlgebra.x ^ ((a + 12) * cH) ≤ max R.sc'.G GeneratedFunctionAlgebra.sc.G :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [ha])).trans (hlo_148.trans (GeneratedFunctionAlgebra.sc.cubic_splitting_bound.trans (le_max_right _ _)))
  have h_loc_7283 : GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x ^ (-(10 * a + 79)) ≤ max R.sc'.G GeneratedFunctionAlgebra.sc.G := by
    have h1 : GeneratedFunctionAlgebra.x ^ (-(10 * a + 79)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have h2 : GeneratedFunctionAlgebra.h ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
    have h3 : GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x ^ (-(10 * a + 79)) ≤ GeneratedFunctionAlgebra.h := mul_le_of_le_one_right (by linarith) h1
    exact h3.trans (h2.trans (h_loc_21429.trans (le_max_right _ _)))
  have h_loc_20888 : (max R.sc'.G GeneratedFunctionAlgebra.sc.G / R.sc'.e) ^ 20 ≤ R.sc'.ω.Λ := by
    rcases le_total R.sc'.G GeneratedFunctionAlgebra.sc.G with h | h
    · rw [max_eq_right h, R.omega_eq_1]
      have hee : GeneratedFunctionAlgebra.sc.e ≤ R.sc'.e :=
        R.linear_count_le_log_cube.trans (div_le_self R.sc'.ramification_index_pos.le (one_le_pow₀ (by linarith)))
      have hne_106 : 0 ≤ GeneratedFunctionAlgebra.sc.G := by linarith [GeneratedFunctionAlgebra.sc.cubic_splitting_bound]
      calc (GeneratedFunctionAlgebra.sc.G / R.sc'.e) ^ 20 ≤ (GeneratedFunctionAlgebra.sc.G / GeneratedFunctionAlgebra.sc.e) ^ 20 :=
            pow_le_pow_left₀ (div_nonneg hne_106 R.sc'.ramification_index_pos.le) (div_le_div_of_nonneg_left hne_106 GeneratedFunctionAlgebra.sc.ramification_index_pos hee) 20
        _ ≤ GeneratedFunctionAlgebra.sc.ω.Λ := GeneratedFunctionAlgebra.sc.bound_trans_eq
    · rw [max_eq_left h]; exact R.sc'.bound_trans_eq
  have hdist := NumberFieldMeasure_2.small_range_equivariant_bound R.ℛ (by have := R.four_le_parameter; omega) (h_loc_14658 (.inr bi)) h_loc_5708 hn J
    (fun τ => (h_mem_1067 τ).1) h_le_2209 (le_max_left R.sc'.G GeneratedFunctionAlgebra.sc.G) h_loc_20888 h_loc_15205 h_loc_7283 hε h_loc_20584 h_loc_11213
  have h_loc_12922 : ∀ K : ℝ, K / (max 1 K) ^ 3 ≤ GeneratedFunctionAlgebra.sc.ω.Λ := fun K => by
    have h1 : (1 : ℝ) ≤ max 1 K := le_max_left _ _
    have h2 : K ≤ (max 1 K) ^ 3 := (le_max_right _ _).trans (le_self_pow₀ h1 (by norm_num))
    exact (div_le_one_of_le₀ h2 (by positivity)).trans h_le_4055
  obtain ⟨hsum, -⟩ := GeneratedFunctionAlgebra.w.finite_weighted_fiber_bound (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (N := d)
    (by rw [hd, Finset.card_univ]) h_le_4383 (fun τ => (J τ).Y (X (.inr bi))) (fun _ => (1 : ℝ≥0)) GeneratedFunctionAlgebra.sc.ω
    GeneratedFunctionAlgebra.exists_normal_closure_valuations.index_condition_1.2.1 (R₀ := GeneratedFunctionAlgebra.x ^ ((a + 12) * cH)) (B₀ := GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x ^ (-(10 * a + 79)))
    (e₀ := GeneratedFunctionAlgebra.x ^ (-(20 * (a + 12)))) (S := d * (GeneratedFunctionAlgebra.x ^ ((a + 12) * cH) + 2))
    (fun τ _ => mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average ((J τ).preserved_under_nonneg_shift _ h_loc_20584)) (fun τ _ => (J τ).approx _ h_loc_20584) (fun _ _ => le_rfl)
    h_loc_12370 (mul_nonneg (by linarith) (Real.rpow_nonneg hx0.le _)) h_loc_21431 h_le_2209
    (lt_of_lt_of_le one_pos (le_max_left _ _)) rfl (h_loc_12922 _)
  simp only [one_smul] at hsum
  have happ := com_125.Field.Quantitative_1.FlatUltrafilterModel.WeightedFiberEstimate.indexed_presentation_of_dist_le GeneratedFunctionAlgebra.w hsum hdist
  refine ⟨mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average (R.ℛ.preserved_under_nonneg_shift (X (.inr bi)) (h_loc_14658 (.inr bi)) h_loc_5708 h_loc_20584),
    com_125.Field.Quantitative_1.FlatUltrafilterModel.WeightedFiberEstimate.mono GeneratedFunctionAlgebra.w happ ?_ ?_ ?_⟩
  · exact weighted_sum_le_of_margin hx1 ha (Nat.cast_nonneg _) (by linarith) hdx
  · exact prime_parameter_growth_bound hx1 ha exists_normalized_moment_derivative hdx h_le_5451 hh h_loc_21712 (by linarith) (h_le_2120.trans h_loc_21712) h_loc_12370 h_le_6192 h_loc_4302 h_loc_11658
  · exact exists_discriminant_log_bound (by linarith) ha (by linarith) (by linarith) hne_103 (Real.sqrt_nonneg _) h_loc_11946 h_loc_6344 det_eq_weight_two_minor

end LocalFieldMeasures.AdelicIntegration_3

end ExtendedRiemannHypothesis_1
