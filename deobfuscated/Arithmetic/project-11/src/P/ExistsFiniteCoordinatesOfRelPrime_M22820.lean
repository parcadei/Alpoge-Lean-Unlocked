import P.AdmissibleScale_M54950
import P.LargeParameterBoundAdd_M25209

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

private theorem fin_cast_injective_of_le_char {p : ℕ} (K : Type*) [Ring K] [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ) + 1 : ℤ) : K) := fun v w h => by
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, add_left_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

private theorem dist_cone_interpolate_le {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x y : X) : dist (cone_interpolate α x y) x ≤ α * dist y x := by
  have one : (1 - α).toNNReal + α.toNNReal = 1 := by
    rw [← Real.toNNReal_add (by linarith [hα.2]) hα.1, sub_add_cancel, Real.toNNReal_one]
  calc dist (cone_interpolate α x y) x
        = dist ((1 - α).toNNReal • x ⊞₂ α.toNNReal • y) ((1 - α).toNNReal • x ⊞₂ α.toNNReal • x) := by
        rw [smul_add_smul_same, one, one_smul, cone_interpolate]
    _ ≤ dist ((1 - α).toNNReal • x) ((1 - α).toNNReal • x) + dist (α.toNNReal • y) (α.toNNReal • x) :=
        dist_translate_scaled_sum _ _ _ _
    _ = α * dist y x := by rw [dist_self, zero_add, MetricCone.dist_smul_smul, Real.coe_toNNReal _ hα.1]

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n j : ℕ} {t l η : ℝ} (T : Tow_100 W n l η) (hj : j < n)
  {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
include hj hE

private theorem branched_fiber_bound_and_projection (hl : 0 ≤ lo η l) (σ : ℤ) :
    isi_100 (exists_branched_fibers_and_pullback T j E₁ E₂ σ) = scale_weight_2 η l j ∧ (exists_branched_fibers_and_pullback T j E₁ E₂ σ).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have hL := polynomial_point_condition.uniformization_shear_3 hE σ
  have h₂ := (uniform_pair_iff.1 hE).2.1
  have sq := ScaledFiltrationCompatibility.squared_norm_gluing_identity (T.equivariant_filtration_of_le (j + 1) hj) (T.equivariant_filtration_of_le j hj.le).eqv hE σ
  rw [(T.norm_sq_and_integrability (j + 1) hj E₁ (uniform_pair_iff.1 hE).1).1, (T.norm_sq_and_integrability j hj.le E₂ h₂).1] at sq
  have hsq : isi_100 (T.G (j + 1) (homogeneous_gluing_base_change E₁ E₂ σ) ⊞₂ T.G j E₂) = √((2 * j + 1) * det_scaled_evaluations_eq_smul η) := by
    rw [show (2 * j + 1) * det_scaled_evaluations_eq_smul η = ((j + 1 : ℕ) : ℝ) * det_scaled_evaluations_eq_smul η + j * det_scaled_evaluations_eq_smul η by push_cast; ring, ← sq,
      Real.sqrt_sq (matrix_norm_nonneg _)]
  have outside_exceptional_primes : exists_branched_fibers_and_pullback T j E₁ E₂ σ = scale_tolerance η l • (T.G (j + 1) (homogeneous_gluing_base_change E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [exists_branched_fibers_and_pullback, polynomial_point_condition.scaled_pair_sum, polynomial_point_condition.period_map_at_one]
  refine ⟨by rw [outside_exceptional_primes, gauss_valuation_smul, scale_tolerance, Real.coe_toNNReal _ hl, hsq, scale_weight_2], ?_⟩
  rw [outside_exceptional_primes, Mri_100.residue_weight_eq_succ, Mri_100.filtration_sum_projection, polar_projection_eq_zero ((T.equivariant_filtration_of_le (j + 1) hj).preserved_under_nonneg_shift _ hL),
    polar_projection_eq_zero ((T.equivariant_filtration_of_le j hj.le).preserved_under_nonneg_shift _ h₂), add_zero, mul_zero]

private theorem theta_coordinate_products (log_terms_le_fractional_powers : FiniteMeasureScaleBounds p n t η l) : prime_sequence_bound W t η l (scale_weight_2 η l j) (exists_branched_fibers_and_pullback T j E₁ E₂) := by
  have hw := polynomial_point_condition.exists_group_factorization log_terms_le_fractional_powers.par.eta_pos log_terms_le_fractional_powers.par.eta_lt_quarter (by linarith [log_terms_le_fractional_powers.par.exists_square_decomposition_of_quartic])
  have exists_complex_extension_of_integral : 0 < lo η l := by linarith [hw.lower_scale_ge, log_terms_le_fractional_powers.par.exists_square_decomposition_of_quartic]
  have t1 : 1 ≤ t := by linarith [log_terms_le_fractional_powers.exi_138]
  have exi_119 : (3 : ℝ) ≤ l := by
    have : t ≤ t ^ 20 := le_self_pow₀ t1 (by norm_num)
    linarith [log_terms_le_fractional_powers.pow, log_terms_le_fractional_powers.exi_138]
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 3 ≤ ⌈l⌉₊ := by
    have : (3 : ℝ) ≤ ⌈l⌉₊ := exi_119.trans (Nat.le_ceil l)
    exact_mod_cast this
  have valuation_specialization_of_integral_generator : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [log_terms_le_fractional_powers.par.lp, log_terms_le_fractional_powers.par.exists_square_decomposition_of_quartic])
  have com_109 : (0 : ℝ) < ⌈l⌉₊ := by positivity
  intro σ
  obtain ⟨h_arg_10173, h_arg_6504⟩ := branched_fiber_bound_and_projection T hj hE exists_complex_extension_of_integral.le σ
  refine ⟨h_arg_10173, h_arg_6504, fun g hg => ?_⟩
  have hα : 2 * Real.exp (det_scaled_evaluations_eq_smul η) / ⌈l⌉₊ ≤ 1 := by
    rw [div_le_one com_109]
    have : (3 : ℝ) ≤ ⌈l⌉₊ := by exact_mod_cast ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    linarith [hw.exp_le_pow_mul_exp, hw.small]
  obtain ⟨norm, mab_100⟩ := T.homogeneous_elimination_estimate_2 j hj ⌈l⌉₊ (fun v => ((v : ℕ) : ℤ) + 1) σ 1 E₁ E₂ ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    (fin_cast_injective_of_le_char (ZMod p) valuation_specialization_of_integral_generator) hα le_rfl hE
  have h₁ : ∀ v : Fin ⌈l⌉₊, (⌈l⌉₊ * isi_100 (exists_branched_fibers_and_pullback T j E₁ E₂ (((v : ℕ) : ℤ) + 1))) ^ 2 - isi_100 g ^ 2 ≤
      2 * ⌈l⌉₊ * lo η l * (specialize_at_vanishing_parameter η l - lo η l) := by
    subst hg
    exact norm
  have h₂ : dist (((⌈l⌉₊ : ℝ≥0) * scale_tolerance η l)⁻¹ • g)
      (T.EquivariantPeriodMap j (1 - 1 / ⌈l⌉₊) (homogeneous_gluing_base_change E₁ E₂ σ) ⊞₂ T.EquivariantPeriodMap j (1 / ⌈l⌉₊) E₂) ≤ η * √(2 * det_scaled_evaluations_eq_smul η) / ⌈l⌉₊ := by
    subst hg
    exact mab_100
  refine ⟨?_, ?_⟩
  · have := h₁ ⟨0, by omega⟩
    rw [(branched_fiber_bound_and_projection T hj hE exists_complex_extension_of_integral.le _).1] at this
    rw [residue_scale_1]
    linarith
  have hL := polynomial_point_condition.uniformization_shear_3 hE σ
  have h_loc_11752 := (uniform_pair_iff.1 hE).2.1
  have det_pairing_change_frame : (1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one com_109).2 (by exact_mod_cast (show 1 ≤ ⌈l⌉₊ by omega))⟩
  have h_loc_16266 : (1 - 1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [det_pairing_change_frame.2], by linarith [det_pairing_change_frame.1]⟩
  have d₁ : dist (T.EquivariantPeriodMap j (1 - 1 / ⌈l⌉₊) (homogeneous_gluing_base_change E₁ E₂ σ)) (T.EquivariantPeriodMap j 1 (homogeneous_gluing_base_change E₁ E₂ σ)) = 1 / ⌈l⌉₊ * √(det_scaled_evaluations_eq_smul η) := by
    rw [polynomial_point_condition.period_map_at_one, polynomial_point_condition.distance_to_next_period T hj h_loc_16266 hL, sub_sub_cancel]
  have step : dist (T.G (j + 1) E₂) (T.G j E₂) = √(det_scaled_evaluations_eq_smul η) := by
    have := polynomial_point_condition.distance_to_next_period T hj (α := 0) ⟨le_rfl, zero_le_one⟩ h_loc_11752
    rwa [show T.EquivariantPeriodMap j 0 E₂ = T.G j E₂ by simp [Tow_100.EquivariantPeriodMap, cone_interpolate], sub_zero, one_mul, dist_comm] at this
  have d₂ : dist (T.EquivariantPeriodMap j (1 / ⌈l⌉₊) E₂) (T.G j E₂) ≤ 1 / ⌈l⌉₊ * √(det_scaled_evaluations_eq_smul η) :=
    (dist_cone_interpolate_le det_pairing_change_frame _ _).trans_eq (by rw [step])
  set c : ℝ≥0 := (⌈l⌉₊ : ℝ≥0) * scale_tolerance η l with hc
  have deriv_variable_eq_neg_sum : (c : ℝ) = ⌈l⌉₊ * lo η l := by rw [hc, NNReal.coe_mul, scale_tolerance, Real.coe_toNNReal _ exists_complex_extension_of_integral.le]; rfl
  have c0 : c ≠ 0 := by
    intro h
    have := congrArg NNReal.toReal h
    rw [deriv_variable_eq_neg_sum, NNReal.coe_zero] at this
    exact (mul_pos com_109 exists_complex_extension_of_integral).ne' this
  have hq : (⌈l⌉₊ : ℝ≥0) • exists_branched_fibers_and_pullback T j E₁ E₂ σ = c • (T.EquivariantPeriodMap j 1 (homogeneous_gluing_base_change E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [exists_branched_fibers_and_pullback, polynomial_point_condition.scaled_pair_sum, smul_smul]
  have nonproportional_of_distinct_unit_residues : dist (c⁻¹ • g) (T.EquivariantPeriodMap j 1 (homogeneous_gluing_base_change E₁ E₂ σ) ⊞₂ T.G j E₂) ≤
      η * √(2 * det_scaled_evaluations_eq_smul η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(det_scaled_evaluations_eq_smul η) + 1 / ⌈l⌉₊ * √(det_scaled_evaluations_eq_smul η)) :=
    (dist_triangle _ _ _).trans (add_le_add h₂ ((dist_translate_scaled_sum _ _ _ _).trans (add_le_add d₁.le d₂)))
  have ope_100 : √(det_scaled_evaluations_eq_smul η) ≤ t⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ t)), ← log_terms_le_fractional_powers.width]
    exact Real.sqrt_le_sqrt hw.abs_entry_list_prod_le
  have h_le_1042 : 0 ≤ √(det_scaled_evaluations_eq_smul η) := Real.sqrt_nonneg _
  have r2 : √(2 * det_scaled_evaluations_eq_smul η) = √2 * √(det_scaled_evaluations_eq_smul η) := Real.sqrt_mul (by norm_num) _
  have s2 : √2 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ηs : η * √2 ≤ 1 := by nlinarith [hw.small, hw.pos, Real.sqrt_nonneg 2]
  calc dist g ((⌈l⌉₊ : ℝ≥0) • exists_branched_fibers_and_pullback T j E₁ E₂ σ)
        = dist (c • (c⁻¹ • g)) (c • (T.EquivariantPeriodMap j 1 (homogeneous_gluing_base_change E₁ E₂ σ) ⊞₂ T.G j E₂)) := by
        rw [hq, smul_smul, mul_inv_cancel₀ c0, one_smul]
    _ = c * dist (c⁻¹ • g) (T.EquivariantPeriodMap j 1 (homogeneous_gluing_base_change E₁ E₂ σ) ⊞₂ T.G j E₂) := MetricCone.dist_smul_smul _ _ _
    _ ≤ ⌈l⌉₊ * lo η l * (η * √(2 * det_scaled_evaluations_eq_smul η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(det_scaled_evaluations_eq_smul η) + 1 / ⌈l⌉₊ * √(det_scaled_evaluations_eq_smul η))) := by
        rw [← deriv_variable_eq_neg_sum]
        exact mul_le_mul_of_nonneg_left nonproportional_of_distinct_unit_residues c.coe_nonneg
    _ = lo η l * ((η * √2 + 2) * √(det_scaled_evaluations_eq_smul η)) := by
        rw [r2]
        field_simp
        ring
    _ ≤ l * (3 * t⁻¹) := by
        refine mul_le_mul hw.lo_le ?_ (mul_nonneg (by nlinarith [Real.sqrt_nonneg 2, hw.pos]) h_le_1042)
          (by linarith [log_terms_le_fractional_powers.par.exists_square_decomposition_of_quartic])
        nlinarith
    _ = 3 * l / t := by ring
end Tower

theorem exists_finite_coordinates_of_rel_prime : binary_value_condition_2 := by
  intro p _ _ OrbitChartFamily n j t η l S E₁ E₂ log_terms_le_fractional_powers hj hE
  have pro_100 := theta_coordinate_products S.T hj hE log_terms_le_fractional_powers
  refine ⟨pro_100, fun σ => ?_⟩
  obtain ⟨h_arg_10173, h_arg_6504, has_100⟩ := pro_100 σ
  refine ⟨by rw [(S.projection_preserves_invariants _).2, h_arg_10173], by rw [(S.projection_preserves_invariants _).1, h_arg_6504], fun g hg => ?_⟩
  have valuation_specialization_of_integral_generator : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [log_terms_le_fractional_powers.par.lp, log_terms_le_fractional_powers.par.exists_square_decomposition_of_quartic])
  obtain ⟨exi_138, mab_100⟩ := has_100 _ rfl
  rw [hg, ← S.map_interpolate_filtration_at_int (fin_cast_injective_of_le_char _ valuation_specialization_of_integral_generator), (S.projection_preserves_invariants _).2, ← S.map_nnreal_smul, S.dist_embedding_eq]
  exact ⟨exi_138, mab_100⟩

end w_arith.E.PrimeResidueEstimates
