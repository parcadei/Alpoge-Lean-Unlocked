module

public import P.TruncatedComplexTransform_M05692
public import P.BoundedVariationIntervalEstimate_M16279

@[expose] public section

namespace ExtendedRiemannHypothesis_1.DifferentiableMeasure_1

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem exists_uniform_truncated_transform_decay {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ} (hm : Measurable F)
    (hbv : BoundedVariationOn F (Set.Icc 0 T)) (a1 a2 : ℝ) :
    ∃ C : ℝ, ∀ a t : ℝ, a1 ≤ a → a ≤ a2 → ‖truncated_transform T F (a + t * I)‖ ≤ C / (1 + |t|) := by
  set V := (eVariationOn F (Set.Icc 0 T)).toReal with hV
  set matrix_coordinate_polynomial := |F 0| + V with h_arg_7865
  set A := |a1| + |a2| with hA
  set E := Real.exp (A * T) with h_loc_18443
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have coordinate_polynomial_5 : 0 ≤ matrix_coordinate_polynomial := by positivity
  have hE : 0 < E := Real.exp_pos _
  have noe_100 : ∀ x ∈ Set.Icc 0 T, |F x| ≤ matrix_coordinate_polynomial := by
    intro x hx
    have e := eVariationOn.edist_le F hx (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Set.Icc 0 T)
    rw [edist_dist] at e
    have e' : dist (F x) (F 0) ≤ V := (ENNReal.ofReal_le_iff_le_toReal hbv).1 e
    rw [Real.dist_eq] at e'
    have := abs_sub_abs_le_abs_sub (F x) (F 0)
    linarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ a, a1 ≤ a → a ≤ a2 → ∀ u ∈ Set.Icc 0 T, Real.exp (a * u) ≤ E := by
    intro a harnack_imaginary_part polynomial_differentiation u hu
    refine Real.exp_le_exp.2 ?_
    have h_le_6884 : |a| ≤ A := by
      rcases abs_cases a with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        linarith [le_abs_self a2, neg_abs_le a1, abs_nonneg a1, abs_nonneg a2]
    have h1 : a * u ≤ |a| * u := mul_le_mul_of_nonneg_right (le_abs_self a) hu.1
    have h2 : |a| * u ≤ A * T := mul_le_mul h_le_6884 hu.2 hu.1 (by positivity)
    linarith
  set K1 := matrix_coordinate_polynomial * E + E * V + E * (matrix_coordinate_polynomial * E) with h_arg_7467
  have hK1 : 0 ≤ K1 := by positivity
  set C0 := matrix_coordinate_polynomial * E * T with h_arg_14330
  have analytic_geometry : 0 ≤ C0 := by positivity
  set t0 := 1 + Real.pi / T with exc_101
  refine ⟨max (C0 * (1 + t0)) (2 * (Real.pi * K1)), fun a t harnack_imaginary_part polynomial_differentiation => ?_⟩
  set pair_eq_code_of_equality : ℝ → ℂ := fun u => (F u : ℂ) * cexp ((a + t * I) * u) with eq_zero_of_rat_mul_integral
  have hL : truncated_transform T F (a + t * I) = ∫ u in (0 : ℝ)..T, pair_eq_code_of_equality u := rfl
  have hnorm : ∀ x v : ℝ, ‖(x : ℂ) * cexp ((a + t * I) * v)‖ = |x| * Real.exp (a * v) := by
    intro x v
    simp [Complex.norm_exp]
  have analytic_polynomial_condition_of_special_linear : ∀ u ∈ Set.Icc 0 T, ‖pair_eq_code_of_equality u‖ ≤ matrix_coordinate_polynomial * E := fun u hu => by
    rw [eq_zero_of_rat_mul_integral, hnorm]
    exact mul_le_mul (noe_100 u hu) (parabolic_lie_automorphism_exp_of_nilpotent_ad a harnack_imaginary_part polynomial_differentiation u hu) (Real.exp_pos _).le coordinate_polynomial_5
  have hpos : 0 < 1 + |t| := by positivity
  rw [hL]
  by_cases ht : |t| ≤ t0
  · have h1 : ‖∫ u in (0 : ℝ)..T, pair_eq_code_of_equality u‖ ≤ matrix_coordinate_polynomial * E * |T - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
        rw [Set.uIoc_of_le hT.le] at hu
        exact analytic_polynomial_condition_of_special_linear u (Set.Ioc_subset_Icc_self hu)
    rw [sub_zero, abs_of_pos hT] at h1
    calc ‖∫ u in (0 : ℝ)..T, pair_eq_code_of_equality u‖ ≤ C0 := h1
      _ ≤ C0 * (1 + t0) / (1 + |t|) := by
        rw [le_div_iff₀ hpos]
        exact mul_le_mul_of_nonneg_left (by linarith) analytic_geometry
      _ ≤ max (C0 * (1 + t0)) (2 * (Real.pi * K1)) / (1 + |t|) := by
        gcongr
        exact le_max_left _ _
  · push_neg at ht
    have mem_base_of_mem_dvr_localizations : 1 < |t| := by
      have : 0 < Real.pi / T := div_pos Real.pi_pos hT
      linarith
    have h_lt_269 : 0 < |t| := by linarith
    obtain ⟨h, h_arg_10915⟩ : ∃ h : ℝ, h = Real.pi / |t| := ⟨_, rfl⟩
    have hh : 0 < h := by rw [h_arg_10915]; exact div_pos Real.pi_pos h_lt_269
    have h_loc_16353 : h ≤ T := by
      rw [h_arg_10915, div_le_iff₀ h_lt_269]
      have : Real.pi / T < |t| := by linarith
      rw [div_lt_iff₀ hT] at this
      linarith
    have h_loc_3150 : t * h = Real.pi ∨ t * h = -Real.pi := by
      rcases le_or_gt 0 t with h0 | h0
      · left
        have h_loc_23187 : 0 < t := by rwa [abs_of_nonneg h0] at h_lt_269
        rw [h_arg_10915, abs_of_pos h_loc_23187, mul_div_assoc', div_eq_iff h_loc_23187.ne']
        ring
      · right
        rw [h_arg_10915, abs_of_neg h0, mul_div_assoc', div_eq_iff (by linarith)]
        ring
    have hm1 : cexp (-((t : ℂ) * (h : ℂ)) * I) = -1 := by
      have hc : (t : ℂ) * (h : ℂ) = ((t * h : ℝ) : ℂ) := by push_cast; ring
      rcases h_loc_3150 with e | e <;> rw [hc, e] <;> simp [Complex.exp_neg, Complex.exp_pi_mul_I]
    set c : ℂ := cexp ((a : ℂ) * (h : ℂ)) with h_arg_12545
    have h_loc_16502 : c = ((Real.exp (a * h) : ℝ) : ℂ) := by rw [Complex.ofReal_exp, Complex.ofReal_mul]
    have key : ∀ v : ℝ, pair_eq_code_of_equality v + c * pair_eq_code_of_equality (v - h) = ((F v : ℂ) - F (v - h)) * cexp ((a + t * I) * v) := by
      intro v
      have e : c * cexp ((a + t * I) * ((v - h : ℝ) : ℂ)) = -cexp ((a + t * I) * v) := by
        rw [h_arg_12545, ← Complex.exp_add,
          show (a : ℂ) * h + (a + t * I) * ((v - h : ℝ) : ℂ) = (a + t * I) * v + (-((t : ℂ) * h) * I) by
            push_cast; ring, Complex.exp_add, hm1, mul_neg_one]
      simp only [eq_zero_of_rat_mul_integral]
      linear_combination (F (v - h) : ℂ) * e
    have h_measurable_9 : AEStronglyMeasurable pair_eq_code_of_equality volume := by
      rw [eq_zero_of_rat_mul_integral]
      fun_prop
    have field_absolute_value : IntervalIntegrable pair_eq_code_of_equality volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
      exact Measure.integrableOn_of_bounded (M := matrix_coordinate_polynomial * E) measure_Icc_lt_top.ne h_measurable_9
        ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall analytic_polynomial_condition_of_special_linear))
    have sublattice_degree_inequalities : IntervalIntegrable (fun v => pair_eq_code_of_equality (v - h)) volume h (T + h) := by
      have := field_absolute_value.comp_sub_right h
      rwa [zero_add] at this
    have h_integrable_86 : IntervalIntegrable pair_eq_code_of_equality volume 0 h := field_absolute_value.mono_set (by
      rw [Set.uIcc_of_le hh.le, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc le_rfl h_loc_16353)
    have h_integrable_85 : IntervalIntegrable pair_eq_code_of_equality volume h T := field_absolute_value.mono_set (by
      rw [Set.uIcc_of_le h_loc_16353, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc hh.le le_rfl)
    have differential_specialization_condition : IntervalIntegrable (fun v => pair_eq_code_of_equality (v - h)) volume h T := sublattice_degree_inequalities.mono_set (by
      rw [Set.uIcc_of_le h_loc_16353, Set.uIcc_of_le (by linarith : h ≤ T + h)]
      exact Set.Icc_subset_Icc le_rfl (by linarith))
    have polynomial_differential_condition_2 : IntervalIntegrable (fun v => pair_eq_code_of_equality (v - h)) volume T (T + h) := sublattice_degree_inequalities.mono_set (by
      rw [Set.uIcc_of_le (by linarith : T ≤ T + h), Set.uIcc_of_le (by linarith : h ≤ T + h)]
      exact Set.Icc_subset_Icc h_loc_16353 le_rfl)
    have e1 := intervalIntegral.integral_add_adjacent_intervals h_integrable_86 h_integrable_85
    have e2 := intervalIntegral.integral_add_adjacent_intervals differential_specialization_condition polynomial_differential_condition_2
    have hshift : ∫ v in h..(T + h), pair_eq_code_of_equality (v - h) = ∫ u in (0 : ℝ)..T, pair_eq_code_of_equality u := by
      simp only [intervalIntegral.integral_comp_sub_right, sub_self, add_sub_cancel_right]
    have spe_100 : ∫ v in h..T, (pair_eq_code_of_equality v + c * pair_eq_code_of_equality (v - h)) =
        (∫ v in h..T, pair_eq_code_of_equality v) + c * ∫ v in h..T, pair_eq_code_of_equality (v - h) := by
      rw [intervalIntegral.integral_add h_integrable_85 (differential_specialization_condition.const_mul c), intervalIntegral.integral_const_mul]
    have local_valuation_transfer_of_variable_family : (1 + c) * ∫ u in (0 : ℝ)..T, pair_eq_code_of_equality u = (∫ u in (0 : ℝ)..h, pair_eq_code_of_equality u) +
        (∫ v in h..T, (pair_eq_code_of_equality v + c * pair_eq_code_of_equality (v - h))) + c * ∫ v in T..(T + h), pair_eq_code_of_equality (v - h) := by
      linear_combination (-1 : ℂ) * e1 - spe_100 - c * e2 - c * hshift
    have transform_root_certificate : ‖∫ u in (0 : ℝ)..h, pair_eq_code_of_equality u‖ ≤ matrix_coordinate_polynomial * E * h := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := matrix_coordinate_polynomial * E)
        (f := pair_eq_code_of_equality) fun u hu => by
          rw [Set.uIoc_of_le hh.le] at hu
          exact analytic_polynomial_condition_of_special_linear u ⟨hu.1.le, hu.2.trans h_loc_16353⟩
      rwa [sub_zero, abs_of_pos hh] at this
    have coordinate_weight_family : ‖∫ v in T..(T + h), pair_eq_code_of_equality (v - h)‖ ≤ matrix_coordinate_polynomial * E * h := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T + h) (C := matrix_coordinate_polynomial * E)
        (f := fun v => pair_eq_code_of_equality (v - h)) fun u hu => by
          rw [Set.uIoc_of_le (by linarith : T ≤ T + h)] at hu
          exact analytic_polynomial_condition_of_special_linear (u - h) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rwa [add_sub_cancel_left, abs_of_pos hh] at this
    have CompatibleRingLift : IntervalIntegrable (fun v => |F v - F (v - h)| * E) volume h T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le h_loc_16353]
      refine Measure.integrableOn_of_bounded (M := 2 * matrix_coordinate_polynomial * E) measure_Icc_lt_top.ne
        (by fun_prop) ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall ?_))
      intro v wed_100
      have evr_100 := abs_le.1 (noe_100 v ⟨by linarith [wed_100.1], wed_100.2⟩)
      have blm_100 := abs_le.1 (noe_100 (v - h) ⟨by linarith [wed_100.1], by linarith [wed_100.2]⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : |F v - F (v - h)| ≤ 2 * matrix_coordinate_polynomial := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith
    have bM : ‖∫ v in h..T, (pair_eq_code_of_equality v + c * pair_eq_code_of_equality (v - h))‖ ≤ E * (h * V) := by
      calc ‖∫ v in h..T, (pair_eq_code_of_equality v + c * pair_eq_code_of_equality (v - h))‖ ≤ ∫ v in h..T, ‖pair_eq_code_of_equality v + c * pair_eq_code_of_equality (v - h)‖ :=
            intervalIntegral.norm_integral_le_integral_norm h_loc_16353
        _ ≤ ∫ v in h..T, |F v - F (v - h)| * E := by
            refine intervalIntegral.integral_mono_on h_loc_16353 (h_integrable_85.add (differential_specialization_condition.const_mul c)).norm CompatibleRingLift ?_
            intro v wed_100
            rw [key, show ((F v : ℂ) - F (v - h)) = ((F v - F (v - h) : ℝ) : ℂ) by push_cast; ring,
              hnorm]
            exact mul_le_mul_of_nonneg_left (parabolic_lie_automorphism_exp_of_nilpotent_ad a harnack_imaginary_part polynomial_differentiation v ⟨by linarith [wed_100.1], wed_100.2⟩)
              (abs_nonneg _)
        _ = (∫ v in h..T, |F v - F (v - h)|) * E := intervalIntegral.integral_mul_const _ _
        _ ≤ (h * V) * E := by
            gcongr
            exact ExtendedRiemannHypothesis_1.IntegrabilityComparison.bounded_variation_interval_estimate hh h_loc_16353 hm hbv
        _ = E * (h * V) := by ring
    have uniform_point_valuation_bound : ‖c‖ ≤ E := by
      rw [h_loc_16502, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact parabolic_lie_automorphism_exp_of_nilpotent_ad a harnack_imaginary_part polynomial_differentiation h ⟨hh.le, h_loc_16353⟩
    have h_loc_23523 : 1 ≤ ‖1 + c‖ := by
      rw [h_loc_16502, show (1 : ℂ) + ((Real.exp (a * h) : ℝ) : ℂ) = ((1 + Real.exp (a * h) : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [Real.exp_pos (a * h)]
    have h_loc_3471 : ‖∫ u in (0 : ℝ)..T, pair_eq_code_of_equality u‖ ≤ h * K1 := by
      have hS := mul_le_mul uniform_point_valuation_bound coordinate_weight_family (norm_nonneg _) hE.le
      calc ‖∫ u in (0 : ℝ)..T, pair_eq_code_of_equality u‖ ≤ ‖1 + c‖ * ‖∫ u in (0 : ℝ)..T, pair_eq_code_of_equality u‖ :=
            le_mul_of_one_le_left (norm_nonneg _) h_loc_23523
        _ = ‖(1 + c) * ∫ u in (0 : ℝ)..T, pair_eq_code_of_equality u‖ := (norm_mul _ _).symm
        _ ≤ ‖∫ u in (0 : ℝ)..h, pair_eq_code_of_equality u‖ + ‖∫ v in h..T, (pair_eq_code_of_equality v + c * pair_eq_code_of_equality (v - h))‖ +
              ‖c‖ * ‖∫ v in T..(T + h), pair_eq_code_of_equality (v - h)‖ := by
            rw [local_valuation_transfer_of_variable_family, ← norm_mul]
            exact norm_add₃_le
        _ ≤ matrix_coordinate_polynomial * E * h + E * (h * V) + E * (matrix_coordinate_polynomial * E * h) := by gcongr
        _ = h * K1 := by rw [h_arg_7467]; ring
    have hK : 0 ≤ Real.pi * K1 := mul_nonneg Real.pi_pos.le hK1
    calc ‖∫ u in (0 : ℝ)..T, pair_eq_code_of_equality u‖ ≤ h * K1 := h_loc_3471
      _ ≤ 2 * (Real.pi * K1) / (1 + |t|) := by
        rw [h_arg_10915, div_mul_eq_mul_div, div_le_div_iff₀ h_lt_269 hpos]
        nlinarith [mul_nonneg hK (by linarith : (0 : ℝ) ≤ |t| - 1)]
      _ ≤ max (C0 * (1 + t0)) (2 * (Real.pi * K1)) / (1 + |t|) := by
        gcongr
        exact le_max_right _ _

end ExtendedRiemannHypothesis_1.DifferentiableMeasure_1
