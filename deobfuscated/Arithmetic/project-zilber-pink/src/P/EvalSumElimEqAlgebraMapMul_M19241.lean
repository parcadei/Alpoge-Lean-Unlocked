module
public import P.AuxiliaryParameterLeQuarter_M40322
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import P.ExistsSimultaneousValuationWitness_M65306

@[expose] public section

open MeasureTheory
noncomputable section
namespace com_125.prime_power_residue_family_condition

def local_exponent_sum_sub_correction (t lam μ : ℝ) : ℝ := 2 * min 1 (μ / t) - 2 * μ / lam - 1

def eval_sum_elim_eq_algebra_map_mul (j : ℕ) (lo hi : ℝ) (i : ℕ) (μ : ℝ) : ℝ := if i < j ∧ μ ∈ Set.Ioo lo hi then 1 else 0

def integral_scale_term (j : ℕ) (de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL : ℝ) (i : ℕ) (μ : ℝ) : ℝ :=
  max (min (4 * (RealMeasure_1.exists_uniform_auxiliary_parameters (local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1 μ) e ((4 * j + 2) ^ 3) i - RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j)) 1 +
      min (20 / de * RealMeasure_1.exists_uniform_auxiliary_parameters (local_exponent_sum_sub_correction h_mem_1071 h_loc_318 μ) e ((4 * j + 2) ^ 3) i) 1 +
      min (20 / de * RealMeasure_1.exists_uniform_auxiliary_parameters (local_exponent_sum_sub_correction h_loc_24011 lL μ) e ((4 * j + 2) ^ 3) i) 1 - 2) 0

theorem weight_le_one_of_nonneg {t lam μ : ℝ} (homogeneous_pred : 0 < lam) (hμ : 0 ≤ μ) : local_exponent_sum_sub_correction t lam μ ≤ 1 := by
  unfold local_exponent_sum_sub_correction
  have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
  have h2 : 0 ≤ 2 * μ / lam := div_nonneg (by linarith) homogeneous_pred.le
  linarith

theorem measurable_weighted_lower_bound (t lam : ℝ) : Measurable (local_exponent_sum_sub_correction t lam) := by
  unfold local_exponent_sum_sub_correction
  exact (((measurable_const.min (measurable_id.div_const t)).const_mul 2).sub
    ((measurable_id.const_mul 2).div_const lam)).sub measurable_const

theorem weighted_log_le_neg_one {t lam μ : ℝ} (ht : 0 < t) (core_of_structural_hypotheses : t ≤ lam) (hμ : μ ≤ 0) : local_exponent_sum_sub_correction t lam μ ≤ -1 := by
  unfold local_exponent_sum_sub_correction
  have homogeneous_pred : 0 < lam := ht.trans_le core_of_structural_hypotheses
  have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
  have h2 : μ / t ≤ μ / lam := by
    rw [div_le_div_iff₀ ht homogeneous_pred]
    nlinarith
  have h3 : 2 * μ / lam = 2 * (μ / lam) := by ring
  linarith

theorem weight_le_one_of_le {t lam : ℝ} (ht : 0 < t) (core_of_structural_hypotheses : t ≤ lam) (μ : ℝ) : local_exponent_sum_sub_correction t lam μ ≤ 1 := by
  rcases le_total 0 μ with hμ | hμ
  · exact weight_le_one_of_nonneg (ht.trans_le core_of_structural_hypotheses) hμ
  · linarith [weighted_log_le_neg_one ht core_of_structural_hypotheses hμ]

theorem weight_lower_bound_on_interval {lo hi t lam : ℝ} {N : ℕ} (hN : 0 < N) (hlo : 0 < lo) (ht : 0 < t) (h_loc_13867 : t ≤ lo)
    (homogeneous_pred : 8 * N * hi ≤ lam) {μ : ℝ} (hμ : μ ∈ Set.Icc lo hi) : 1 - 1 / (4 * N) ≤ local_exponent_sum_sub_correction t lam μ := by
  obtain ⟨hμ1, h_le_8774⟩ := hμ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hhi : 0 < hi := by linarith
  have h_le_6593 : 0 < lam := by nlinarith
  have stable_subspace_of_commuting_span : min 1 (μ / t) = 1 := by
    apply min_eq_left
    rw [le_div_iff₀ ht]
    linarith
  unfold local_exponent_sum_sub_correction
  rw [stable_subspace_of_commuting_span]
  have key : 2 * μ / lam ≤ 1 / (4 * N) := by
    rw [div_le_div_iff₀ h_le_6593 (by positivity)]
    nlinarith
  linarith

theorem weighted_log_interval_bounds {lo hi de t lam : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (ht : 0 < t) (h_loc_13867 : t ≤ lo)
    (homogeneous_pred : lam = 2 * hi) :
    (∀ μ, hi ≤ μ → local_exponent_sum_sub_correction t lam μ ≤ 0) ∧ ∀ μ ∈ Set.Icc lo (hi * (1 - de)), de ≤ local_exponent_sum_sub_correction t lam μ := by
  have hhi : 0 < hi := hlo.trans hlh
  have hq : ∀ μ, 2 * μ / lam = μ / hi := by
    intro μ
    rw [homogeneous_pred]
    field_simp
  refine ⟨fun μ hμ => ?_, fun μ hμ => ?_⟩
  · unfold local_exponent_sum_sub_correction
    have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
    have h2 : 1 ≤ μ / hi := by rw [le_div_iff₀ hhi]; linarith
    rw [hq]
    linarith
  · obtain ⟨hμ1, h_le_8774⟩ := hμ
    have stable_subspace_of_commuting_span : min 1 (μ / t) = 1 := by
      apply min_eq_left
      rw [le_div_iff₀ ht]
      linarith
    unfold local_exponent_sum_sub_correction
    rw [stable_subspace_of_commuting_span, hq]
    have h2 : μ / hi ≤ 1 - de := by rw [div_le_iff₀ hhi]; linarith
    linarith

theorem weighted_log_cutoff_bounds {lo hi de t lam : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (h_loc_15823 : de ≤ 1 / 10)
    (ht : 0 < t) (core_of_structural_hypotheses : t < lam) (heq : 2 * lo * (1 / t - 1 / lam) = 1) (homogeneous_pred : 8 * hi ≤ lam) :
    (∀ μ, 0 ≤ μ → μ ≤ lo → local_exponent_sum_sub_correction t lam μ ≤ 0) ∧ ∀ μ ∈ Set.Icc (lo * (1 + de)) hi, de / 6 ≤ local_exponent_sum_sub_correction t lam μ := by
  have h_le_6593 : 0 < lam := ht.trans core_of_structural_hypotheses
  have hhi : 0 < hi := hlo.trans hlh
  have key : ∀ μ, 2 * (μ / t) - 2 * μ / lam = μ / lo := by
    intro μ
    have e1 : 2 * (μ / t) - 2 * μ / lam = μ / lo * (2 * lo * (1 / t - 1 / lam)) := by
      field_simp
    rw [e1, heq, mul_one]
  refine ⟨fun μ hμ0 hμ => ?_, fun μ hμ => ?_⟩
  · unfold local_exponent_sum_sub_correction
    have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
    have h2 := key μ
    have h3 : μ / lo ≤ 1 := by rw [div_le_iff₀ hlo]; linarith
    linarith
  · obtain ⟨hμ1, h_le_8774⟩ := hμ
    unfold local_exponent_sum_sub_correction
    rcases le_total 1 (μ / t) with h | h
    · rw [min_eq_left h]
      have h2 : 2 * μ / lam ≤ 1 / 4 := by
        rw [div_le_iff₀ h_le_6593]
        linarith
      linarith
    · rw [min_eq_right h]
      have h2 := key μ
      have h3 : 1 + de ≤ μ / lo := by rw [le_div_iff₀ hlo]; linarith
      linarith

theorem weighted_auxiliary_bound {t lam e : ℝ} (ht : 0 < t) (core_of_structural_hypotheses : t ≤ lam) (he : 0 ≤ e) (N i : ℕ) (μ : ℝ) :
    RealMeasure_1.exists_uniform_auxiliary_parameters (local_exponent_sum_sub_correction t lam μ) e N i ≤ RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 N i := by
  rcases le_total 0 (local_exponent_sum_sub_correction t lam μ) with hγ | hγ
  · have h1 := (RealMeasure_1.auxiliary_parameter_bounds_1 hγ he N i).2
    have h2 := weight_le_one_of_le ht core_of_structural_hypotheses μ
    have h3 := RealMeasure_1.auxiliary_parameter_nonneg 1 0 N i
    nlinarith
  · rw [RealMeasure_1.auxiliary_parameters_eq_zero_1 hγ he N]
    exact RealMeasure_1.auxiliary_parameter_nonneg 1 0 N i

theorem auxiliary_parameter_eq_zero_1 {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N i : ℕ) : RealMeasure_1.exists_uniform_auxiliary_parameters γ e N i = 0 := by
  rw [RealMeasure_1.auxiliary_parameters_eq_zero_1 hγ he N]
  rfl

theorem interval_approximation_estimate (j : ℕ) (de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL : ℝ) (i : ℕ) :
    Measurable fun μ => integral_scale_term j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i μ := by
  have hH := RealMeasure_1.measurable_auxiliary_parameter (measurable_weighted_lower_bound packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i
  have hU := RealMeasure_1.measurable_auxiliary_parameter (measurable_weighted_lower_bound h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i
  have hL := RealMeasure_1.measurable_auxiliary_parameter (measurable_weighted_lower_bound h_loc_24011 lL) e ((4 * j + 2) ^ 3) i
  simp only [integral_scale_term]
  refine Measurable.max ?_ measurable_const
  refine Measurable.sub ?_ measurable_const
  refine Measurable.add (Measurable.add ?_ ?_) ?_
  · exact Measurable.min ((hH.sub measurable_const).const_mul 4) measurable_const
  · exact Measurable.min (hU.const_mul _) measurable_const
  · exact Measurable.min (hL.const_mul _) measurable_const

theorem measurable_interval_cutoff (j : ℕ) (lo hi : ℝ) (i : ℕ) : Measurable fun μ => eval_sum_elim_eq_algebra_map_mul j lo hi i μ := by
  unfold eval_sum_elim_eq_algebra_map_mul
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases hij : i < j
  · simp only [hij, true_and]
    exact measurableSet_Ioo
  · simp [hij]

theorem interval_cutoff_bounds (j : ℕ) (lo hi : ℝ) (i : ℕ) (μ : ℝ) : 0 ≤ eval_sum_elim_eq_algebra_map_mul j lo hi i μ ∧ eval_sum_elim_eq_algebra_map_mul j lo hi i μ ≤ 1 := by
  unfold eval_sum_elim_eq_algebra_map_mul
  split_ifs <;> norm_num

theorem weighted_log_packing_estimate (j : ℕ) (de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL : ℝ) (i : ℕ) (μ : ℝ) :
    integral_scale_term j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i μ = exists_simultaneous_valuation_witness (4 * (RealMeasure_1.exists_uniform_auxiliary_parameters (local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1 μ) e ((4 * j + 2) ^ 3) i - RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j))
      (20 / de * RealMeasure_1.exists_uniform_auxiliary_parameters (local_exponent_sum_sub_correction h_mem_1071 h_loc_318 μ) e ((4 * j + 2) ^ 3) i) (20 / de * RealMeasure_1.exists_uniform_auxiliary_parameters (local_exponent_sum_sub_correction h_loc_24011 lL μ) e ((4 * j + 2) ^ 3) i) := rfl

theorem interval_scale_estimate {lo hi de e : ℝ} (j : ℕ) (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (h_loc_15823 : de ≤ 1 / 10)
    (he : 0 ≤ e) (lie_bracket_eq_zero_of_ne : e ≤ de / (50 * ((4 * j + 2) ^ 3 : ℕ))) {packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL : ℝ}
    (hH : 0 < packing_polynomial_bound ∧ packing_polynomial_bound ≤ lo ∧ 8 * ((4 * j + 2) ^ 3 : ℕ) * hi ≤ pairing_degree_bound_1) (hU : 0 < h_mem_1071 ∧ h_mem_1071 ≤ lo ∧ h_loc_318 = 2 * hi)
    (hL : 0 < h_loc_24011 ∧ h_loc_24011 < lL ∧ 2 * lo * (1 / h_loc_24011 - 1 / lL) = 1 ∧ 8 * hi ≤ lL) :
    (∀ i μ, 0 ≤ integral_scale_term j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i μ ∧ integral_scale_term j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i μ ≤ eval_sum_elim_eq_algebra_map_mul j lo hi i μ) ∧
      (∀ i < j, ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), integral_scale_term j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i μ = 1) ∧
      (∀ i, IntegrableOn (fun μ => (integral_scale_term j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i μ - eval_sum_elim_eq_algebra_map_mul j lo hi i μ) ^ 2 / μ) (Set.Ioi 0)) ∧
      ∑ i ∈ Finset.range j, ∫ μ in Set.Ioi (0 : ℝ), (integral_scale_term j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i μ - eval_sum_elim_eq_algebra_map_mul j lo hi i μ) ^ 2 / μ ≤
        3 * j * de := by
  obtain ⟨h_le_1525, h_arg_3032, hlH⟩ := hH
  obtain ⟨htU, h_arg_7437, h_le_8002⟩ := hU
  obtain ⟨h_le_2284, h_arg_9315, heqL, h_loc_18130⟩ := hL
  have hhi : 0 < hi := hlo.trans hlh
  have h_le_1119 : (0 : ℝ) < ((4 * j + 2) ^ 3 : ℕ) := by positivity
  have hN1 : (1 : ℝ) ≤ ((4 * j + 2) ^ 3 : ℕ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have h_le_1026 : packing_polynomial_bound ≤ pairing_degree_bound_1 := by nlinarith
  have hle_119 : h_mem_1071 ≤ h_loc_318 := by rw [h_le_8002]; linarith
  have hw0 : ∀ k, 0 ≤ RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) k := fun k => RealMeasure_1.auxiliary_parameter_nonneg 1 0 _ k
  have hwa : Antitone (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3)) := RealMeasure_1.auxiliary_parameters_antitone le_rfl _
  have hwq : ∀ k, RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) k ≤ ((4 * j + 2) ^ 3 : ℕ) / 4 :=
    fun k => RealMeasure_1.auxiliary_parameter_le_quarter_1 le_rfl le_rfl _ k
  have h_loc_7383 : ∀ i < j, 1 / 2 ≤ RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) i - RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
    fun i hi => RealMeasure_1.half_le_auxiliary_parameter_difference j hi
  have heN : e * ((4 * j + 2) ^ 3 : ℕ) ≤ de / 50 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 50 * ((4 * j + 2) ^ 3 : ℕ))).1 lie_bracket_eq_zero_of_ne
    nlinarith
  have exists_nonzero_coordinate_determinant : ∀ i μ, 0 ≤ integral_scale_term j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i μ ∧ integral_scale_term j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i μ ≤ eval_sum_elim_eq_algebra_map_mul j lo hi i μ := by
    intro i μ
    rw [weighted_log_packing_estimate]
    refine ⟨joint_cutoff_nonneg _ _ _, ?_⟩
    unfold eval_sum_elim_eq_algebra_map_mul
    split_ifs with hc
    · exact joint_cutoff_le_one _ _ _
    · by_cases hij : i < j
      · have hn : μ ∉ Set.Ioo lo hi := fun h => hc ⟨hij, h⟩
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hn
        rcases hn with h | h
        · rcases le_total 0 μ with h0 | h0
          · have hg := (weighted_log_cutoff_bounds hlo hlh hde h_loc_15823 h_le_2284 h_arg_9315 heqL h_loc_18130).1 μ h0 h
            refine shifted_weight_nonpos _ _ ?_
            rw [auxiliary_parameter_eq_zero_1 hg he, mul_zero]
          · have hg := weighted_log_le_neg_one h_le_2284 h_arg_9315.le h0
            refine shifted_weight_nonpos _ _ ?_
            rw [auxiliary_parameter_eq_zero_1 (by linarith) he, mul_zero]
        · have hg := (weighted_log_interval_bounds (de := de) hlo hlh htU h_arg_7437 h_le_8002).1 μ h
          refine joint_cutoff_nonpos_right _ ?_ _
          rw [auxiliary_parameter_eq_zero_1 hg he, mul_zero]
      · have h1 := weighted_auxiliary_bound h_le_1525 h_le_1026 he ((4 * j + 2) ^ 3) i μ
        have h2 : RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) i ≤ RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j := hwa (not_lt.1 hij)
        refine joint_cutoff_nonpos_left ?_ _ _
        linarith
  have h_le_2398 : ∀ i < j, ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), integral_scale_term j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i μ = 1 := by
    intro i hij μ hμ
    obtain ⟨hμ1, h_le_8774⟩ := hμ
    have h_le_291 : lo ≤ μ := by nlinarith
    have h_le_3652 : μ ≤ hi := by nlinarith
    have hwi : 1 / 2 ≤ RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) i := by
      have := h_loc_7383 i hij
      have := hw0 (i + 1)
      linarith
    rw [weighted_log_packing_estimate]
    apply joint_cutoff_eq_one
    · have hγ := weight_lower_bound_on_interval (N := (4 * j + 2) ^ 3) (by positivity) hlo h_le_1525 h_arg_3032 hlH ⟨h_le_291, h_le_3652⟩
      have hq : 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have h_ne_zero_669 : 0 ≤ local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1 μ := by linarith
      have hr := (RealMeasure_1.auxiliary_parameter_bounds_1 h_ne_zero_669 he ((4 * j + 2) ^ 3) i).1
      have h_loc_206 : RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j ≤ RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) (i + 1) := hwa (by omega)
      have hh := h_loc_7383 i hij
      have e1 : (1 - 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ))) * RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) i ≤
          local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1 μ * RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) i := mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : (1 - 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ))) * RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) i =
          RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) i - RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) i / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) := by ring
      have spe_100 : RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) i / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) ≤ 1 / 16 := by
        rw [div_le_iff₀ (by positivity)]
        have := hwq i
        nlinarith
      linarith
    · have hγ := (weighted_log_interval_bounds (de := de) hlo hlh htU h_arg_7437 h_le_8002).2 μ ⟨h_le_291, h_le_8774⟩
      have h_ne_zero_669 : 0 ≤ local_exponent_sum_sub_correction h_mem_1071 h_loc_318 μ := by linarith
      have hr := (RealMeasure_1.auxiliary_parameter_bounds_1 h_ne_zero_669 he ((4 * j + 2) ^ 3) i).1
      have e1 : de * RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) i ≤ local_exponent_sum_sub_correction h_mem_1071 h_loc_318 μ * RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : de * (1 / 2) ≤ de * RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) i := mul_le_mul_of_nonneg_left hwi hde.le
      rw [show 20 / de * RealMeasure_1.exists_uniform_auxiliary_parameters (local_exponent_sum_sub_correction h_mem_1071 h_loc_318 μ) e ((4 * j + 2) ^ 3) i = 20 * RealMeasure_1.exists_uniform_auxiliary_parameters (local_exponent_sum_sub_correction h_mem_1071 h_loc_318 μ) e ((4 * j + 2) ^ 3) i / de by ring,
        le_div_iff₀ hde]
      linarith
    · have hγ := (weighted_log_cutoff_bounds hlo hlh hde h_loc_15823 h_le_2284 h_arg_9315 heqL h_loc_18130).2 μ ⟨hμ1, h_le_3652⟩
      have h_ne_zero_669 : 0 ≤ local_exponent_sum_sub_correction h_loc_24011 lL μ := by linarith
      have hr := (RealMeasure_1.auxiliary_parameter_bounds_1 h_ne_zero_669 he ((4 * j + 2) ^ 3) i).1
      have e1 : de / 6 * RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) i ≤ local_exponent_sum_sub_correction h_loc_24011 lL μ * RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : de / 6 * (1 / 2) ≤ de / 6 * RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_left hwi (by linarith)
      rw [show 20 / de * RealMeasure_1.exists_uniform_auxiliary_parameters (local_exponent_sum_sub_correction h_loc_24011 lL μ) e ((4 * j + 2) ^ 3) i = 20 * RealMeasure_1.exists_uniform_auxiliary_parameters (local_exponent_sum_sub_correction h_loc_24011 lL μ) e ((4 * j + 2) ^ 3) i / de by ring,
        le_div_iff₀ hde]
      linarith
  have h_integrable_13 : ∀ i, IntegrableOn (fun μ => (integral_scale_term j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i μ - eval_sum_elim_eq_algebra_map_mul j lo hi i μ) ^ 2 / μ) (Set.Ioi 0) ∧
      ∫ μ in Set.Ioi (0 : ℝ), (integral_scale_term j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i μ - eval_sum_elim_eq_algebra_map_mul j lo hi i μ) ^ 2 / μ ≤ 3 * de := by
    intro i
    refine interval_support_estimate (f := fun μ => (integral_scale_term j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i μ - eval_sum_elim_eq_algebra_map_mul j lo hi i μ) ^ 2) hlo hlh hde h_loc_15823
      (((interval_approximation_estimate j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i).sub (measurable_interval_cutoff j lo hi i)).pow_const 2) ?_ ?_ ?_
    · intro μ _
      obtain ⟨h0, h1⟩ := exists_nonzero_coordinate_determinant i μ
      obtain ⟨exi_122, evr_100⟩ := interval_cutoff_bounds j lo hi i μ
      have has_matrix_derivative_at_ratio : 0 ≤ eval_sum_elim_eq_algebra_map_mul j lo hi i μ - integral_scale_term j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i μ := by linarith
      have exists_normalized_moment_derivative : eval_sum_elim_eq_algebra_map_mul j lo hi i μ - integral_scale_term j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i μ ≤ 1 := by linarith
      refine ⟨sq_nonneg _, ?_⟩
      nlinarith
    · intro μ _ hμ
      have analytic_polynomial_condition_of_special_linear : eval_sum_elim_eq_algebra_map_mul j lo hi i μ = 0 := by
        unfold eval_sum_elim_eq_algebra_map_mul
        rw [if_neg fun h => hμ h.2]
      obtain ⟨h0, h1⟩ := exists_nonzero_coordinate_determinant i μ
      rw [analytic_polynomial_condition_of_special_linear] at h1
      show (integral_scale_term j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i μ - eval_sum_elim_eq_algebra_map_mul j lo hi i μ) ^ 2 = 0
      rw [analytic_polynomial_condition_of_special_linear, le_antisymm h1 h0]
      norm_num
    · intro μ hμ
      obtain ⟨hμ1, h_le_8774⟩ := hμ
      show (integral_scale_term j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i μ - eval_sum_elim_eq_algebra_map_mul j lo hi i μ) ^ 2 = 0
      by_cases hij : i < j
      · have hIoo : μ ∈ Set.Ioo lo hi := ⟨by nlinarith, by nlinarith⟩
        have hb1 : eval_sum_elim_eq_algebra_map_mul j lo hi i μ = 1 := by
          unfold eval_sum_elim_eq_algebra_map_mul
          rw [if_pos ⟨hij, hIoo⟩]
        rw [hb1, h_le_2398 i hij μ ⟨hμ1, h_le_8774⟩]
        norm_num
      · have analytic_polynomial_condition_of_special_linear : eval_sum_elim_eq_algebra_map_mul j lo hi i μ = 0 := by
          unfold eval_sum_elim_eq_algebra_map_mul
          rw [if_neg fun h => hij h.1]
        obtain ⟨h0, h1⟩ := exists_nonzero_coordinate_determinant i μ
        rw [analytic_polynomial_condition_of_special_linear] at h1
        rw [analytic_polynomial_condition_of_special_linear, le_antisymm h1 h0]
        norm_num
  refine ⟨exists_nonzero_coordinate_determinant, h_le_2398, fun i => (h_integrable_13 i).1, ?_⟩
  calc ∑ i ∈ Finset.range j, ∫ μ in Set.Ioi (0 : ℝ), (integral_scale_term j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i μ - eval_sum_elim_eq_algebra_map_mul j lo hi i μ) ^ 2 / μ
      ≤ ∑ _i ∈ Finset.range j, 3 * de := Finset.sum_le_sum fun i _ => (h_integrable_13 i).2
    _ = 3 * j * de := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end com_125.prime_power_residue_family_condition
