import P.SubstitutionOfIntegralPolynomialTests_M98322

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.Log_1

private def scalar_profile (w s : ℝ) : ℝ := w * Real.log (1 + Real.exp (s / w))

private def smoothing_weight (w s : ℝ) : ℝ := Real.exp (s / w) / (1 + Real.exp (s / w))

private lemma cont_diff_scalar_profile (w : ℝ) : ContDiff ℝ ∞ (scalar_profile w) :=
  contDiff_const.mul ((contDiff_const.add (contDiff_id.div_const w).exp).log fun s => by positivity)

private lemma has_deriv_at_exp_div (w s : ℝ) :
    HasDerivAt (fun s => Real.exp (s / w)) (Real.exp (s / w) * (1 / w)) s :=
  ((hasDerivAt_id s).div_const w).exp

private lemma deriv_scalar_profile {w : ℝ} (hw : w ≠ 0) : deriv (scalar_profile w) = smoothing_weight w := by
  funext s
  have h := (((has_deriv_at_exp_div w s).const_add 1).log (by positivity)).const_mul w
  rw [show scalar_profile w = fun s => w * Real.log (1 + Real.exp (s / w)) from rfl, h.deriv, smoothing_weight]
  field_simp

private lemma deriv_smoothing_weight {w : ℝ} (hw : w ≠ 0) (s : ℝ) :
    deriv (smoothing_weight w) s = smoothing_weight w s * (1 - smoothing_weight w s) / w := by
  have h := (has_deriv_at_exp_div w s).div ((has_deriv_at_exp_div w s).const_add 1) (by positivity)
  have h' : HasDerivAt (fun s => Real.exp (s / w) / (1 + Real.exp (s / w)))
      ((Real.exp (s / w) * (1 / w) * (1 + Real.exp (s / w)) - Real.exp (s / w) * (Real.exp (s / w) * (1 / w))) /
        (1 + Real.exp (s / w)) ^ 2) s := h
  rw [show smoothing_weight w = fun s => Real.exp (s / w) / (1 + Real.exp (s / w)) from rfl,
    h'.deriv]
  have : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  field_simp

private lemma smoothing_weight_pos (w s : ℝ) : 0 < smoothing_weight w s := by
  unfold smoothing_weight; positivity

private lemma smoothing_weight_lt_one (w s : ℝ) : smoothing_weight w s < 1 := by
  unfold smoothing_weight
  rw [div_lt_one (by positivity)]
  linarith

private lemma scalar_profile_nonneg {w : ℝ} (hw : 0 ≤ w) (s : ℝ) : 0 ≤ scalar_profile w s :=
  mul_nonneg hw (Real.log_nonneg (by linarith [Real.exp_pos (s / w)]))

private lemma sub_scalar_profile_nonpos {w : ℝ} (hw : 0 < w) (s : ℝ) : s - scalar_profile w s ≤ 0 := by
  unfold scalar_profile
  have h : s / w ≤ Real.log (1 + Real.exp (s / w)) := by
    have := Real.log_le_log (Real.exp_pos (s / w)) (by linarith : Real.exp (s / w) ≤ 1 + Real.exp (s / w))
    rwa [Real.log_exp] at this
  have := mul_le_mul_of_nonneg_left h hw.le
  rw [mul_div_cancel₀ s hw.ne'] at this
  linarith

private lemma scalar_profile_le_width_mul_log_two {w s : ℝ} (hw : 0 < w) (h : smoothing_weight w s ≤ 1 / 2) :
    scalar_profile w s ≤ w * Real.log 2 := by
  unfold smoothing_weight at h
  unfold scalar_profile
  have hp : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  rw [div_le_iff₀ hp] at h
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hp (by linarith)) hw.le

private lemma one_le_exp_of_half_le_smoothing_weight {w s : ℝ} (h : 1 / 2 ≤ smoothing_weight w s) : 1 ≤ Real.exp (s / w) := by
  unfold smoothing_weight at h
  have hp : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  rw [le_div_iff₀ hp] at h
  linarith

private lemma nonneg_of_half_le_smoothing_weight {w s : ℝ} (hw : 0 < w) (h : 1 / 2 ≤ smoothing_weight w s) : 0 ≤ s := by
  have h1 := one_le_exp_of_half_le_smoothing_weight h
  have h2 : 0 ≤ s / w := by
    have := Real.log_nonneg h1
    rwa [Real.log_exp] at this
  have := mul_nonneg hw.le h2
  rwa [mul_div_cancel₀ s hw.ne'] at this

private lemma neg_width_mul_log_two_le_sub_profile {w s : ℝ} (hw : 0 < w) (h : 1 / 2 ≤ smoothing_weight w s) :
    -(w * Real.log 2) ≤ s - scalar_profile w s := by
  have h1 := one_le_exp_of_half_le_smoothing_weight h
  unfold scalar_profile
  have h2 : Real.log (1 + Real.exp (s / w)) ≤ Real.log 2 + s / w := by
    have h3 : Real.log (2 * Real.exp (s / w)) = Real.log 2 + s / w := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    rw [← h3]
    exact Real.log_le_log (by positivity) (by linarith)
  have := mul_le_mul_of_nonneg_left h2 hw.le
  rw [mul_add, mul_div_cancel₀ s hw.ne'] at this
  linarith

private lemma abs_lt_log_bound_of_interior_weight {w s ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (h₁ : ε < smoothing_weight w s)
    (h₂ : smoothing_weight w s < 1 - ε) : |s| < w * Real.log (1 / ε) := by
  unfold smoothing_weight at h₁ h₂
  set e := Real.exp (s / w) with he
  have he0 : 0 < e := Real.exp_pos _
  have hp : (0 : ℝ) < 1 + e := by positivity
  rw [lt_div_iff₀ hp] at h₁
  rw [div_lt_iff₀ hp] at h₂
  have congruent_one_pow : ε < 1 / 2 := by nlinarith
  have height_linear_forms_le : e < 1 / ε := by rw [lt_div_iff₀ hε]; nlinarith
  have hlo : ε < e := by nlinarith
  have hs : s = w * Real.log e := by rw [he, Real.log_exp, mul_div_cancel₀ s hw.ne']
  have coefficient_norm_4 : Real.log e < Real.log (1 / ε) := Real.log_lt_log he0 height_linear_forms_le
  have hL2 : -Real.log (1 / ε) < Real.log e := by
    rw [one_div, Real.log_inv, neg_neg]; exact Real.log_lt_log hε hlo
  rw [hs, abs_lt]
  constructor <;> nlinarith

private lemma second_fderiv_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) :
    fderiv ℝ (fderiv ℝ (f - h)) y = fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ h) y := by
  have exi_115 : fderiv ℝ (f - h) =ᶠ[𝓝 y] fderiv ℝ f - fderiv ℝ h := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with z hfz h_loc_20866
    exact fderiv_sub (hfz.differentiableAt (by norm_num)) (h_loc_20866.differentiableAt (by norm_num))
  rw [exi_115.fderiv_eq]
  exact fderiv_sub ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma second_fderiv_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) :
    fderiv ℝ (fderiv ℝ (f + h)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ h) y := by
  have exi_115 : fderiv ℝ (f + h) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ h := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with z hfz h_loc_20866
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (h_loc_20866.differentiableAt (by norm_num))
  rw [exi_115.fderiv_eq]
  exact fderiv_add ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma weight_subgroup_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    mem_weight_subgroup_of_block_diagonal (f - h) y v = mem_weight_subgroup_of_block_diagonal f y v - mem_weight_subgroup_of_block_diagonal h y v := by
  simp only [mem_weight_subgroup_of_block_diagonal, second_fderiv_sub hf hh]
  simp only [FunLike.coe_sub, Pi.sub_apply]
  ring

private lemma second_form_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    mem_weight_subgroup_of_block_diagonal (f + h) y v = mem_weight_subgroup_of_block_diagonal f y v + mem_weight_subgroup_of_block_diagonal h y v := by
  simp only [mem_weight_subgroup_of_block_diagonal, second_fderiv_add hf hh]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

private lemma continuous_on_intertwiner_norm_sq {N : ℕ} {t : Space_1 N → ℝ} (ht : ContDiffOn ℝ ∞ t {0}ᶜ)
    {v : Space_1 N → Space_1 N} (wed_100 : Continuous v) :
    ContinuousOn (fun y => ‖exists_real_invertible_intertwiner (fun z => (t z : ℂ)) y (v y)‖ ^ 2) {0}ᶜ := by
  have hT : ContDiffOn ℝ ∞ (fun z => (t z : ℂ)) {0}ᶜ := ofRealCLM.contDiff.comp_contDiffOn ht
  have hD := hT.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  have h1 := hD.clm_apply wed_100.continuousOn
  have h2 := hD.clm_apply (wed_100.const_smul I).continuousOn
  simp only [exists_real_invertible_intertwiner]
  exact ((h1.sub (continuousOn_const.mul h2)).div_const 2).norm.pow 2

private lemma continuous_complex_coordinate_function {N : ℕ} : Continuous (exists_bounded_radical_certificate : Space_1 N → ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma exists_intertwiner_direction_of_deriv_ne_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {t : E → ℝ} {y : E}
    (ht : DifferentiableAt ℝ t y) {s : Set E} {V : E} (hV : V ∈ Submodule.span ℂ s)
    (eva_108 : fderiv ℝ t y V ≠ 0) : ∃ v ∈ s, exists_real_invertible_intertwiner (fun z => (t z : ℂ)) y v ≠ 0 := by
  set D := fderiv ℝ t y with hD
  have hd : fderiv ℝ (fun z => (t z : ℂ)) y = ofRealCLM.comp D :=
    (ofRealCLM.hasFDerivAt.comp y ht.hasFDerivAt).fderiv
  have h_loc_11417 : ∀ v, exists_real_invertible_intertwiner (fun z => (t z : ℂ)) y v = ((D v : ℂ) - I * (D (I • v) : ℂ)) / 2 := by
    intro v; simp only [exists_real_invertible_intertwiner, hd, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  have aeval_smul_of_homogeneous_2 : ∀ (c : ℂ) (v : E), c • v = c.re • v + c.im • (I • v) := by
    intro c v
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  let W : Submodule ℂ E :=
    { carrier := {v | D v = 0 ∧ D (I • v) = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [mem_ofPred_eq, map_add, smul_add, ha.1, hb.1, ha.2, hb.2, add_zero, and_self]
      zero_mem' := by simp
      smul_mem' := fun c v wed_100 => by
        have h_loc_18809 : I • I • v = -v := by rw [smul_smul, I_mul_I, neg_one_smul]
        refine ⟨?_, ?_⟩
        · show D (c • v) = 0
          rw [aeval_smul_of_homogeneous_2, map_add, map_smul D c.re v, map_smul D c.im (I • v), wed_100.1, wed_100.2]; simp
        · show D (I • c • v) = 0
          rw [show I • c • v = c • I • v from smul_comm I c v, aeval_smul_of_homogeneous_2 c (I • v), map_add, map_smul D c.re (I • v),
            map_smul D c.im (I • I • v), h_loc_18809, map_neg, wed_100.1, wed_100.2]; simp }
  by_contra h
  push Not at h
  have h_ne_zero_245 : s ⊆ W := fun v wed_100 => by
    have h0 := h v wed_100
    rw [h_loc_11417] at h0
    have h1 : (D v : ℂ) - I * (D (I • v) : ℂ) = 0 := by
      rcases div_eq_zero_iff.mp h0 with h | h
      · exact h
      · norm_num at h
    have twisted_real_part_cosine_bound := congrArg Complex.re h1
    have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h1
    simp at twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
    exact ⟨twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at⟩
  exact eva_108 (Submodule.span_le.mpr h_ne_zero_245 hV).1

private lemma exists_uniform_lower_bound_near_zero_set {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {t P : X → ℝ} (ht : ContinuousOn t S) (hP : ContinuousOn P S) (hP0 : ∀ y ∈ S, 0 ≤ P y)
    (hpos : ∀ y ∈ S, t y = 0 → 0 < P y) : ∃ τ > 0, ∃ m > 0, ∀ y ∈ S, |t y| < τ → m ≤ P y := by
  rcases S.eq_empty_or_nonempty with rfl | eva_108
  · exact ⟨1, one_pos, 1, one_pos, fun y hy => absurd hy (notMem_empty y)⟩
  obtain ⟨x, hx, stable_subspace_of_commuting_span⟩ := hS.exists_isMinOn eva_108 (ht.abs.add hP)
  have hx0 : 0 < |t x| + P x := by
    rcases eq_or_ne (t x) 0 with h | h
    · rw [h, abs_zero, zero_add]; exact hpos x hx h
    · have := abs_pos.mpr h; linarith [hP0 x hx]
  refine ⟨(|t x| + P x) / 2, by positivity, (|t x| + P x) / 2, by positivity, fun y hy h_loc_18247 => ?_⟩
  have := isMinOn_iff.mp stable_subspace_of_commuting_span y hy
  simp only [Pi.add_apply] at this
  linarith [abs_nonneg (t y)]

private lemma exists_normalized_scalar_decomposition {N n : ℕ} (C : Cone N n)
    (hC : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ c : ℂ, c ≠ 0 → c • y ∈ C.homogeneous_system_of_integral_extension) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ y' ∈ {z ∈ C.homogeneous_system_of_integral_extension | exists_bounded_radical_certificate z = 1}, y = c • y' := by
  have hy0 : y ≠ 0 := hy.1
  have hpos : 0 < exists_bounded_radical_certificate y := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩
  set r := Real.sqrt (exists_bounded_radical_certificate y) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  refine ⟨r, hc, (r : ℂ)⁻¹ • y, ⟨hC y hy _ (inv_ne_zero hc), ?_⟩, (smul_inv_smul₀ hc y).symm⟩
  have hn : ∀ i, ‖((r : ℂ)⁻¹ • y) i‖ ^ 2 = r⁻¹ ^ 2 * ‖y i‖ ^ 2 := by
    intro i
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_of_nonneg hr0.le, mul_pow]
  simp only [exists_bounded_radical_certificate, hn, ← Finset.mul_sum]
  change r⁻¹ ^ 2 * exists_bounded_radical_certificate y = 1
  rw [inv_pow, hr, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma field_point_condition_add {N : ℕ} {f h : Space_1 N → ℝ} (hf : field_point_condition f) (hh : field_point_condition h) :
    field_point_condition (f + h) :=
  ⟨hf.1.add hh.1, fun c y hc => by simp only [Pi.add_apply, hf.2 c y hc, hh.2 c y hc]⟩

private lemma field_point_condition_sub {N : ℕ} {f h : Space_1 N → ℝ} (hf : field_point_condition f) (hh : field_point_condition h) :
    field_point_condition (f - h) :=
  ⟨hf.1.sub hh.1, fun c y hc => by simp only [Pi.sub_apply, hf.2 c y hc, hh.2 c y hc]⟩

theorem approximation_condition_holds : approximation_condition_2 := by
  intro h_arg_8873 h_loc_12706 h_loc_18719 h_loc_2468 formHeight_1 h_arg_3935 N n C δ φ ψ η hn hη hφ hψ h_loc_3504
  obtain ⟨h_mem_631, h_loc_13001⟩ := hφ
  have h_loc_15362 := h_loc_18719 N n C.toCone
  have h_ne_zero_207 : ∀ y ∈ C.homogeneous_system_of_integral_extension, y ≠ 0 := fun y hy => hy.1
  have hopen : IsOpen ({0}ᶜ : Set (Space_1 N)) := isOpen_compl_singleton
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have h_loc_19326 : ∀ {f : Space_1 N → ℝ}, field_point_condition f → ∀ {y : Space_1 N}, y ≠ 0 → ContDiffAt ℝ 2 f y :=
    fun hf y hy => (hf.1.contDiffAt (hopen.mem_nhds hy)).of_le h2
  set S : Set (Space_1 N) := {y ∈ C.homogeneous_system_of_integral_extension | exists_bounded_radical_certificate y = 1} with h_loc_17124
  have h_loc_820 : IsCompact S := h_loc_15362.1
  have h_subset_73 : S ⊆ C.homogeneous_system_of_integral_extension := fun y hy => hy.1
  have hS0 : S ⊆ {0}ᶜ := fun y hy => h_ne_zero_207 y hy.1
  obtain ⟨ε₁, hε₁, h_loc_2478⟩ := (h_arg_3935 N n C δ hn).2.2.2 φ h_mem_631 S h_subset_73 h_loc_820 (fun y hy => h_loc_13001 y hy.1)
  have h_loc_4444 := h_loc_2478.self_of_nhdsSet
  have hdc : ContinuousOn (fun y => ψ y - φ y) S :=
    (hψ.1.continuousOn.mono hS0).sub (h_mem_631.1.continuousOn.mono hS0)
  set K : Set (Space_1 N) := S ∩ (fun y => ψ y - φ y) ⁻¹' Iic (η / 2) with h_loc_10744
  have h_loc_3009 : IsCompact K :=
    h_loc_820.of_isClosed_subset (hdc.preimage_isClosed_of_isClosed h_loc_820.isClosed isClosed_Iic) inter_subset_left
  have h_subset_74 : K ⊆ C.homogeneous_system_of_integral_extension := fun y hy => hy.1.1
  obtain ⟨ε₂, hε₂, h_loc_14175⟩ := (h_arg_3935 N n C δ hn).2.2.2 ψ hψ K h_subset_74 h_loc_3009 (fun y hy => h_loc_3504 y hy.1.1 (by
    have := hy.2
    simp only [mem_preimage, mem_Iic] at this
    linarith))
  have h_loc_16497 := h_loc_14175.self_of_nhdsSet
  set η₁ := min (ε₂ / 2) (η / 4) with h_arg_14180
  have hη₁ : 0 < η₁ := lt_min (by positivity) (by positivity)
  have h_le_4461 : η₁ ≤ ε₂ / 2 := min_le_left _ _
  have h_le_6788 : η₁ ≤ η / 4 := min_le_right _ _
  obtain ⟨g, h_le_4874, h_arg_6794, h_arg_5769⟩ := h_loc_2468 N n C.toCone (ψ - φ) (field_point_condition_sub hψ h_mem_631) η₁ hη₁
  set ψ₁ := ψ + g with h_arg_2784
  have h_loc_18992 : field_point_condition ψ₁ := field_point_condition_add hψ h_le_4874
  set t := φ - ψ₁ with h_arg_10601
  have h_loc_3363 : field_point_condition t := field_point_condition_sub h_mem_631 h_loc_18992
  have htv : ∀ z, t z = φ z - ψ z - g z := fun z => by
    simp only [h_arg_10601, h_arg_2784, Pi.sub_apply, Pi.add_apply]; ring
  obtain ⟨b₁, hb₁⟩ := (formHeight_1 N n C δ φ h_mem_631).2.1
  obtain ⟨b₂, hb₂⟩ := (formHeight_1 N n C δ ψ₁ h_loc_18992).2.1
  set B := |b₁| + |b₂| with h_arg_4920
  have hB : 0 ≤ B := by positivity
  have h_loc_17407 : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, 0 ≤ measurable_fiber_integral_sum y V := fun y hy V => (((h_loc_12706 N 0).2 y (h_ne_zero_207 y hy)).2 V).2.1
  have hlt : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, |mem_weight_subgroup_of_block_diagonal φ y V - mem_weight_subgroup_of_block_diagonal ψ₁ y V| ≤ B * measurable_fiber_integral_sum y V := by
    intro y hy V
    have h1 := (hb₁ y hy).2 V
    have h2 := (hb₂ y hy).2 V
    have hf := h_loc_17407 y hy V
    calc |mem_weight_subgroup_of_block_diagonal φ y V - mem_weight_subgroup_of_block_diagonal ψ₁ y V| ≤ |mem_weight_subgroup_of_block_diagonal φ y V| + |mem_weight_subgroup_of_block_diagonal ψ₁ y V| := abs_sub _ _
      _ ≤ b₁ * measurable_fiber_integral_sum y V + b₂ * measurable_fiber_integral_sum y V := add_le_add h1.2.1 h2.2.1
      _ ≤ |b₁| * measurable_fiber_integral_sum y V + |b₂| * measurable_fiber_integral_sum y V :=
          add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hf)
            (mul_le_mul_of_nonneg_right (le_abs_self _) hf)
      _ = B * measurable_fiber_integral_sum y V := by rw [h_arg_4920]; ring
  obtain ⟨R, e, σ, -, hσ⟩ := h_loc_15362.2.1
  set derivation_bound_of_polynomial_system : Fin R → Space_1 N → Space_1 N := fun i y l => MvPolynomial.eval y (σ i l) with h_ne_126
  have h_mem_1038 : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ i, C.HomogeneousOppositeMap y (derivation_bound_of_polynomial_system i y) :=
    fun y hy i => (hσ y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have h_cont_82 : ∀ i, Continuous (derivation_bound_of_polynomial_system i) := fun i => continuous_pi fun l => MvPolynomial.continuous_eval _
  set P : Space_1 N → ℝ := fun y => ∑ i, ‖exists_real_invertible_intertwiner (fun z => (t z : ℂ)) y (derivation_bound_of_polynomial_system i y)‖ ^ 2 with h_loc_20177
  have hPc : ContinuousOn P S :=
    (continuousOn_finsetSum _ fun i _ => continuous_on_intertwiner_norm_sq h_loc_3363.1 (h_cont_82 i)).mono hS0
  have hP0 : ∀ y, 0 ≤ P y := fun y => Finset.sum_nonneg fun i _ => by positivity
  have h_lt_117 : ∀ y ∈ S, t y = 0 → 0 < P y := by
    intro y hy h_loc_18247
    have hy0 := h_ne_zero_207 y hy.1
    obtain ⟨V, h_mem_1980, hV⟩ := h_arg_5769 y hy.1 (by
      simp only [Pi.sub_apply]
      linarith [htv y])
    have hfg : (ψ - φ) + g = fun z => -t z := by
      funext z; simp only [Pi.add_apply, Pi.sub_apply, htv z]; ring
    rw [hfg, show (fun z => -t z) = -t from rfl, fderiv_neg] at hV
    have hV' : fderiv ℝ t y V ≠ 0 := by
      intro h0; apply hV; simp [h0]
    have hdiff : DifferentiableAt ℝ t y := (h_loc_19326 h_loc_3363 hy0).differentiableAt (by norm_num)
    obtain ⟨v, ⟨i, rfl⟩, wed_100⟩ := exists_intertwiner_direction_of_deriv_ne_zero hdiff ((hσ y hy.1 V).1 h_mem_1980) hV'
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr wed_100) 2⟩
  obtain ⟨τ₀, h_loc_6163, m, hm, h_loc_542⟩ := exists_uniform_lower_bound_near_zero_set h_loc_820 (h_loc_3363.1.continuousOn.mono hS0) hPc
    (fun y _ => hP0 y) h_lt_117
  obtain ⟨F, hF⟩ : ∃ F, ∀ y ∈ S, ∑ i, measurable_fiber_integral_sum y (derivation_bound_of_polynomial_system i y) ≤ F := by
    obtain ⟨F, hF⟩ := h_loc_820.exists_bound_of_continuousOn (f := fun y => ∑ i, exists_bounded_radical_certificate (derivation_bound_of_polynomial_system i y))
      (continuous_finsetSum _ fun i _ => continuous_complex_coordinate_function.comp (h_cont_82 i)).continuousOn
    refine ⟨F, fun y hy => ?_⟩
    calc ∑ i, measurable_fiber_integral_sum y (derivation_bound_of_polynomial_system i y) ≤ ∑ i, exists_bounded_radical_certificate (derivation_bound_of_polynomial_system i y) := Finset.sum_le_sum fun i _ => by
          have := (((h_loc_12706 N 0).2 y (h_ne_zero_207 y hy.1)).2 (derivation_bound_of_polynomial_system i y)).2.2.1
          rwa [hy.2, div_one] at this
      _ ≤ F := le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hF y hy)
  set ε₃ := min ε₁ ε₂ with h_arg_5289
  have h_lt_712 : 0 < ε₃ := lt_min hε₁ hε₂
  have h_le_2730 : ε₃ ≤ ε₁ := min_le_left _ _
  have h_le_2451 : ε₃ ≤ ε₂ := min_le_right _ _
  set ε := min (1 / 4) (ε₃ / (2 * (B + 1))) with h_arg_3884
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have h_le_3872 : ε ≤ 1 / 4 := min_le_left _ _
  have h_le_7505 : ε * B ≤ ε₃ / 2 := by
    have h : ε ≤ ε₃ / (2 * (B + 1)) := min_le_right _ _
    have h' : ε₃ / (2 * (B + 1)) * B ≤ ε₃ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right h hB) h'
  set L := Real.log (1 / ε) with h_loc_21268
  have hL : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set F' := max F 0 with h_arg_7421
  have hF' : 0 ≤ F' := le_max_right _ _
  set w := min (min (ε₃ / 4) (τ₀ / (2 * (L + 1)))) (ε * m / (4 * (B * F' + 1))) with h_arg_5646
  have hw : 0 < w := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have h_le_7083 : w ≤ ε₃ / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have h_lt_855 : w * L < τ₀ := by
    have h : w ≤ τ₀ / (2 * (L + 1)) := le_trans (min_le_left _ _) (min_le_right _ _)
    have h' : w * (2 * (L + 1)) ≤ τ₀ := by rwa [le_div_iff₀ (by positivity)] at h
    linarith [mul_nonneg hw.le hL]
  have h_lt_729 : B * F' < ε / (2 * w) * m := by
    have h : w ≤ ε * m / (4 * (B * F' + 1)) := min_le_right _ _
    have h' : w * (4 * (B * F' + 1)) ≤ ε * m := by rwa [le_div_iff₀ (by positivity)] at h
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    linarith [mul_nonneg (mul_nonneg hB hF') hw.le]
  have h_loc_5194 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_le_1950 : w * Real.log 2 ≤ w := by simpa using mul_le_mul_of_nonneg_left h_loc_5194 hw.le
  have hκ : ContDiff ℝ ∞ (scalar_profile w) := cont_diff_scalar_profile w
  set χ : Space_1 N → ℝ := φ - scalar_profile w ∘ t with h_arg_2246
  have h_loc_13866 : ∀ z, χ z = φ z - scalar_profile w (t z) := fun z => rfl
  have h_loc_255 : field_point_condition χ := ⟨h_mem_631.1.sub (hκ.comp_contDiffOn h_loc_3363.1), fun c y hc => by
    rw [h_loc_13866, h_loc_13866, h_mem_631.2 c y hc, h_loc_3363.2 c y hc]⟩
  have h_loc_1296 : ∀ y, y ≠ 0 → ∀ V, mem_weight_subgroup_of_block_diagonal χ y V = mem_weight_subgroup_of_block_diagonal φ y V - smoothing_weight w (t y) * (mem_weight_subgroup_of_block_diagonal φ y V - mem_weight_subgroup_of_block_diagonal ψ₁ y V) -
      smoothing_weight w (t y) * (1 - smoothing_weight w (t y)) / w * ‖exists_real_invertible_intertwiner (fun z => (t z : ℂ)) y V‖ ^ 2 := by
    intro y hy V
    have h_loc_17468 : ContDiffAt ℝ 2 (scalar_profile w) (t y) := hκ.contDiffAt.of_le h2
    have h1 : mem_weight_subgroup_of_block_diagonal χ y V = mem_weight_subgroup_of_block_diagonal φ y V - mem_weight_subgroup_of_block_diagonal (scalar_profile w ∘ t) y V :=
      weight_subgroup_sub (h_loc_19326 h_mem_631 hy) (h_loc_17468.comp y (h_loc_19326 h_loc_3363 hy)) V
    have h2' := h_arg_8873.2.2.1 (Space_1 N) (scalar_profile w) t y V (h_loc_19326 h_loc_3363 hy) h_loc_17468
    have h3 : mem_weight_subgroup_of_block_diagonal t y V = mem_weight_subgroup_of_block_diagonal φ y V - mem_weight_subgroup_of_block_diagonal ψ₁ y V := weight_subgroup_sub (h_loc_19326 h_mem_631 hy) (h_loc_19326 h_loc_18992 hy) V
    rw [deriv_scalar_profile hw.ne', deriv_smoothing_weight hw.ne', h3] at h2'
    rw [h1, h2']
    ring
  have complex_function_pairing : ∀ y, y ≠ 0 → ∀ V, C.gram_form_eq_quadratic_of_sum δ χ y V = (1 - smoothing_weight w (t y)) * C.gram_form_eq_quadratic_of_sum δ φ y V +
      smoothing_weight w (t y) * C.gram_form_eq_quadratic_of_sum δ ψ₁ y V -
      smoothing_weight w (t y) * (1 - smoothing_weight w (t y)) / w * ‖exists_real_invertible_intertwiner (fun z => (t z : ℂ)) y V‖ ^ 2 := by
    intro y hy V
    simp only [ConeMatrixWitness.gram_form_eq_quadratic_of_sum]
    rw [h_loc_1296 y hy V]
    ring
  have h_mem_568 : ∀ y ∈ S, C.effective_mordell_bound δ χ y := by
    intro y hy
    have hy0 := h_ne_zero_207 y hy.1
    have h_le_6593 := smoothing_weight_pos w (t y)
    have h_le_5226 := smoothing_weight_lt_one w (t y)
    set lam := smoothing_weight w (t y) with homogeneous_pred
    have hk : 0 ≤ lam * (1 - lam) / w := div_nonneg (mul_nonneg h_le_6593.le (by linarith)) hw.le
    rcases le_or_gt lam ε with hA | hA
    · refine h_loc_4444 y hy hy.1 χ ?_ ?_
      · have := scalar_profile_le_width_mul_log_two hw (s := t y) (by linarith)
        rw [h_loc_13866]
        linarith
      · intro V _
        rw [h_loc_1296 y hy0 V]
        have hf := h_loc_17407 y hy.1 V
        have hd := (abs_le.mp (hlt y hy.1 V)).1
        have hq : 0 ≤ lam * (1 - lam) / w * ‖exists_real_invertible_intertwiner (fun z => (t z : ℂ)) y V‖ ^ 2 := by positivity
        have h1 : lam * (B * measurable_fiber_integral_sum y V) ≤ ε₁ * measurable_fiber_integral_sum y V := by
          calc lam * (B * measurable_fiber_integral_sum y V) ≤ ε * (B * measurable_fiber_integral_sum y V) := mul_le_mul_of_nonneg_right hA (by positivity)
            _ = (ε * B) * measurable_fiber_integral_sum y V := by ring
            _ ≤ (ε₃ / 2) * measurable_fiber_integral_sum y V := mul_le_mul_of_nonneg_right h_le_7505 hf
            _ ≤ ε₁ * measurable_fiber_integral_sum y V := mul_le_mul_of_nonneg_right (by linarith) hf
        linarith [mul_le_mul_of_nonneg_left hd h_le_6593.le]
    rcases le_or_gt (1 - ε) lam with hB' | hB'
    · have exc_101 : 0 ≤ t y := nonneg_of_half_le_smoothing_weight hw (by linarith)
      have hg := abs_le.mp (h_arg_6794 y hy0).1
      have hlo_123 : y ∈ K := ⟨hy, by
        simp only [mem_preimage, mem_Iic]
        linarith [htv y]⟩
      refine h_loc_16497 y hlo_123 hy.1 χ ?_ ?_
      · have := neg_width_mul_log_two_le_sub_profile hw (s := t y) (by linarith)
        rw [h_loc_13866]
        linarith [htv y]
      · intro V _
        rw [h_loc_1296 y hy0 V]
        have hf := h_loc_17407 y hy.1 V
        have hd := (abs_le.mp (hlt y hy.1 V)).2
        have hq : 0 ≤ lam * (1 - lam) / w * ‖exists_real_invertible_intertwiner (fun z => (t z : ℂ)) y V‖ ^ 2 := by positivity
        have h_loc_16599 : mem_weight_subgroup_of_block_diagonal ψ₁ y V = mem_weight_subgroup_of_block_diagonal ψ y V + mem_weight_subgroup_of_block_diagonal g y V := second_form_add (h_loc_19326 hψ hy0) (h_loc_19326 h_le_4874 hy0) V
        have hgl := (abs_le.mp ((h_arg_6794 y hy0).2 V)).2
        have h1 : (1 - lam) * (B * measurable_fiber_integral_sum y V) ≤ (ε₂ / 2) * measurable_fiber_integral_sum y V := by
          calc (1 - lam) * (B * measurable_fiber_integral_sum y V) ≤ ε * (B * measurable_fiber_integral_sum y V) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = (ε * B) * measurable_fiber_integral_sum y V := by ring
            _ ≤ (ε₃ / 2) * measurable_fiber_integral_sum y V := mul_le_mul_of_nonneg_right h_le_7505 hf
            _ ≤ (ε₂ / 2) * measurable_fiber_integral_sum y V := mul_le_mul_of_nonneg_right (by linarith) hf
        have h3 : η₁ * measurable_fiber_integral_sum y V ≤ (ε₂ / 2) * measurable_fiber_integral_sum y V := mul_le_mul_of_nonneg_right h_le_4461 hf
        linarith [mul_le_mul_of_nonneg_left hd (by linarith : (0 : ℝ) ≤ 1 - lam)]
    have habs : |t y| < w * L := abs_lt_log_bound_of_interior_weight hw hε hA hB'
    have h_loc_15097 : m ≤ P y := h_loc_542 y hy (by linarith)
    have h_le_3024 : ε / (2 * w) ≤ lam * (1 - lam) / w := by
      rw [div_le_div_iff₀ (by positivity) hw]
      have : ε / 2 ≤ lam * (1 - lam) := by nlinarith
      linarith [mul_le_mul_of_nonneg_right this hw.le]
    have theta_addition_condition_of_plane_curve : ∀ i, C.gram_form_eq_quadratic_of_sum δ χ y (derivation_bound_of_polynomial_system i y) ≤
        B * measurable_fiber_integral_sum y (derivation_bound_of_polynomial_system i y) - lam * (1 - lam) / w * ‖exists_real_invertible_intertwiner (fun z => (t z : ℂ)) y (derivation_bound_of_polynomial_system i y)‖ ^ 2 := by
      intro i
      rw [complex_function_pairing y hy0]
      have hf := h_loc_17407 y hy.1 (derivation_bound_of_polynomial_system i y)
      have h1 := (abs_le.mp ((hb₁ y hy.1).2 (derivation_bound_of_polynomial_system i y)).1).2
      have h2 := (abs_le.mp ((hb₂ y hy.1).2 (derivation_bound_of_polynomial_system i y)).1).2
      have h_loc_21736 : b₁ * measurable_fiber_integral_sum y (derivation_bound_of_polynomial_system i y) ≤ |b₁| * measurable_fiber_integral_sum y (derivation_bound_of_polynomial_system i y) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hf
      have h2' : b₂ * measurable_fiber_integral_sum y (derivation_bound_of_polynomial_system i y) ≤ |b₂| * measurable_fiber_integral_sum y (derivation_bound_of_polynomial_system i y) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hf
      have hb1 : 0 ≤ |b₁| * measurable_fiber_integral_sum y (derivation_bound_of_polynomial_system i y) := by positivity
      have hb2 : 0 ≤ |b₂| * measurable_fiber_integral_sum y (derivation_bound_of_polynomial_system i y) := by positivity
      linarith [mul_le_mul_of_nonneg_left (h1.trans h_loc_21736) (by linarith : (0 : ℝ) ≤ 1 - lam),
        mul_le_mul_of_nonneg_left (h2.trans h2') h_le_6593.le, mul_nonneg h_le_6593.le hb1,
        mul_le_mul_of_nonneg_right h_le_5226.le hb2]
    have hsum : ∑ i, C.gram_form_eq_quadratic_of_sum δ χ y (derivation_bound_of_polynomial_system i y) < ∑ _i : Fin R, (0 : ℝ) := by
      rw [Finset.sum_const_zero]
      calc ∑ i, C.gram_form_eq_quadratic_of_sum δ χ y (derivation_bound_of_polynomial_system i y)
          ≤ ∑ i, (B * measurable_fiber_integral_sum y (derivation_bound_of_polynomial_system i y) -
              lam * (1 - lam) / w * ‖exists_real_invertible_intertwiner (fun z => (t z : ℂ)) y (derivation_bound_of_polynomial_system i y)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => theta_addition_condition_of_plane_curve i
        _ = B * ∑ i, measurable_fiber_integral_sum y (derivation_bound_of_polynomial_system i y) - lam * (1 - lam) / w * P y := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ B * F' - ε / (2 * w) * m := by
            have dimension_eq : ∑ i, measurable_fiber_integral_sum y (derivation_bound_of_polynomial_system i y) ≤ F' := (hF y hy).trans (le_max_left _ _)
            have := mul_le_mul h_le_3024 h_loc_15097 hm.le hk
            linarith [mul_le_mul_of_nonneg_left dimension_eq hB]
        _ < 0 := by linarith
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hsum
    exact ((h_arg_3935 N n C δ hn).2.2.1 χ h_loc_255 y hy.1).2.2 (derivation_bound_of_polynomial_system i y) (h_mem_1038 y hy.1 i) hi
  have h_loc_16104 : C.field_point_and_mordell_bounds δ χ := by
    refine ⟨h_loc_255, fun y hy => ?_⟩
    obtain ⟨c, hc, y', hy', rfl⟩ := exists_normalized_scalar_decomposition C.toCone (fun z hz c hc => ((h_loc_15362.2.2 z hz).1 c hc).1) hy
    exact ((h_arg_3935 N n C δ hn).2.2.1 χ h_loc_255 y' hy'.1).1 c hc (h_mem_568 y' hy')
  refine ⟨χ, h_loc_16104, fun y hy => ⟨?_, ?_⟩⟩
  · rw [h_loc_13866]
    linarith [scalar_profile_nonneg hw.le (t y)]
  · rw [h_loc_13866]
    have h1 := sub_scalar_profile_nonpos hw (t y)
    have hg := abs_le.mp (h_arg_6794 y (h_ne_zero_207 y hy)).1
    linarith [htv y]

end w_arith.Hyperbolic_1.Log_1
