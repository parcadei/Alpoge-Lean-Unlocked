import P.SubstitutionOfIntegralPolynomialTests_M98322

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex WithLp
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.Log_1

variable {N n : ℕ}

private lemma directional_form_congr {f g : Space_1 N → ℝ} {y : Space_1 N} (h : f =ᶠ[𝓝 y] g) (v : Space_1 N) :
    mem_weight_subgroup_of_block_diagonal f y v = mem_weight_subgroup_of_block_diagonal g y v := by
  have h' : fderiv ℝ f =ᶠ[𝓝 y] fderiv ℝ g := h.eventuallyEq_nhds.mono fun z hz => hz.fderiv_eq
  simp only [mem_weight_subgroup_of_block_diagonal, h'.fderiv_eq]

private lemma second_form_add {f g : Space_1 N → ℝ} {y : Space_1 N} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y)
    (v : Space_1 N) : mem_weight_subgroup_of_block_diagonal (fun z => f z + g z) y v = mem_weight_subgroup_of_block_diagonal f y v + mem_weight_subgroup_of_block_diagonal g y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hg1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have h : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z :=
    (hf1.and hg1).mono fun z hz => fderiv_add hz.1 hz.2
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg2 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    (hf2.hasFDerivAt.add hg2.hasFDerivAt).fderiv
  simp only [mem_weight_subgroup_of_block_diagonal, h.fderiv_eq, e, FunLike.coe_add, Pi.add_apply]
  ring

private lemma second_form_const_mul {f : Space_1 N → ℝ} {y : Space_1 N} (hf : ContDiffAt ℝ 2 f y) (a : ℝ) (v : Space_1 N) :
    mem_weight_subgroup_of_block_diagonal (fun z => a * f z) y v = a * mem_weight_subgroup_of_block_diagonal f y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have h : fderiv ℝ (fun z => a * f z) =ᶠ[𝓝 y] fun z => a • fderiv ℝ f z :=
    hf1.mono fun z hz => fderiv_const_mul hz a
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : fderiv ℝ (fun z => a • fderiv ℝ f z) y = a • fderiv ℝ (fderiv ℝ f) y :=
    (hf2.hasFDerivAt.const_smul a).fderiv
  simp only [mem_weight_subgroup_of_block_diagonal, h.fderiv_eq, e, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma directional_form_add_const (f : Space_1 N → ℝ) (y : Space_1 N) (a : ℝ) (v : Space_1 N) :
    mem_weight_subgroup_of_block_diagonal (fun z => f z + a) y v = mem_weight_subgroup_of_block_diagonal f y v := by
  have h : fderiv ℝ (fun z => f z + a) = fderiv ℝ f := funext fun x => fderiv_add_const a
  simp only [mem_weight_subgroup_of_block_diagonal, h]

private def coordinate_distance (y z : Space_1 N) : ℝ :=
  1 - ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2 / (‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2)

private lemma radical_certificate_eq_norm_sq (z : Space_1 N) : exists_bounded_radical_certificate z = ‖toLp 2 z‖ ^ 2 := by
  simp [exists_bounded_radical_certificate, EuclideanSpace.norm_sq_eq]

private lemma quadratic_value_smul_eq_sq_mul (c : ℂ) (z : Space_1 N) : exists_bounded_radical_certificate (c • z) = ‖c‖ ^ 2 * exists_bounded_radical_certificate z := by
  simp [exists_bounded_radical_certificate, mul_pow, Finset.mul_sum]

private lemma coordinate_distance_smul_right (y z : Space_1 N) {c : ℂ} (hc : c ≠ 0) : coordinate_distance y (c • z) = coordinate_distance y z := by
  have hc' : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hc)
  simp only [coordinate_distance, toLp_smul, inner_smul_right, norm_smul, norm_mul, mul_pow, mul_assoc]
  rw [mul_div_mul_left _ _ hc']

private lemma coordinate_distance_self {y : Space_1 N} (hy : y ≠ 0) : coordinate_distance y y = 0 := by
  have hY : toLp 2 y ≠ 0 := by simpa using hy
  have h : ‖toLp 2 y‖ ≠ 0 := norm_ne_zero_iff.2 hY
  have hn : ‖inner ℂ (toLp 2 y) (toLp 2 y)‖ = ‖toLp 2 y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [coordinate_distance, hn, show (‖toLp 2 y‖ ^ 2) ^ 2 = ‖toLp 2 y‖ ^ 2 * ‖toLp 2 y‖ ^ 2 by ring,
    div_self (mul_ne_zero (pow_ne_zero 2 h) (pow_ne_zero 2 h)), sub_self]

private lemma coordinate_distance_nonneg (y z : Space_1 N) : 0 ≤ coordinate_distance y z := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (toLp 2 y) (toLp 2 z)
  have h2 : ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2 ≤ ‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2 := by
    rw [← mul_pow, mul_comm]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [coordinate_distance, sub_nonneg]
  exact div_le_one_of_le₀ h2 (by positivity)

private lemma coordinate_distance_smooth_off_zero (y : Space_1 N) : ContDiffOn ℝ ∞ (coordinate_distance y) {0}ᶜ := by
  by_cases hy : y = 0
  · subst hy
    have h0 : coordinate_distance (0 : Space_1 N) = fun _ => 1 := by funext z; simp [coordinate_distance]
    rw [h0]
    exact contDiffOn_const
  have hY : ‖toLp 2 y‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hy)
  have h1 : ContDiff ℝ ∞ (fun z : Space_1 N => toLp 2 z) := PiLp.contDiff_toLp
  have h2 : ContDiff ℝ ∞ (fun z : Space_1 N => inner ℂ (toLp 2 y) (toLp 2 z)) := contDiff_const.inner ℂ h1
  have h3 : ContDiff ℝ ∞ (fun z : Space_1 N => ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2) := (contDiff_norm_sq ℂ).comp h2
  have h4 : ContDiff ℝ ∞ (fun z : Space_1 N => ‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2) :=
    ((contDiff_norm_sq ℂ).comp h1).mul contDiff_const
  refine contDiffOn_const.sub (h3.contDiffOn.div h4.contDiffOn fun z hz => ?_)
  have int_109 : ‖toLp 2 z‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hz)
  positivity

private lemma exists_smul_norm_sq_le_distance {y z : Space_1 N} (hy : y ≠ 0) (hz : coordinate_distance y z ≤ 1 / 2) :
    ∃ c : ℂ, c ≠ 0 ∧ ‖c • z - y‖ ^ 2 ≤ 2 * exists_bounded_radical_certificate y * coordinate_distance y z := by
  set Y : EuclideanSpace ℂ (Fin N) := toLp 2 y with h_loc_21456
  set Z : EuclideanSpace ℂ (Fin N) := toLp 2 z with h_arg_7554
  set p := inner ℂ Y Z with h_loc_5588
  have hY : 0 < ‖Y‖ := norm_pos_iff.2 (by simpa [h_loc_21456] using hy)
  have hq : 1 / 2 ≤ ‖p‖ ^ 2 / (‖Z‖ ^ 2 * ‖Y‖ ^ 2) := by
    simp only [coordinate_distance] at hz; linarith
  have int_109 : 0 < ‖Z‖ := by
    rcases (norm_nonneg Z).lt_or_eq with h | h
    · exact h
    · rw [← h] at hq; simp at hq; linarith
  have hP : 0 < ‖p‖ := by
    rcases (norm_nonneg p).lt_or_eq with h | h
    · exact h
    · rw [← h] at hq; simp at hq; linarith
  have hp : p ≠ 0 := norm_pos_iff.1 hP
  set c : ℂ := ((‖Y‖ ^ 2 : ℝ) : ℂ) / p with h_arg_12545
  have hc : c ≠ 0 := div_ne_zero (by exact_mod_cast (pow_pos hY 2).ne') hp
  refine ⟨c, hc, ?_⟩
  have hsup : ‖c • z - y‖ ≤ ‖c • Z - Y‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have := PiLp.norm_apply_le (c • Z - Y) i
    simpa [h_loc_21456, h_arg_7554] using this
  have h_loc_3270 : ‖c‖ = ‖Y‖ ^ 2 / ‖p‖ := by
    rw [h_arg_12545, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hY 2)]
  have hinner : RCLike.re (inner ℂ (c • Z) Y) = ‖Y‖ ^ 2 := by
    rw [inner_smul_left, ← inner_conj_symm, ← map_mul, h_arg_12545, div_mul_cancel₀ _ hp]
    norm_cast
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ‖c • Z - Y‖ ^ 2 = ‖Y‖ ^ 2 * ‖Y‖ ^ 2 * ‖Z‖ ^ 2 / ‖p‖ ^ 2 - ‖Y‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, hinner, norm_smul, h_loc_3270]
    field_simp
    ring
  have h_loc_16538 : exists_bounded_radical_certificate y = ‖Y‖ ^ 2 := radical_certificate_eq_norm_sq y
  rw [h_loc_16538]
  set q := ‖p‖ ^ 2 / (‖Z‖ ^ 2 * ‖Y‖ ^ 2) with h_arg_1052
  have hs : coordinate_distance y z = 1 - q := rfl
  have tangent_size_one_of_height_axioms : q ≤ 1 := by linarith [coordinate_distance_nonneg y z]
  have h_mem_1226 : 0 < q := by linarith
  have hlo_102 : ‖Y‖ ^ 2 * ‖Y‖ ^ 2 * ‖Z‖ ^ 2 / ‖p‖ ^ 2 - ‖Y‖ ^ 2 = ‖Y‖ ^ 2 * (1 - q) / q := by
    rw [h_arg_1052]
    field_simp
  have h_loc_3471 : ‖Y‖ ^ 2 * (1 - q) / q ≤ 2 * ‖Y‖ ^ 2 * (1 - q) := by
    rw [div_le_iff₀ h_mem_1226]
    have h1 : 0 ≤ ‖Y‖ ^ 2 * (1 - q) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  calc ‖c • z - y‖ ^ 2 ≤ ‖c • Z - Y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsup 2
    _ = _ := parabolic_lie_automorphism_exp_of_nilpotent_ad
    _ = _ := hlo_102
    _ ≤ _ := h_loc_3471
    _ = _ := by rw [hs]

private lemma exists_differential_minorant (hSup : bombieri_lang_height_condition_3) (hMin : exists_common_minorant_with_error) (C : ConeMatrixWitness N n) (δ : ℝ) (hn : 0 < n)
    {ι : Type} (s : Finset ι) (φ : ι → Space_1 N → ℝ) : (∀ i ∈ s, C.field_point_and_mordell_bounds δ (φ i)) →
    ∀ η > 0, ∃ χ, C.field_point_and_mordell_bounds δ χ ∧ ∀ i ∈ s, ∀ z ∈ C.homogeneous_system_of_integral_extension, χ z ≤ φ i z + η := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _ η _
    obtain ⟨c, hc⟩ := (hSup N n C δ hn).1
    exact ⟨_, hc, by simp⟩
  | insert a s ha ih =>
    intro hφ η hη
    obtain ⟨χ₀, hχ₀, hle⟩ := ih (fun i hi => hφ i (Finset.mem_insert_of_mem hi)) (η / 2) (half_pos hη)
    have ha' := hφ a (Finset.mem_insert_self a s)
    obtain ⟨χ, hχ, h_loc_1615⟩ :=
      hMin N n C δ χ₀ (φ a) (η / 2) hn (half_pos hη) hχ₀ ha'.1 fun z hz _ => ha'.2 z hz
    refine ⟨χ, hχ, fun i hi z hz => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · linarith [(h_loc_1615 z hz).2]
    · linarith [(h_loc_1615 z hz).1, hle i hi z hz]

private lemma radical_bound_pos_of_unit {z : Space_1 N} (hz : z ≠ 0) : 0 < exists_bounded_radical_certificate z := by
  rw [radical_certificate_eq_norm_sq]
  have : toLp 2 z ≠ 0 := by simpa using hz
  positivity

theorem comparison_principle_holds : comparison_principle_2 := by
  intro _ h_loc_12706 h_loc_18719 formHeight_1 hSup hMin N n C δ ψ y hn hψ hy hei_109
  have hyp : y ∈ C.homogeneous_system_of_integral_extension := by
    obtain ⟨_, hF, -⟩ := hy
    exact hF.1
  have hy0 : y ≠ 0 := hyp.1
  have eval_weighted_homogeneous_smul_1 : ∀ z ∈ C.homogeneous_system_of_integral_extension, ∀ c : ℂ, c ≠ 0 → c • z ∈ C.homogeneous_system_of_integral_extension := fun z hz c hc =>
    (((h_loc_18719 N n C.toCone).2.2 z hz).1 c hc).1
  have hopen : ∀ z : Space_1 N, z ≠ 0 → ({0}ᶜ : Set (Space_1 N)) ∈ 𝓝 z := fun z hz =>
    isOpen_compl_singleton.mem_nhds hz
  obtain ⟨h_loc_230, parameter_pos_1, hloc⟩ := (hSup N n C δ hn).2.2.2 ψ hψ {y} (Set.singleton_subset_iff.2 hyp)
    isCompact_singleton fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact hy
  rw [nhdsSet_singleton, Metric.eventually_nhds_iff] at hloc
  obtain ⟨ρ₁, h_le_7006, hloc⟩ := hloc
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hei_109
  obtain ⟨ρ₂, h_ne_zero_1154, hei_109⟩ := hei_109
  set ρ := min ρ₁ ρ₂ with hρ
  have h_lt_112 : 0 < ρ := lt_min h_le_7006 h_ne_zero_1154
  have hny : 0 < exists_bounded_radical_certificate y := radical_bound_pos_of_unit hy0
  set r₂ := min (1 / 2) (ρ ^ 2 / (4 * exists_bounded_radical_certificate y)) with hr₂
  have h_lt_1293 : 0 < r₂ := lt_min (by norm_num) (by positivity)
  have h_le_2212 : r₂ ≤ 1 / 2 := min_le_left _ _
  set r₁ := r₂ / 2 with hr₁
  have h_lt_1229 : 0 < r₁ := by positivity
  have h_loc_19040 : ∀ z ∈ C.homogeneous_system_of_integral_extension, coordinate_distance y z ≤ r₂ → ∃ c : ℂ, c ≠ 0 ∧ c • z ∈ C.homogeneous_system_of_integral_extension ∧ dist (c • z) y < ρ := by
    intro z hz h_ne_zero_105
    obtain ⟨c, hc, hle⟩ := exists_smul_norm_sq_le_distance hy0 (h_ne_zero_105.trans h_le_2212)
    refine ⟨c, hc, eval_weighted_homogeneous_smul_1 z hz c hc, ?_⟩
    rw [dist_eq_norm]
    have h1 : 2 * exists_bounded_radical_certificate y * coordinate_distance y z ≤ ρ ^ 2 / 2 := by
      calc 2 * exists_bounded_radical_certificate y * coordinate_distance y z ≤ 2 * exists_bounded_radical_certificate y * (ρ ^ 2 / (4 * exists_bounded_radical_certificate y)) := by
            gcongr; exact h_ne_zero_105.trans (min_le_right _ _)
        _ = ρ ^ 2 / 2 := by field_simp; ring
    nlinarith [norm_nonneg (c • z - y)]
  have h_loc_13459 : field_point_condition (coordinate_distance y) := ⟨coordinate_distance_smooth_off_zero y, fun c z hc => coordinate_distance_smul_right y z hc⟩
  obtain ⟨definable_vector_combination, hbg⟩ := (formHeight_1 N n C δ _ h_loc_13459).2.1
  set σ := h_loc_230 / (|definable_vector_combination| + 1) with h_arg_14565
  have hσ : 0 < σ := by positivity
  have h_iff_5 : σ ≤ h_loc_230 := div_le_self parameter_pos_1.le (by linarith [abs_nonneg definable_vector_combination])
  have h_le_8813 : σ * |definable_vector_combination| ≤ h_loc_230 := by
    rw [h_arg_14565, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg definable_vector_combination]
  set ε := σ * r₁ / 8 with h_arg_3884
  have hε : 0 < ε := by positivity
  obtain ⟨K, h_loc_10744⟩ : ∃ K : Set (Space_1 N), K = {z ∈ C.homogeneous_system_of_integral_extension | exists_bounded_radical_certificate z = 1} ∩ coordinate_distance y ⁻¹' Icc r₁ r₂ :=
    ⟨_, rfl⟩
  have hK : IsCompact K := by
    have hK0 : IsCompact {z ∈ C.homogeneous_system_of_integral_extension | exists_bounded_radical_certificate z = 1} := (h_loc_18719 N n C.toCone).1
    have hsub : {z ∈ C.homogeneous_system_of_integral_extension | exists_bounded_radical_certificate z = 1} ⊆ {0}ᶜ := fun z hz => hz.1.1
    have nonvanishing_on_closed_ball_of_frequently : IsClosed K := h_loc_10744 ▸
      ((coordinate_distance_smooth_off_zero y).continuousOn.mono hsub).preimage_isClosed_of_isClosed hK0.isClosed isClosed_Icc
    exact hK0.of_isClosed_subset nonvanishing_on_closed_ball_of_frequently (h_loc_10744 ▸ inter_subset_left)
  have hcov : ∀ z ∈ K, ∃ φ, C.field_point_and_mordell_bounds δ φ ∧ φ z < ψ z + ε := by
    intro z hz
    rw [h_loc_10744] at hz
    obtain ⟨c, hc, hcz, hdist⟩ := h_loc_19040 z hz.1.1 hz.2.2
    obtain ⟨φ, hφ, hlt⟩ := hei_109 (hdist.trans_le (min_le_right _ _)) hcz ε hε
    refine ⟨φ, hφ, ?_⟩
    rwa [hφ.1.2 c z hc, hψ.2 c z hc] at hlt
  choose! Φ hΦ h_arg_8901 using hcov
  obtain ⟨t, backward_orbit_weight_2, h_le_1872⟩ := hK.elim_nhds_subcover (fun z => {w | Φ z w < ψ w + ε}) fun z hz => by
    have h_loc_8439 : z ≠ 0 := by rw [h_loc_10744] at hz; exact hz.1.1.1
    have h1 : ContinuousAt (Φ z) z := (hΦ z hz).1.1.continuousOn.continuousAt (hopen z h_loc_8439)
    have h2 : ContinuousAt ψ z := hψ.1.continuousOn.continuousAt (hopen z h_loc_8439)
    exact h1.eventually_lt (h2.add continuousAt_const) (h_arg_8901 z hz)
  obtain ⟨χ, hχ, h_loc_1615⟩ := exists_differential_minorant hSup hMin C δ hn t Φ (fun i hi => hΦ i (backward_orbit_weight_2 i hi)) ε hε
  have h_lt_259 : ∀ z ∈ C.homogeneous_system_of_integral_extension, r₁ ≤ coordinate_distance y z → coordinate_distance y z ≤ r₂ → χ z < ψ z + 2 * ε := by
    intro z hz h1 h2
    have form_nonneg_of_mem : 0 < exists_bounded_radical_certificate z := radical_bound_pos_of_unit hz.1
    have hs : 0 < Real.sqrt (exists_bounded_radical_certificate z) := Real.sqrt_pos.2 form_nonneg_of_mem
    obtain ⟨c, h_arg_12545⟩ : ∃ c : ℂ, c = (((Real.sqrt (exists_bounded_radical_certificate z))⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
    have hc : c ≠ 0 := by rw [h_arg_12545]; exact_mod_cast (inv_pos.2 hs).ne'
    have hcz : c • z ∈ K := by
      rw [h_loc_10744]
      refine ⟨⟨eval_weighted_homogeneous_smul_1 z hz c hc, ?_⟩, ?_⟩
      · rw [quadratic_value_smul_eq_sq_mul, h_arg_12545, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), inv_pow,
          Real.sq_sqrt form_nonneg_of_mem.le, inv_mul_cancel₀ form_nonneg_of_mem.ne']
      · show coordinate_distance y (c • z) ∈ Icc r₁ r₂
        rw [coordinate_distance_smul_right y z hc]
        exact ⟨h1, h2⟩
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 (h_le_1872 hcz)
    have h3 := h_loc_1615 i hi (c • z) (eval_weighted_homogeneous_smul_1 z hz c hc)
    have h4 : Φ i (c • z) < ψ (c • z) + ε := hwi
    rw [hχ.1.2 c z hc] at h3
    rw [hψ.2 c z hc] at h4
    linarith
  obtain ⟨h_le_2442, h_loc_2016⟩ := (formHeight_1 N n C δ ψ hψ).2.1
  obtain ⟨h_arg_7210, h_arg_2819⟩ := (formHeight_1 N n C δ χ hχ.1).2.1
  set M := |h_le_2442| + |h_arg_7210| + 4 * ε + ε + 1 with hM
  have first_period_eq : 0 ≤ M := by positivity
  obtain ⟨finite_set_weight_2, h_arg_11734⟩ : ∃ f : Space_1 N → ℝ, f = fun z => Real.smoothTransition ((coordinate_distance y z - r₁) / (r₂ - r₁)) :=
    ⟨_, rfl⟩
  have h_loc_2984 : ContDiffOn ℝ ∞ finite_set_weight_2 {0}ᶜ := h_arg_11734 ▸
    Real.smoothTransition.contDiff.comp_contDiffOn (((coordinate_distance_smooth_off_zero y).sub contDiffOn_const).div_const _)
  have h_le_1236 : ∀ z, 0 ≤ finite_set_weight_2 z := fun z => by rw [h_arg_11734]; exact Real.smoothTransition.nonneg _
  have hr : 0 < r₂ - r₁ := by rw [hr₁]; linarith
  obtain ⟨ψ', h_arg_12560⟩ : ∃ f : Space_1 N → ℝ, f = fun z => ψ z + σ * coordinate_distance y z + M * finite_set_weight_2 z - 4 * ε := ⟨_, rfl⟩
  have h_loc_5422 : field_point_condition ψ' := by
    refine ⟨h_arg_12560 ▸ ((hψ.1.add (contDiffOn_const.mul (coordinate_distance_smooth_off_zero y))).add
      (contDiffOn_const.mul h_loc_2984)).sub contDiffOn_const, fun c z hc => ?_⟩
    rw [h_arg_12560, h_arg_11734]
    simp only [hψ.2 c z hc, coordinate_distance_smul_right y z hc]
  have h_exists_120 : ∀ z ∈ C.homogeneous_system_of_integral_extension, ψ' z ≤ χ z + ε → C.effective_mordell_bound δ ψ' z := by
    intro z hz hle
    have hg0 := coordinate_distance_nonneg y z
    rcases lt_or_ge (coordinate_distance y z) r₁ with h1 | h1
    · obtain ⟨c, hc, hcz, hdist⟩ := h_loc_19040 z hz (h1.le.trans (by rw [hr₁]; linarith))
      have hw0 : c • z ≠ 0 := hcz.1
      have h_loc_18451 : coordinate_distance y (c • z) < r₁ := by rw [coordinate_distance_smul_right y z hc]; exact h1
      have h_loc_20391 : ψ (c • z) - h_loc_230 ≤ ψ' (c • z) := by
        rw [h_arg_12560]
        simp only
        have h2 := mul_nonneg hσ.le (coordinate_distance_nonneg y (c • z))
        have h3 := mul_nonneg first_period_eq (h_le_1236 (c • z))
        have h4 : 4 * ε ≤ h_loc_230 := by
          rw [h_arg_3884, hr₁]
          nlinarith
        linarith
      have exi_115 : ψ' =ᶠ[𝓝 (c • z)] fun u => (ψ u + σ * coordinate_distance y u) + -(4 * ε) := by
        have hcont : ContinuousAt (coordinate_distance y) (c • z) :=
          (coordinate_distance_smooth_off_zero y).continuousOn.continuousAt (hopen _ hw0)
        filter_upwards [hcont.eventually_lt continuousAt_const h_loc_18451] with u hu
        have h2 : finite_set_weight_2 u = 0 := by
          rw [h_arg_11734]
          exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
        rw [h_arg_12560]
        simp only [h2]
        ring
      have h_loc_2490 : ContDiffAt ℝ 2 ψ (c • z) := (hψ.1.contDiffAt (hopen _ hw0)).of_le (WithTop.coe_le_coe.2 le_top)
      have hg2 : ContDiffAt ℝ 2 (coordinate_distance y) (c • z) :=
        ((coordinate_distance_smooth_off_zero y).contDiffAt (hopen _ hw0)).of_le (WithTop.coe_le_coe.2 le_top)
      have h_loc_1296 : ∀ V, C.HomogeneousOppositeMap (c • z) V →
          mem_weight_subgroup_of_block_diagonal ψ' (c • z) V ≤ mem_weight_subgroup_of_block_diagonal ψ (c • z) V + h_loc_230 * measurable_fiber_integral_sum (c • z) V := by
        intro V _
        rw [directional_form_congr exi_115, directional_form_add_const,
          second_form_add h_loc_2490 (g := fun u => σ * coordinate_distance y u) (contDiffAt_const.mul hg2), second_form_const_mul hg2]
        have hF := (((h_loc_12706 N 0).2 (c • z) hw0).2 V).2.1
        have hb := ((hbg (c • z) hcz).2 V).2.1
        have h5 : mem_weight_subgroup_of_block_diagonal (coordinate_distance y) (c • z) V ≤ |definable_vector_combination| * measurable_fiber_integral_sum (c • z) V :=
          (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self definable_vector_combination) hF))
        have abv_100 : σ * mem_weight_subgroup_of_block_diagonal (coordinate_distance y) (c • z) V ≤ h_loc_230 * measurable_fiber_integral_sum (c • z) V :=
          calc _ ≤ σ * (|definable_vector_combination| * measurable_fiber_integral_sum (c • z) V) := mul_le_mul_of_nonneg_left h5 hσ.le
            _ = (σ * |definable_vector_combination|) * measurable_fiber_integral_sum (c • z) V := by ring
            _ ≤ h_loc_230 * measurable_fiber_integral_sum (c • z) V := mul_le_mul_of_nonneg_right h_le_8813 hF
        linarith
      have hw := hloc (hdist.trans_le (min_le_left _ _)) hcz ψ' h_loc_20391 h_loc_1296
      have h2 := ((hSup N n C δ hn).2.2.1 ψ' h_loc_5422 (c • z) hcz).1 c⁻¹ (inv_ne_zero hc) hw
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
    · exfalso
      rw [h_arg_12560] at hle
      simp only at hle
      rcases le_or_gt (coordinate_distance y z) r₂ with h2 | h2
      · have h3 := h_lt_259 z hz h1 h2
        have h4 : σ * r₁ ≤ σ * coordinate_distance y z := mul_le_mul_of_nonneg_left h1 hσ.le
        have h5 := mul_nonneg first_period_eq (h_le_1236 z)
        linarith
      · have h3 : finite_set_weight_2 z = 1 := by
          rw [h_arg_11734]
          exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).2 (by linarith))
        rw [h3] at hle
        have h4 := (h_loc_2016 z hz).1
        have h5 := (h_arg_2819 z hz).1
        have abv_100 := mul_nonneg hσ.le hg0
        have h7 := neg_abs_le (ψ z)
        have h_loc_9582 := le_abs_self (χ z)
        have h_loc_102 := le_abs_self h_le_2442
        have hlo_156 := le_abs_self h_arg_7210
        have h_loc_5274 := abs_le.1 h4
        have h12 := abs_le.1 h5
        linarith [h_loc_5274.1, h12.2]
  obtain ⟨χ', hχ', h_arg_6378⟩ := hMin N n C δ χ ψ' ε hn hε hχ h_loc_5422 h_exists_120
  refine ⟨χ', hχ', ?_⟩
  have h1 := (h_arg_6378 y hyp).2
  have hgy : coordinate_distance y y = 0 := coordinate_distance_self hy0
  have hsy : finite_set_weight_2 y = 0 := by
    rw [h_arg_11734]
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
  rw [h_arg_12560] at h1
  simp only [hgy, hsy] at h1
  linarith

end w_arith.Hyperbolic_1.Log_1
