import P.Space_M11240

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.AnalyticExpansion

open w_arith.Hyperbolic_1

section h_arg_13082

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma differentiable_fderiv_of_cont_diff {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (fderiv ℝ f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

private lemma second_form_add {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (y v : E) :
    mem_weight_subgroup_of_block_diagonal (fun z => f z + g z) y v = mem_weight_subgroup_of_block_diagonal f y v + mem_weight_subgroup_of_block_diagonal g y v := by
  have h : (fderiv ℝ fun z => f z + g z) = fun z => fderiv ℝ f z + fderiv ℝ g z :=
    funext fun z => fderiv_add (hf.differentiable (by norm_num) z) (hg.differentiable (by norm_num) z)
  have h2 : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y =
      fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    fderiv_add (differentiable_fderiv_of_cont_diff hf y) (differentiable_fderiv_of_cont_diff hg y)
  simp only [mem_weight_subgroup_of_block_diagonal, h, h2, add_apply]
  ring

private lemma second_form_const_mul {f : E → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (y v : E) :
    mem_weight_subgroup_of_block_diagonal (fun z => c * f z) y v = c * mem_weight_subgroup_of_block_diagonal f y v := by
  have h : (fderiv ℝ fun z => c * f z) = fun z => c • fderiv ℝ f z :=
    funext fun z => fderiv_const_mul (hf.differentiable (by norm_num) z) c
  have h2 : fderiv ℝ (fun z => c • fderiv ℝ f z) y = c • fderiv ℝ (fderiv ℝ f) y :=
    fderiv_const_smul (differentiable_fderiv_of_cont_diff hf y) c
  simp only [mem_weight_subgroup_of_block_diagonal, h, h2, smul_apply, smul_eq_mul]
  ring

private lemma directional_form_add_const (f : E → ℝ) (c : ℝ) (y v : E) :
    mem_weight_subgroup_of_block_diagonal (fun z => f z + c) y v = mem_weight_subgroup_of_block_diagonal f y v := by
  have h : (fderiv ℝ fun z => f z + c) = fderiv ℝ f := funext fun z => fderiv_add_const c
  simp only [mem_weight_subgroup_of_block_diagonal, h]

private lemma real_part_eq_continuous_linear_map : (fun c : ℂ => c.re) = ⇑reCLM := funext fun c => (reCLM_apply c).symm

private lemma real_part_defect_zero (x u : ℂ) : mem_weight_subgroup_of_block_diagonal (fun c : ℂ => c.re) x u = 0 := by
  have h : fderiv ℝ (fun c : ℂ => c.re) = fun _ => reCLM := by
    rw [real_part_eq_continuous_linear_map]; exact funext fun _ => reCLM.fderiv
  simp [mem_weight_subgroup_of_block_diagonal, h]

end h_arg_13082

private lemma hyperbolic_bound_nonneg {ι : Type} [Fintype ι] (u : ι → ℂ) : 0 ≤ exists_bounded_radical_certificate u :=
  Finset.sum_nonneg fun i _ => by positivity

private lemma norm_coord_sq_le_energy {n : ℕ} (u : Space_1 n) : ‖u‖ ^ 2 ≤ exists_bounded_radical_certificate u := by
  have h : ‖u‖ ≤ Real.sqrt (exists_bounded_radical_certificate u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun k => ‖u k‖ ^ 2) (fun k _ => by positivity) (Finset.mem_univ i)
  calc ‖u‖ ^ 2 ≤ Real.sqrt (exists_bounded_radical_certificate u) ^ 2 := by gcongr
    _ = exists_bounded_radical_certificate u := Real.sq_sqrt (hyperbolic_bound_nonneg u)

private lemma singleton_energy_eq_norm_sq (c : ℂ) : exists_bounded_radical_certificate (fun _ : Fin 1 => c) = ‖c‖ ^ 2 := by
  simp [exists_bounded_radical_certificate]

private lemma cont_diff_radical_certificate {ι : Type} [Fintype ι] : ContDiff ℝ ∞ (exists_bounded_radical_certificate : (ι → ℂ) → ℝ) := by
  unfold exists_bounded_radical_certificate
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)


private lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := by
  exact WithTop.coe_le_coe.2 le_top

theorem polynomial_bound_on_affine_disk (hL : matrix_analyticity_hypothesis) {n : ℕ} {Ω : Set (Space_1 n)} {w : Space_1 n → ℝ}
    (h_mem_2487 : IsOpen Ω) (hw : analytic_weight_condition_2 Ω w) (ht : admissible_weight_3 Ω w) {y v : Space_1 n} (wed_100 : v ≠ 0)
    (hD : ∀ ζ ∈ closedBall (0 : ℂ) 1, y + ζ • v ∈ Ω) (P : Polynomial ℂ)
    (hP : ∀ ζ ∈ sphere (0 : ℂ) 1, w (y + ζ • v) ≤ (P.eval ζ).re) : w y ≤ (P.eval 0).re := by
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    exact wed_100 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  set L : Space_1 n →L[ℂ] ℂ := (v j)⁻¹ • ContinuousLinearMap.proj j with h_loc_21268
  have h_loc_24748 : L v = 1 := by simp [h_loc_21268, hj]
  set T : Space_1 n →L[ℂ] Space_1 n := ContinuousLinearMap.id ℂ (Space_1 n) - L.smulRight v with h_arg_14208
  have h_lt_1271 : T v = 0 := by simp [h_arg_14208, h_loc_24748]
  set Lp : Space_1 n →L[ℂ] Space_1 1 := ContinuousLinearMap.pi fun _ => L with h_arg_13450
  have hsub : ∀ z, z - y = (L z - L y) • v + (T z - T y) := by
    intro z
    simp only [h_arg_14208, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, sub_smul]
    abel
  have hdist : ∀ z, dist z (y + (L z - L y) • v) = ‖T z - T y‖ := by
    intro z
    rw [dist_eq_norm]
    congr 1
    rw [sub_add_eq_sub_sub, hsub z]
    abel
  have hLp : ∀ z, exists_bounded_radical_certificate (Lp z - Lp y) = ‖L z - L y‖ ^ 2 := by
    intro z
    have : Lp z - Lp y = fun _ => L z - L y := funext fun _ => by simp [h_arg_13450]
    rw [this, singleton_energy_eq_norm_sq]
  set m := (w y - (P.eval 0).re) / 2 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have h_loc_1476 : IsCompact ((fun ζ : ℂ => y + ζ • v) '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image (by fun_prop)
  have h_loc_21174 : (fun ζ : ℂ => y + ζ • v) '' closedBall 0 1 ⊆ Ω := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hD ζ hζ
  obtain ⟨δ0, prime_bound_le, h_loc_17464⟩ := h_loc_1476.exists_thickening_subset_open h_mem_2487 h_loc_21174
  set G : Space_1 n → ℝ := fun z => (P.eval (L z - L y)).re with hG
  have hco_100 : Continuous G := Complex.continuous_re.comp (P.continuous.comp (by fun_prop))
  have h_mem_1520 : UpperSemicontinuousOn (fun z => w z + -G z) Ω :=
    hw.1.add hco_100.neg.continuousOn.upperSemicontinuousOn
  obtain ⟨u, hu, h_arg_10901⟩ := upperSemicontinuousOn_iff_preimage_Iio.1 h_mem_1520 m
  have h_loc_4856 : IsCompact ((fun ζ : ℂ => y + ζ • v) '' sphere 0 1) :=
    (isCompact_sphere 0 1).image (by fun_prop)
  have h_loc_16063 : (fun ζ : ℂ => y + ζ • v) '' sphere 0 1 ⊆ Ω ∩ u := by
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [← h_arg_10901]
    refine ⟨hD ζ (sphere_subset_closedBall hζ), ?_⟩
    have h_mem_2302 : L (y + ζ • v) - L y = ζ := by simp [h_loc_24748]
    show w _ + -G _ < m
    simp only [hG, h_mem_2302]
    linarith [hP ζ hζ]
  obtain ⟨h_le_8259, hδ1, h_loc_455⟩ := h_loc_4856.exists_thickening_subset_open (h_mem_2487.inter hu) h_loc_16063
  set η := min δ0 h_le_8259 / 2 with h_arg_14563
  have hlt_103 : 0 < η := by rw [h_arg_14563]; exact half_pos (lt_min prime_bound_le hδ1)
  have h_lt_411 : η < δ0 := by rw [h_arg_14563]; linarith [min_le_left δ0 h_le_8259]
  have h_lt_1208 : η < h_le_8259 := by rw [h_arg_14563]; linarith [min_le_right δ0 h_le_8259]
  set K := {z : Space_1 n | ‖L z - L y‖ ≤ 1 ∧ ‖T z - T y‖ ≤ η} with h_loc_10744
  have hlo_123 : y ∈ K := by simp [h_loc_10744, hlt_103.le]
  have h_subset_14 : K ⊆ Ω := by
    intro z hz
    apply h_loc_17464
    rw [mem_thickening_iff]
    exact ⟨y + (L z - L y) • v, ⟨L z - L y, by simpa using hz.1, rfl⟩, by rw [hdist]; linarith [hz.2]⟩
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · show IsClosed ({z : Space_1 n | ‖L z - L y‖ ≤ 1} ∩ {z : Space_1 n | ‖T z - T y‖ ≤ η})
      exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)
    · refine (isBounded_closedBall (x := y) (r := ‖v‖ + η)).subset fun z hz => ?_
      rw [mem_closedBall, dist_eq_norm, hsub z]
      calc ‖(L z - L y) • v + (T z - T y)‖ ≤ ‖L z - L y‖ * ‖v‖ + ‖T z - T y‖ :=
            (norm_add_le _ _).trans (by rw [norm_smul])
        _ ≤ 1 * ‖v‖ + η := by gcongr; exacts [hz.1, hz.2]
        _ = ‖v‖ + η := by ring
  obtain ⟨q, h_loc_11889, hq⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨y, hlo_123⟩ hKc (hw.1.mono h_subset_14)
  obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    P.continuous.continuousOn
  have hGK : ∀ z ∈ K, -R ≤ G z := by
    intro z hz
    have h1 := hR (L z - L y) (by simpa using hz.1)
    have h2 := Complex.abs_re_le_norm (P.eval (L z - L y))
    simp only [hG]
    linarith [neg_abs_le (P.eval (L z - L y)).re]
  set ε := m / 2 with hε
  set A := (|w q| + |R| + m) / η ^ 2 with hA
  have h_ne_zero_861 : 0 ≤ A := by rw [hA]; positivity
  have h_loc_6938 : A * η ^ 2 = |w q| + |R| + m := by rw [hA]; field_simp
  set f2 : Space_1 n → ℝ := fun z => exists_bounded_radical_certificate (Lp z - Lp y) with hf2
  set map_ring_bifiltration_exp_mul_exp : Space_1 n → ℝ := fun z => exists_bounded_radical_certificate (T z - T y) with h_loc_17662
  set ψ : Space_1 n → ℝ := fun z => G z + -ε * f2 z + A * map_ring_bifiltration_exp_mul_exp z + ε with hψ
  have hPs : ContDiff ℝ ∞ (fun c : ℂ => P.eval c) := (P.differentiable.contDiff).restrict_scalars ℝ
  have h_le_3485 : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ (fun z : Space_1 n => L z - L y) :=
      (L.restrictScalars ℝ).contDiff.sub contDiff_const
    exact reCLM.contDiff.comp (hPs.comp h1)
  have h_loc_15127 : ContDiff ℝ ∞ f2 := cont_diff_radical_certificate.comp ((Lp.restrictScalars ℝ).contDiff.sub contDiff_const)
  have h_loc_24131 : ContDiff ℝ ∞ map_ring_bifiltration_exp_mul_exp := cont_diff_radical_certificate.comp ((T.restrictScalars ℝ).contDiff.sub contDiff_const)
  have hψs : ContDiff ℝ ∞ ψ := ((h_le_3485.add (contDiff_const.mul h_loc_15127)).add (contDiff_const.mul h_loc_24131)).add
    contDiff_const
  have h_loc_1296 : ∀ p, mem_weight_subgroup_of_block_diagonal ψ p v = -ε := by
    intro p
    have two : ∀ f : Space_1 n → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ 2 f := fun f hf => hf.of_le two_le_infty
    have hne_106 : mem_weight_subgroup_of_block_diagonal G p v = 0 := by
      have hga : AnalyticAt ℂ ((fun c => P.eval c) ∘ fun z : Space_1 n => L z - L y) p :=
        (P.differentiable.analyticAt _).comp ((L.analyticAt p).sub analyticAt_const)
      have := hL.2.1 (Space_1 n) ℂ (fun c : ℂ => c.re) (fun z => P.eval (L z - L y)) p v
        (reCLM.contDiff.contDiffAt.of_le two_le_infty |>.congr_of_eventuallyEq
          (Eventually.of_forall fun c => (reCLM_apply c))) hga
      rw [real_part_defect_zero] at this
      exact this
    have h_loc_19797 : mem_weight_subgroup_of_block_diagonal f2 p v = 1 := by
      change mem_weight_subgroup_of_block_diagonal (exists_bounded_radical_certificate ∘ fun z => Lp z - Lp y) p v = 1
      have hga : AnalyticAt ℂ (fun z : Space_1 n => Lp z - Lp y) p := (Lp.analyticAt p).sub analyticAt_const
      have := hL.2.1 (Space_1 n) (Space_1 1) exists_bounded_radical_certificate (fun z => Lp z - Lp y) p v
        ((cont_diff_radical_certificate.of_le two_le_infty).contDiffAt) hga
      have hd : fderiv ℂ (fun z : Space_1 n => Lp z - Lp y) p v = fun _ => 1 := by
        rw [fderiv_sub_const, Lp.fderiv]
        funext i
        simp [h_arg_13450, h_loc_24748]
      rw [hd, (hL.2.2.2 1 _ _).1, singleton_energy_eq_norm_sq] at this
      simpa using this
    have h_loc_15128 : mem_weight_subgroup_of_block_diagonal map_ring_bifiltration_exp_mul_exp p v = 0 := by
      change mem_weight_subgroup_of_block_diagonal (exists_bounded_radical_certificate ∘ fun z => T z - T y) p v = 0
      have hga : AnalyticAt ℂ (fun z : Space_1 n => T z - T y) p := (T.analyticAt p).sub analyticAt_const
      have := hL.2.1 (Space_1 n) (Space_1 n) exists_bounded_radical_certificate (fun z => T z - T y) p v
        ((two _ cont_diff_radical_certificate).contDiffAt) hga
      have hd : fderiv ℂ (fun z : Space_1 n => T z - T y) p v = 0 := by
        rw [fderiv_sub_const, T.fderiv, h_lt_1271]
      rw [hd, (hL.2.2.2 n _ _).1] at this
      simpa [exists_bounded_radical_certificate] using this
    rw [hψ, directional_form_add_const, second_form_add (two _ (h_le_3485.add (contDiff_const.mul h_loc_15127))) (two _ (contDiff_const.mul h_loc_24131)),
      second_form_add (two _ h_le_3485) (two _ (contDiff_const.mul h_loc_15127)), second_form_const_mul (two _ h_loc_15127),
      second_form_const_mul (two _ h_loc_24131), hne_106, h_loc_19797, h_loc_15128]
    ring
  have h_loc_18546 : (w - ψ) = fun z => w z + -ψ z := funext fun z => by simp [sub_eq_add_neg]
  have h_loc_8737 : UpperSemicontinuousOn (fun z => w z + -ψ z) K :=
    (hw.1.mono h_subset_14).add hψs.continuous.neg.continuousOn.upperSemicontinuousOn
  obtain ⟨p, h_loc_21698, hp⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨y, hlo_123⟩ hKc h_loc_8737
  have h_loc_18787 : ψ y = (P.eval 0).re + ε := by simp [hψ, hG, hf2, h_loc_17662, exists_bounded_radical_certificate]
  have hpy : w y + -ψ y ≤ w p + -ψ p := isMaxOn_iff.1 hp y hlo_123
  have h_loc_9 : G p + -ε * ‖L p - L y‖ ^ 2 + A * exists_bounded_radical_certificate (T p - T y) + ε = ψ p := by simp [hψ, hf2, h_loc_17662, hLp]
  have h_loc_18290 := hyperbolic_bound_nonneg (T p - T y)
  have hζ1 : ‖L p - L y‖ < 1 := by
    refine lt_of_le_of_ne h_loc_21698.1 fun heq => ?_
    have hpV : p ∈ Ω ∩ u := by
      apply h_loc_455
      rw [mem_thickening_iff]
      exact ⟨y + (L p - L y) • v, ⟨L p - L y, by simpa using heq, rfl⟩, by rw [hdist]; linarith [h_loc_21698.2]⟩
    have hlt' : w p + -G p < m := by
      have : p ∈ Ω ∩ (fun z => w z + -G z) ⁻¹' Iio m := by rw [h_arg_10901]; exact hpV
      exact this.2
    rw [heq, one_pow, mul_one] at h_loc_9
    have h_loc_102 := mul_nonneg h_ne_zero_861 h_loc_18290
    linarith
  have pol_110 : ‖T p - T y‖ < η := by
    refine lt_of_le_of_ne h_loc_21698.2 fun heq => ?_
    have h1 : η ^ 2 ≤ exists_bounded_radical_certificate (T p - T y) := heq ▸ norm_coord_sq_le_energy _
    have h2 : A * η ^ 2 ≤ A * exists_bounded_radical_certificate (T p - T y) := mul_le_mul_of_nonneg_left h1 h_ne_zero_861
    have h3 : ‖L p - L y‖ ^ 2 ≤ 1 := by
      have := h_loc_21698.1
      nlinarith [norm_nonneg (L p - L y)]
    have h4 := hGK p h_loc_21698
    have h5 : w p ≤ w q := isMaxOn_iff.1 hq p h_loc_21698
    have abv_100 := le_abs_self (w q)
    have h7 := le_abs_self R
    have h_loc_9582 : ε * ‖L p - L y‖ ^ 2 ≤ ε * 1 := mul_le_mul_of_nonneg_left h3 (by rw [hε]; linarith)
    rw [neg_mul] at h_loc_9
    linarith
  have h_ne_zero_472 : K ∈ 𝓝 p := by
    have hUo : IsOpen ({z : Space_1 n | ‖L z - L y‖ < 1} ∩ {z : Space_1 n | ‖T z - T y‖ < η}) :=
      (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
    exact Filter.mem_of_superset (hUo.mem_nhds ⟨hζ1, pol_110⟩) fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hloc : IsLocalMax (w - ψ) p := by rw [h_loc_18546]; exact hp.isLocalMax h_ne_zero_472
  have := ht p (h_subset_14 h_loc_21698) ψ hψs hloc v
  rw [h_loc_1296 p] at this
  linarith

end w_arith.Hyperbolic_1.AnalyticExpansion
