import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.CircleIsometries

variable {n : ℕ}

private lemma measure_preserving_unit_smul {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun ζ : Space_1 n => u • ζ) := by
  have h1 : MeasurePreserving (fun z : ℂ => u * z) := by
    let c : Circle := ⟨u, by simpa [Submonoid.unitSphere, mem_sphere_zero_iff_norm] using hu⟩
    convert LinearIsometryEquiv.measurePreserving (rotation c) using 1
    ext z
    rw [rotation_apply]
  exact measurePreserving_pi (fun _ => volume) (fun _ => volume) (fun _ => h1)

private lemma measurable_embedding_unit_smul {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurableEmbedding (fun ζ : Space_1 n => u • ζ) :=
  (Homeomorph.smulOfNeZero u (by rintro rfl; simp at hu)).isClosedEmbedding.measurableEmbedding

private lemma lintegral_unit_smul {u : ℂ} (hu : ‖u‖ = 1) (G : Space_1 n → ENNReal) :
    ∫⁻ ζ, G (u • ζ) = ∫⁻ ζ, G ζ :=
  (measure_preserving_unit_smul hu).lintegral_comp_emb (measurable_embedding_unit_smul hu) G

private lemma weighted_integral_unit_smul {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) {u : ℂ} (hu : ‖u‖ = 1)
    (F : Space_1 n → ℝ) : ∫ ζ, ρ ζ * F (u • ζ) = ∫ ζ, ρ ζ * F ζ := by
  rw [← (measure_preserving_unit_smul hu).integral_comp (measurable_embedding_unit_smul hu) (fun ζ => ρ ζ * F ζ)]
  congr 1
  ext ζ
  rw [hρ.2.2.2.2 u ζ hu]

private lemma continuous_mul_of_tsupport_subset_1 {Y : Type*} [TopologicalSpace Y] {ρ G : Y → ℝ}
    (h_loc_19504 : Continuous ρ) (hG : ∀ p ∈ tsupport ρ, ContinuousAt G p) : Continuous fun p => ρ p * G p := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p ∈ tsupport ρ
  · exact h_loc_19504.continuousAt.mul (hG p hp)
  · have h1 : ∀ᶠ x in 𝓝 p, ρ x = 0 := notMem_tsupport_iff_eventuallyEq.1 hp
    have h2 : (fun _ => (0 : ℝ)) =ᶠ[𝓝 p] fun x => ρ x * G x := h1.mono fun x hx => by simp [hx]
    exact continuousAt_const.congr h2

open scoped ComplexOrder in
private lemma diagonal_differential_estimate (hL : matrix_analyticity_hypothesis) {v : Space_1 n → ℝ} {x : Space_1 n}
    (wed_100 : ContDiffAt ℝ 2 v x) (hpos : ∀ u, 0 ≤ mem_weight_subgroup_of_block_diagonal v x u) (w : Space_1 n) :
    mem_weight_subgroup_of_block_diagonal v x w ≤ local_differential_value v x * exists_bounded_radical_certificate w := by
  obtain ⟨H, hH, hq⟩ := hL.1 n v x wed_100
  have h_lt_1150 : ∀ w, 0 ≤ (star w ⬝ᵥ H.mulVec w).re := fun w => by rw [← hq]; exact hpos w
  have trace_bound_of_entry_bounds : local_differential_value v x = ∑ j, (H j j).re := by
    simp only [local_differential_value, hq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [drop_nonpos_of_zero_direction, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hq, trace_bound_of_entry_bounds]
  have h_loc_14536 : H.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨hH, fun w => ?_⟩
    refine Complex.nonneg_iff.2 ⟨h_lt_1150 w, ?_⟩
    exact (Complex.conj_eq_iff_im.1 (hH.star_dotProduct_mulVec_comm w w)).symm
  obtain ⟨m, a, h_analytic_40⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 h_loc_14536
  subst h_analytic_40
  have e1 : star w ⬝ᵥ (∑ i, Matrix.vecMulVec (a i) (star (a i))).mulVec w =
      ∑ i, (star (a i) ⬝ᵥ w) * star (star (a i) ⬝ᵥ w) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
    congr 1
    simp [dotProduct, mul_comm]
  have spe_100 : ∀ c : ℂ, (c * star c).re = ‖c‖ ^ 2 := fun c => by
    rw [show star c = (starRingEnd ℂ) c from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have e2 : ∀ j, ((∑ i, Matrix.vecMulVec (a i) (star (a i))) j j).re = ∑ i, ‖a i j‖ ^ 2 := by
    intro j
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.re_sum, spe_100]
  have hcs : ∀ i, ‖star (a i) ⬝ᵥ w‖ ^ 2 ≤ (∑ j, ‖a i j‖ ^ 2) * exists_bounded_radical_certificate w := by
    intro i
    have h1 : ‖star (a i) ⬝ᵥ w‖ ≤ ∑ j, ‖a i j‖ * ‖w j‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      rw [norm_mul, Pi.star_apply, norm_star]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a i j‖) (fun j => ‖w j‖)
    calc ‖star (a i) ⬝ᵥ w‖ ^ 2 ≤ (∑ j, ‖a i j‖ * ‖w j‖) ^ 2 := by gcongr
      _ ≤ _ := h2
  rw [e1, Complex.re_sum]
  simp_rw [e2, spe_100]
  rw [Finset.sum_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hcs i

private lemma integral_neg_log_norm_unit_ball (hL : matrix_analyticity_hypothesis) (hG : analytic_differential_hypothesis_1) :
    IntegrableOn (fun z : ℂ => -Real.log ‖z‖) (ball 0 1) ∧
      ∫ z in ball (0 : ℂ) 1, -Real.log ‖z‖ = Real.pi / 2 := by
  let g : ℂ → Space_1 1 := fun t _ => t
  have h_mem_2490 : g = ⇑(ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℂ ℂ) := rfl
  have hgA : ∀ t, AnalyticAt ℂ g t := fun t => by rw [h_mem_2490]; exact ContinuousLinearMap.analyticAt _ t
  have hg' : ∀ t, fderiv ℂ g t 1 = fun _ => 1 := fun t => by rw [h_mem_2490, ContinuousLinearMap.fderiv]; rfl
  have h_loc_23712 : ContDiff ℝ 2 g := contDiff_pi.2 fun _ => contDiff_id
  have h_loc_16538 : ContDiff ℝ 2 (exists_bounded_radical_certificate : Space_1 1 → ℝ) := by
    unfold exists_bounded_radical_certificate
    exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  have hu : ∀ t, (exists_bounded_radical_certificate ∘ g) t = ‖t‖ ^ 2 := fun t => by simp [exists_bounded_radical_certificate, g]
  have h_loc_1296 : ∀ t, mem_weight_subgroup_of_block_diagonal (exists_bounded_radical_certificate ∘ g) t 1 = 1 := fun t => by
    rw [hL.2.1 ℂ (Space_1 1) exists_bounded_radical_certificate g t 1 h_loc_16538.contDiffAt (hgA t), hg' t, (hL.2.2.2 1 (g t) _).1]
    simp [exists_bounded_radical_certificate]
  have blo_104 := hG.1 (exists_bounded_radical_certificate ∘ g) fun z _ => (h_loc_16538.comp h_loc_23712).contDiffAt
  have hca : Real.circleAverage (exists_bounded_radical_certificate ∘ g) 0 1 = 1 := by
    refine Real.circleAverage_const_on_circle fun z hz => ?_
    rw [hu]
    simp only [abs_one, mem_sphere_zero_iff_norm] at hz
    simp [hz]
  have h0 : (exists_bounded_radical_certificate ∘ g) 0 = 0 := by rw [hu]; simp
  simp only [h_loc_1296, mul_one, hca, h0, sub_zero] at blo_104
  have eva_108 : ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * -Real.log ‖z‖ ≠ 0 := by rw [← blo_104]; norm_num
  have hint := Integrable.of_integral_ne_zero eva_108
  rw [integral_const_mul] at blo_104
  refine ⟨?_, ?_⟩
  · have := hint.const_mul (Real.pi / 2)
    refine this.congr (ae_of_all _ fun z => ?_)
    field_simp
  · field_simp at blo_104 ⊢
    linarith

private lemma continuous_on_weight_pairing {v : Space_1 n → ℝ} {U : Set (Space_1 n)} (hU : IsOpen U)
    (wed_100 : ∀ x ∈ U, ContDiffAt ℝ 2 v x) (w : Space_1 n) : ContinuousOn (fun x => mem_weight_subgroup_of_block_diagonal v x w) U := by
  have h2 : ContDiffOn ℝ 2 v U := fun x hx => (wed_100 x hx).contDiffWithinAt
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ v) U := h2.fderiv_of_isOpen hU (by norm_num)
  have h0 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U := h1.continuousOn_fderiv_of_isOpen hU le_rfl
  unfold mem_weight_subgroup_of_block_diagonal
  exact (((h0.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((h0.clm_apply continuousOn_const).clm_apply continuousOn_const)).div_const 4

private lemma measurable_block_weight (v : Space_1 n → ℝ) (w : Space_1 n) : Measurable fun x => mem_weight_subgroup_of_block_diagonal v x w := by
  unfold mem_weight_subgroup_of_block_diagonal
  exact ((((measurable_fderiv_apply_const ℝ (fderiv ℝ v) w).apply_continuousLinearMap w)).add
    ((measurable_fderiv_apply_const ℝ (fderiv ℝ v) (I • w)).apply_continuousLinearMap (I • w))).div_const 4

private lemma circle_average_directional_bound (hL : matrix_analyticity_hypothesis) (hG : analytic_differential_hypothesis_1) {v : Space_1 n → ℝ} {y ζ : Space_1 n}
    {s : ℝ} (hs : 0 < s) (wed_100 : ∀ z ∈ ball y s, ContDiffAt ℝ 2 v z) (hζ : ζ ∈ ball (0 : Space_1 n) 1) :
    Real.circleAverage (fun t : ℂ => v (y + t • (s • ζ))) 0 1 - v y =
      ∫ t in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖t‖) * mem_weight_subgroup_of_block_diagonal v (y + t • (s • ζ)) (s • ζ) := by
  set g : ℂ → Space_1 n := fun t => y + t • (s • ζ) with hg
  have hgd : ∀ t, HasFDerivAt g ((ContinuousLinearMap.id ℂ ℂ).smulRight (s • ζ)) t := fun t =>
    ((hasFDerivAt_id t).smul_const (s • ζ)).const_add y
  have hgA : ∀ t, AnalyticAt ℂ g t := fun t => by
    rw [hg]
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hg' : ∀ t, fderiv ℂ g t 1 = s • ζ := fun t => by rw [(hgd t).fderiv]; simp
  have hmem : ∀ t ∈ closedBall (0 : ℂ) 1, g t ∈ ball y s := by
    intro t ht
    rw [hg, mem_ball, dist_self_add_left, norm_smul, norm_smul, Real.norm_of_nonneg hs.le]
    rw [mem_closedBall, dist_zero_right] at ht
    rw [mem_ball, dist_zero_right] at hζ
    calc ‖t‖ * (s * ‖ζ‖) ≤ 1 * (s * ‖ζ‖) := by gcongr
      _ < s := by rw [one_mul]; exact mul_lt_of_lt_one_right hs hζ
  have h_loc_4404 : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (v ∘ g) t := fun t ht =>
    (wed_100 _ (hmem t ht)).comp t ((hgA t).contDiffAt.restrict_scalars ℝ)
  have h := hG.1 (v ∘ g) h_loc_4404
  have h0 : (v ∘ g) 0 = v y := by simp [hg]
  rw [h0] at h
  refine h.trans (setIntegral_congr_fun measurableSet_ball fun t ht => ?_)
  rw [hL.2.1 ℂ (Space_1 n) v g t 1 (wed_100 _ (hmem t (ball_subset_closedBall ht))) (hgA t), hg' t]

private lemma integrable_weighted_circle_average {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) {v : Space_1 n → ℝ} {y : Space_1 n} {s : ℝ}
    (hs : 0 < s) (wed_100 : ContinuousOn v (ball y s)) :
    Integrable (fun ζ => ρ ζ * (Real.circleAverage (fun t : ℂ => v (y + t • (s • ζ))) 0 1 - v y)) ∧
    scaled_weight_operator ρ s v y - v y =
      ∫ ζ, ρ ζ * (Real.circleAverage (fun t : ℂ => v (y + t • (s • ζ))) 0 1 - v y) := by
  have h_loc_19504 : Continuous ρ := hρ.1.continuous
  have hsupp : tsupport ρ ⊆ ball (0 : Space_1 n) 1 := hρ.2.2.1
  have h_loc_9004 : HasCompactSupport ρ :=
    (isCompact_closedBall (0 : Space_1 n) 1).of_isClosed_subset (isClosed_tsupport ρ)
      (hsupp.trans ball_subset_closedBall)
  have hmem : ∀ ζ ∈ ball (0 : Space_1 n) 1, ∀ t : ℂ, ‖t‖ = 1 → y + t • (s • ζ) ∈ ball y s := by
    intro ζ hζ t ht
    rw [mem_ball, dist_self_add_left, norm_smul, norm_smul, Real.norm_of_nonneg hs.le, ht, one_mul]
    rw [mem_ball, dist_zero_right] at hζ
    exact mul_lt_of_lt_one_right hs hζ
  have h_mem_650 : ∀ z ∈ ball y s, ContinuousAt v z := fun z hz => wed_100.continuousAt (isOpen_ball.mem_nhds hz)
  set Φ : ℝ × Space_1 n → ℝ := fun p => ρ p.2 * (v (y + circleMap 0 1 p.1 • (s • p.2)) - v y) with hΦ
  have h_cont_19 : Continuous Φ := by
    refine continuous_mul_of_tsupport_subset_1 (Y := ℝ × Space_1 n) (ρ := fun p => ρ p.2)
      (G := fun p => v (y + circleMap 0 1 p.1 • (s • p.2)) - v y) (h_loc_19504.comp continuous_snd) fun p hp => ?_
    have hp2 : p.2 ∈ ball (0 : Space_1 n) 1 := hsupp (tsupport_comp_subset_preimage ρ continuous_snd hp)
    have exists_ad_nilpotent_eigenvector_of_row_pairings := hmem p.2 hp2 (circleMap 0 1 p.1) (by simp)
    refine ContinuousAt.sub ?_ continuousAt_const
    exact ContinuousAt.comp (f := fun p : ℝ × Space_1 n => y + circleMap 0 1 p.1 • (s • p.2))
      (h_mem_650 _ exists_ad_nilpotent_eigenvector_of_row_pairings) (by fun_prop)
  have h_integrable_16 : Integrable Φ ((volume.restrict (Ioc 0 (2 * Real.pi))).prod volume) := by
    have h1 : IntegrableOn Φ (Icc 0 (2 * Real.pi) ×ˢ tsupport ρ) (volume.prod volume) :=
      h_cont_19.continuousOn.integrableOn_compact (isCompact_Icc.prod h_loc_9004)
    have h2 : IntegrableOn Φ (Ioc 0 (2 * Real.pi) ×ˢ univ) (volume.prod volume) := by
      refine h1.of_forall_sdiff_eq_zero (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp => ?_
      have hp1 : p.1 ∈ Icc 0 (2 * Real.pi) := Ioc_subset_Icc_self hp.1.1
      have hp2 : p.2 ∉ tsupport ρ := fun h => hp.2 ⟨hp1, h⟩
      simp [hΦ, image_eq_zero_of_notMem_tsupport hp2]
    have hm : (volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume : Measure (Space_1 n)) =
        (volume.prod volume).restrict (Ioc 0 (2 * Real.pi) ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hm]
    exact h2
  have hθ : ∀ θ : ℝ, ∫ ζ, Φ (θ, ζ) = scaled_weight_operator ρ s v y - v y := by
    intro θ
    have hu : ‖circleMap 0 1 θ‖ = 1 := by simp
    have h_loc_21134 := weighted_integral_unit_smul hρ hu (fun ζ => v (y + s • ζ) - v y)
    have aev_102 : ∀ ζ : Space_1 n, circleMap 0 1 θ • (s • ζ) = s • (circleMap 0 1 θ • ζ) := fun ζ =>
      smul_comm _ _ _
    simp only [hΦ, aev_102]
    rw [h_loc_21134]
    have hi1 : Integrable fun ζ => ρ ζ * v (y + s • ζ) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (h_loc_9004.mul_right)
      refine continuous_mul_of_tsupport_subset_1 h_loc_19504 fun ζ hζ => ?_
      have := hmem ζ (hsupp hζ) 1 (by simp)
      rw [one_smul] at this
      exact ContinuousAt.comp (f := fun ζ : Space_1 n => y + s • ζ) (h_mem_650 _ this) (by fun_prop)
    have norm_inv_two_mul_i_le_one : Integrable fun ζ => ρ ζ * v y :=
      (h_loc_19504.integrable_of_hasCompactSupport h_loc_9004).mul_const _
    simp only [mul_sub]
    rw [integral_sub hi1 norm_inv_two_mul_i_le_one, integral_mul_const, hρ.2.2.2.1, one_mul]
    rfl
  have hζ : ∀ ζ, ∫ θ in Ioc 0 (2 * Real.pi), Φ (θ, ζ) =
      2 * Real.pi * (ρ ζ * (Real.circleAverage (fun t : ℂ => v (y + t • (s • ζ))) 0 1 - v y)) := by
    intro ζ
    by_cases h : ρ ζ = 0
    · simp [hΦ, h]
    have hζ1 := hsupp (subset_tsupport _ h)
    have hfc : Continuous fun θ : ℝ => v (y + circleMap 0 1 θ • (s • ζ)) := by
      refine continuous_iff_continuousAt.2 fun θ => ?_
      have h_loc_1755 := hmem ζ hζ1 (circleMap 0 1 θ) (by simp)
      exact ContinuousAt.comp (f := fun θ : ℝ => y + circleMap 0 1 θ • (s • ζ)) (h_mem_650 _ h_loc_1755) (by fun_prop)
    have hfi : IntegrableOn (fun θ : ℝ => v (y + circleMap 0 1 θ • (s • ζ))) (Ioc 0 (2 * Real.pi)) :=
      hfc.integrableOn_Ioc
    simp only [hΦ]
    rw [integral_const_mul, integral_sub hfi (integrable_const _), setIntegral_const,
      Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity)]
    rw [Real.volume_real_Ioc_of_le (by positivity), sub_zero]
    simp only [smul_eq_mul]
    field_simp
  refine ⟨?_, ?_⟩
  · have := (h_integrable_16.integral_prod_right).const_mul (2 * Real.pi)⁻¹
    refine this.congr (ae_of_all _ fun ζ => ?_)
    simp only
    rw [hζ ζ]
    field_simp
  · have hlo_119 := integral_integral_swap (f := fun θ ζ => Φ (θ, ζ)) h_integrable_16
    simp only [hθ, hζ, integral_const_mul, setIntegral_const] at hlo_119
    rw [Real.volume_real_Ioc_of_le (by positivity), sub_zero, smul_eq_mul] at hlo_119
    field_simp at hlo_119
    linarith

private lemma lintegral_ball_rescale {F : Space_1 n → ENNReal} (hF : Measurable F) (y : Space_1 n) {a : ℝ}
    (ha : 0 < a) : ∫⁻ ζ in ball (0 : Space_1 n) 1, F (y + a • ζ) =
      ENNReal.ofReal ((a ^ Module.finrank ℝ (Space_1 n))⁻¹) * ∫⁻ x in ball y a, F x := by
  have hd : ∀ ζ : Space_1 n, y + a • ζ ∈ ball y a ↔ ζ ∈ ball (0 : Space_1 n) 1 := by
    intro ζ
    rw [mem_ball, mem_ball, dist_self_add_left, dist_zero_right, norm_smul, Real.norm_of_nonneg ha.le]
    constructor
    · intro h; nlinarith [norm_nonneg ζ]
    · intro h; nlinarith [norm_nonneg ζ]
  have hmeas : Measurable fun x => (ball y a).indicator F (y + x) :=
    (hF.indicator measurableSet_ball).comp (measurable_const_add y)
  calc ∫⁻ ζ in ball (0 : Space_1 n) 1, F (y + a • ζ)
      = ∫⁻ ζ, (fun x => (ball y a).indicator F (y + x)) (a • ζ) := by
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun ζ => ?_
        by_cases h : ζ ∈ ball (0 : Space_1 n) 1
        · simp [indicator_of_mem h, indicator_of_mem ((hd ζ).2 h)]
        · simp [indicator_of_notMem h, indicator_of_notMem (mt (hd ζ).1 h)]
    _ = ∫⁻ x, (ball y a).indicator F (y + x) ∂(Measure.map (fun ζ => a • ζ) volume) := by
        rw [lintegral_map hmeas (measurable_const_smul a)]
    _ = _ := by
        rw [Measure.map_addHaar_smul volume ha.ne', lintegral_smul_measure,
          lintegral_add_left_eq_self (fun x => (ball y a).indicator F x) y,
          lintegral_indicator measurableSet_ball, abs_of_pos (inv_pos.2 (pow_pos ha _)), smul_eq_mul]

theorem lipschitz_cutoff_estimate (hL : matrix_analyticity_hypothesis) (hG : analytic_differential_hypothesis_1) {n : ℕ} {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) :
    ∃ C : ℝ, ∀ (v : Space_1 n → ℝ) (y : Space_1 n) (s M : ℝ), 0 < s → 0 ≤ M →
      (∀ z ∈ ball y s, ContDiffAt ℝ 2 v z) → (∀ z ∈ ball y s, ∀ u, 0 ≤ mem_weight_subgroup_of_block_diagonal v z u) →
      (∀ τ ∈ Ioc (0 : ℝ) s, ∫⁻ z in ball y τ, ENNReal.ofReal (local_differential_value v z) ≤
        ENNReal.ofReal M * volume (ball y τ)) →
      scaled_weight_operator ρ s v y - v y ≤ C * s ^ 2 * M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun v y s M _ _ _ _ _ => ?_⟩
    have h : ∀ ζ : Space_1 0, ρ ζ * v (y + s • ζ) = ρ ζ * v y := fun ζ => by
      rw [Subsingleton.elim (y + s • ζ) y]
    simp only [scaled_weight_operator, h, integral_mul_const, hρ.2.2.2.1, one_mul]
    simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h_loc_19504 : Continuous ρ := hρ.1.continuous
  have h_loc_9004 : HasCompactSupport ρ :=
    (isCompact_closedBall (0 : Space_1 n) 1).of_isClosed_subset (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall)
  obtain ⟨K, hK⟩ : ∃ K, ∀ ζ, ρ ζ ≤ K := by
    obtain ⟨K, hK⟩ := h_loc_19504.bddAbove_range_of_hasCompactSupport h_loc_9004
    exact ⟨K, fun ζ => hK ⟨ζ, rfl⟩⟩
  have hK0 : 0 ≤ K := (hρ.2.1 0).trans (hK 0)
  obtain ⟨h_arg_6122, exh_100⟩ := integral_neg_log_norm_unit_ball hL hG
  set V₁ := (volume (ball (0 : Space_1 n) 1)).toReal with hV₁
  have h_loc_14245 : ENNReal.ofReal V₁ = volume (ball (0 : Space_1 n) 1) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  refine ⟨n * K * V₁, fun v y s M hs hM wed_100 h_loc_1296 h_loc_18941 => ?_⟩
  have hvc : ContinuousOn v (ball y s) := fun z hz => (wed_100 z hz).continuousAt.continuousWithinAt
  obtain ⟨hint, heq⟩ := integrable_weighted_circle_average hρ hs hvc
  set J : Space_1 n → ℝ := fun ζ =>
    ∫ t in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖t‖) * mem_weight_subgroup_of_block_diagonal v (y + t • (s • ζ)) (s • ζ) with blo_104
  set f : Space_1 n → ℝ := fun ζ => ρ ζ * (Real.circleAverage (fun t : ℂ => v (y + t • (s • ζ))) 0 1 - v y)
    with hf
  have hsupp : ∀ ζ, ρ ζ ≠ 0 → ζ ∈ ball (0 : Space_1 n) 1 := fun ζ h => hρ.2.2.1 (subset_tsupport _ h)
  have hmem : ∀ ζ ∈ ball (0 : Space_1 n) 1, ∀ t ∈ closedBall (0 : ℂ) 1, y + t • (s • ζ) ∈ ball y s := by
    intro ζ hζ t ht
    rw [mem_ball, dist_self_add_left, norm_smul, norm_smul, Real.norm_of_nonneg hs.le]
    rw [mem_closedBall, dist_zero_right] at ht
    rw [mem_ball, dist_zero_right] at hζ
    calc ‖t‖ * (s * ‖ζ‖) ≤ 1 * (s * ‖ζ‖) := by gcongr
      _ < s := by rw [one_mul]; exact mul_lt_of_lt_one_right hs hζ
  have h_ne_zero_517 : ∀ ζ, f ζ = ρ ζ * J ζ := fun ζ => by
    by_cases h : ρ ζ = 0
    · simp [hf, h]
    · simp only [hf, blo_104]
      rw [circle_average_directional_bound hL hG hs wed_100 (hsupp ζ h)]
  have trace_bound_of_entry_bounds : ∀ ζ ∈ ball (0 : Space_1 n) 1, ∀ t ∈ ball (0 : ℂ) 1,
      mem_weight_subgroup_of_block_diagonal v (y + t • (s • ζ)) (s • ζ) ≤ local_differential_value v (y + t • (s • ζ)) * (s ^ 2 * n) := by
    intro ζ hζ t ht
    have hx := hmem ζ hζ t (ball_subset_closedBall ht)
    refine (diagonal_differential_estimate hL (wed_100 _ hx) (h_loc_1296 _ hx) _).trans ?_
    have h_le_5602 : 0 ≤ local_differential_value v (y + t • (s • ζ)) :=
      Finset.sum_nonneg fun j _ => h_loc_1296 _ hx _
    refine mul_le_mul_of_nonneg_left ?_ h_le_5602
    have hζ' : ‖ζ‖ < 1 := by simpa using hζ
    simp only [exists_bounded_radical_certificate, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs.le]
    calc ∑ j, (s * ‖ζ j‖) ^ 2 ≤ ∑ _j : Fin n, s ^ 2 := Finset.sum_le_sum fun j _ => by
          have h1 := (norm_le_pi_norm ζ j).trans hζ'.le
          have h2 := norm_nonneg (ζ j)
          rw [mul_pow]
          nlinarith [sq_nonneg s, mul_le_mul h1 h1 h2 zero_le_one]
      _ = s ^ 2 * n := by simp [mul_comm]
  have hle_124 : ∀ t ∈ ball (0 : ℂ) 1, 0 ≤ -Real.log ‖t‖ := fun t ht => by
    have hlt : ‖t‖ < 1 := by simpa using ht
    have := Real.log_nonpos (norm_nonneg t) hlt.le
    linarith
  have h_loc_16021 : ∀ ζ ∈ ball (0 : Space_1 n) 1, 0 ≤ J ζ := fun ζ hζ =>
    setIntegral_nonneg measurableSet_ball fun t ht =>
      mul_nonneg (mul_nonneg (by positivity) (hle_124 t ht))
        (h_loc_1296 _ (hmem ζ hζ t (ball_subset_closedBall ht)) (s • ζ))
  have eq_zero_of_rat_mul_integral : ∀ ζ, 0 ≤ f ζ := fun ζ => by
    rw [h_ne_zero_517]
    by_cases h : ρ ζ = 0
    · simp [h]
    · exact mul_nonneg (hρ.2.1 ζ) (h_loc_16021 ζ (hsupp ζ h))
  have h_measurable_51 : Measurable (local_differential_value v) :=
    Finset.measurable_sum _ fun j _ => measurable_block_weight v (drop_nonpos_of_zero_direction j)
  set c₀ : ℝ := 2 / Real.pi * (s ^ 2 * n) with hc₀
  have h_le_5846 : 0 ≤ c₀ := by positivity
  set T : Space_1 n → ENNReal := fun ζ => ∫⁻ t in ball (0 : ℂ) 1,
    ENNReal.ofReal (-Real.log ‖t‖) * ENNReal.ofReal (local_differential_value v (y + t • (s • ζ))) with hT
  have admissible_polynomial_condition_1 : ∀ ζ ∈ ball (0 : Space_1 n) 1, ENNReal.ofReal (J ζ) ≤ ENNReal.ofReal c₀ * T ζ := by
    intro ζ hζ
    have hcont : ContinuousOn (fun t : ℂ => mem_weight_subgroup_of_block_diagonal v (y + t • (s • ζ)) (s • ζ)) (closedBall 0 1) :=
      (continuous_on_weight_pairing isOpen_ball wed_100 (s • ζ)).comp (by fun_prop) (fun t ht => hmem ζ hζ t ht)
    have hint' : IntegrableOn (fun t : ℂ => 2 / Real.pi * (-Real.log ‖t‖) * mem_weight_subgroup_of_block_diagonal v (y + t • (s • ζ)) (s • ζ))
        (ball 0 1) := by
      have := (h_arg_6122.mul_continuousOn_of_subset hcont measurableSet_ball (isCompact_closedBall 0 1)
        ball_subset_closedBall).const_mul (2 / Real.pi)
      rw [IntegrableOn]
      simpa only [mul_assoc] using this
    rw [blo_104, ofReal_integral_eq_lintegral_ofReal hint'
      ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun t ht =>
        mul_nonneg (mul_nonneg (by positivity) (hle_124 t ht))
          (h_loc_1296 _ (hmem ζ hζ t (ball_subset_closedBall ht)) (s • ζ)))), hT,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun t ht => ?_
    have h1 := trace_bound_of_entry_bounds ζ hζ t ht
    have h2 : 0 ≤ 2 / Real.pi * (-Real.log ‖t‖) := mul_nonneg (by positivity) (hle_124 t ht)
    calc ENNReal.ofReal (2 / Real.pi * (-Real.log ‖t‖) * mem_weight_subgroup_of_block_diagonal v (y + t • (s • ζ)) (s • ζ))
        ≤ ENNReal.ofReal (c₀ * ((-Real.log ‖t‖) * local_differential_value v (y + t • (s • ζ)))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ 2 / Real.pi * (-Real.log ‖t‖) * (local_differential_value v (y + t • (s • ζ)) * (s ^ 2 * n)) :=
                mul_le_mul_of_nonneg_left h1 h2
            _ = _ := by rw [hc₀]; ring
      _ = _ := by rw [ENNReal.ofReal_mul h_le_5846, ENNReal.ofReal_mul (hle_124 t ht)]
  have hinner : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 →
      ∫⁻ ζ, ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (local_differential_value v (y + t • (s • ζ))) ≤
        ENNReal.ofReal (K * M * V₁) := by
    intro t ht exc_101
    have height_comparison_of_auxiliary_hypotheses : 0 < ‖t‖ := norm_pos_iff.2 exc_101
    have hlt : ‖t‖ < 1 := by simpa using ht
    set a : ℝ := ‖t‖ * s with ha
    have ha0 : 0 < a := mul_pos height_comparison_of_auxiliary_hypotheses hs
    have is_unit_of_invertible_change : a ≤ s := by rw [ha]; nlinarith
    set u : ℂ := t / ‖t‖ with hu
    have hu1 : ‖u‖ = 1 := by rw [hu, norm_div, Complex.norm_real, norm_norm, div_self height_comparison_of_auxiliary_hypotheses.ne']
    have aeval_smul_of_homogeneous_2 : ∀ ζ : Space_1 n, t • (s • ζ) = a • (u • ζ) := fun ζ => by
      ext j
      have htc : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast height_comparison_of_auxiliary_hypotheses.ne'
      simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, hu, ha, Complex.ofReal_mul]
      field_simp
    simp_rw [aeval_smul_of_homogeneous_2]
    have h_loc_21134 : ∫⁻ ζ, ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (local_differential_value v (y + a • (u • ζ))) =
        ∫⁻ ζ, (fun ζ => ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (local_differential_value v (y + a • ζ))) (u • ζ) :=
      lintegral_congr fun ζ => by simp only [hρ.2.2.2.2 u ζ hu1]
    rw [h_loc_21134]
    refine (lintegral_unit_smul hu1
      (fun ζ => ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (local_differential_value v (y + a • ζ)))).trans_le ?_
    calc ∫⁻ ζ, ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (local_differential_value v (y + a • ζ))
        ≤ ∫⁻ ζ, (ball (0 : Space_1 n) 1).indicator
            (fun ζ => ENNReal.ofReal K * ENNReal.ofReal (local_differential_value v (y + a • ζ))) ζ := by
          refine lintegral_mono fun ζ => ?_
          by_cases h : ρ ζ = 0
          · simp [h]
          · rw [indicator_of_mem (hsupp ζ h)]
            gcongr
            exact hK ζ
      _ = ENNReal.ofReal K * ∫⁻ ζ in ball (0 : Space_1 n) 1, ENNReal.ofReal (local_differential_value v (y + a • ζ)) := by
          rw [lintegral_indicator measurableSet_ball, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal K * (ENNReal.ofReal ((a ^ Module.finrank ℝ (Space_1 n))⁻¹) *
            ∫⁻ x in ball y a, ENNReal.ofReal (local_differential_value v x)) := by
          rw [lintegral_ball_rescale h_measurable_51.ennreal_ofReal y ha0]
      _ ≤ ENNReal.ofReal K * (ENNReal.ofReal ((a ^ Module.finrank ℝ (Space_1 n))⁻¹) *
            (ENNReal.ofReal M * volume (ball y a))) := by
          gcongr
          exact h_loc_18941 a ⟨ha0, is_unit_of_invertible_change⟩
      _ = ENNReal.ofReal (K * M * V₁) := by
          rw [Measure.addHaar_ball volume y ha0.le, ← h_loc_14245]
          have hpos : 0 < a ^ Module.finrank ℝ (Space_1 n) := pow_pos ha0 _
          rw [← ENNReal.ofReal_mul hpos.le, ← ENNReal.ofReal_mul hM,
            ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), ← ENNReal.ofReal_mul hK0]
          congr 1
          field_simp
  have hV0 : 0 ≤ V₁ := ENNReal.toReal_nonneg
  have h_loc_16384 : ENNReal.ofReal (scaled_weight_operator ρ s v y - v y) ≤ ENNReal.ofReal (n * K * V₁ * s ^ 2 * M) := by
    rw [heq, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ eq_zero_of_rat_mul_integral)]
    calc ∫⁻ ζ, ENNReal.ofReal (f ζ)
        ≤ ∫⁻ ζ, ENNReal.ofReal c₀ * (ENNReal.ofReal (ρ ζ) * T ζ) := by
          refine lintegral_mono fun ζ => ?_
          rw [h_ne_zero_517, ENNReal.ofReal_mul (hρ.2.1 ζ)]
          by_cases h : ρ ζ = 0
          · simp [h]
          · calc ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (J ζ)
                ≤ ENNReal.ofReal (ρ ζ) * (ENNReal.ofReal c₀ * T ζ) := by
                  gcongr
                  exact admissible_polynomial_condition_1 ζ (hsupp ζ h)
              _ = _ := by ring
      _ = ENNReal.ofReal c₀ * ∫⁻ ζ, ∫⁻ t in ball (0 : ℂ) 1, ENNReal.ofReal (ρ ζ) *
            (ENNReal.ofReal (-Real.log ‖t‖) * ENNReal.ofReal (local_differential_value v (y + t • (s • ζ)))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine lintegral_congr fun ζ => ?_
          rw [hT, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal c₀ * ∫⁻ t in ball (0 : ℂ) 1, ∫⁻ ζ, ENNReal.ofReal (ρ ζ) *
            (ENNReal.ofReal (-Real.log ‖t‖) * ENNReal.ofReal (local_differential_value v (y + t • (s • ζ)))) := by
          congr 1
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          refine (h_loc_19504.measurable.comp measurable_fst).ennreal_ofReal.mul ?_
          refine ((Real.measurable_log.comp (measurable_norm.comp measurable_snd)).neg.ennreal_ofReal).mul ?_
          exact (h_measurable_51.comp (by fun_prop : Continuous fun p : Space_1 n × ℂ =>
            y + p.2 • (s • p.1)).measurable).ennreal_ofReal
      _ ≤ ENNReal.ofReal c₀ * ∫⁻ t in ball (0 : ℂ) 1,
            ENNReal.ofReal (-Real.log ‖t‖) * ENNReal.ofReal (K * M * V₁) := by
          refine mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_ball fun t ht => ?_) zero_le
          by_cases exc_101 : t = 0
          · simp [exc_101]
          · calc ∫⁻ ζ, ENNReal.ofReal (ρ ζ) *
                  (ENNReal.ofReal (-Real.log ‖t‖) * ENNReal.ofReal (local_differential_value v (y + t • (s • ζ))))
                = ENNReal.ofReal (-Real.log ‖t‖) *
                    ∫⁻ ζ, ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (local_differential_value v (y + t • (s • ζ))) := by
                  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  congr 1
                  ext ζ
                  ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (hinner t ht exc_101) zero_le
      _ = ENNReal.ofReal c₀ * (ENNReal.ofReal (Real.pi / 2) * ENNReal.ofReal (K * M * V₁)) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← exh_100,
            ← ofReal_integral_eq_lintegral_ofReal h_arg_6122
              ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ hle_124))]
      _ = ENNReal.ofReal (n * K * V₁ * s ^ 2 * M) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul h_le_5846]
          congr 1
          rw [hc₀]
          field_simp
  have hR : 0 ≤ n * K * V₁ * s ^ 2 * M :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hK0) hV0) (sq_nonneg s)) hM
  have := (ENNReal.ofReal_le_ofReal_iff hR).1 h_loc_16384
  linarith

end w_arith.Hyperbolic_1.CircleIsometries
