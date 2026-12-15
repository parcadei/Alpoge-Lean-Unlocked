import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.NormDotProductLe_M86249

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1

variable {N n : ℕ}

namespace DifferentiableContinuity_2

private lemma continuous_complex_coordinate_function : Continuous (exists_bounded_radical_certificate : Space_1 N → ℝ) := by
  unfold exists_bounded_radical_certificate; fun_prop

private lemma hyperbolic_bound_nonneg (v : Space_1 N) : 0 ≤ exists_bounded_radical_certificate v := by
  unfold exists_bounded_radical_certificate; positivity

private lemma gauge_pos_of_ne_zero {v : Space_1 N} (wed_100 : v ≠ 0) : 0 < exists_bounded_radical_certificate v := by
  unfold exists_bounded_radical_certificate
  obtain ⟨i, hi⟩ := Function.ne_iff.mp wed_100
  have hi' : 0 < ‖v i‖ ^ 2 := pow_pos (norm_pos_iff.mpr hi) 2
  exact lt_of_lt_of_le hi' (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
    (Finset.mem_univ i))

private lemma continuous_fiber_integral_sum (y : Space_1 N) : Continuous (measurable_fiber_integral_sum y) := by
  unfold measurable_fiber_integral_sum exists_bounded_radical_certificate dotProduct; fun_prop

private lemma mul_mul_le_abs_mul_mul {b e c s : ℝ} (he : 0 ≤ e) (normalized_weight_parameter_eq : e ≤ c) (hs : 0 ≤ s) :
    b * e * s ≤ |b| * c * s := by
  apply mul_le_mul_of_nonneg_right _ hs
  exact (mul_le_mul_of_nonneg_right (le_abs_self b) he).trans (mul_le_mul_of_nonneg_left normalized_weight_parameter_eq (abs_nonneg b))

theorem bounded_lattice_sequence_at_origin (hG : PrimeFamilyEstimates) (hF : DifferentialExactnessHypotheses) (hD : curve_bound_dilation_estimate)
    (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (hφ : field_point_condition φ) (x : Space_1 N) (ε L : ℝ) (hε : 0 < ε)
    (X : ℕ → ℂ → Space_1 N) (hX : ∀ k, C.BoundedAdjointLattice x (X k)) (h_loc_24386 : ∀ k, X k 0 = x) (h_loc_24591 : ∀ k, lattice_weight_sum (X k) ≤ L)
    (Y : ℂ → Space_1 N) (hY : DifferentiableOn ℂ Y (ball 0 1)) (h_mem_2190 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.homogeneous_system_of_integral_extension)
    (hconv : TendstoLocallyUniformlyOn X Y atTop (ball 0 1)) :
    C.BoundedAdjointLattice x Y ∧ ∀ θ > 0, ∃ᶠ k in atTop, C.local_exponent_sum_sub_correction δ φ ε (X k) ≤ C.local_exponent_sum_sub_correction δ φ ε Y + θ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h_mem_1673 : ∀ k, DifferentiableOn ℂ (X k) (ball 0 1) := fun k => (hX k).1.1
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => X k z) atTop (𝓝 (Y z)) := fun z hz => hconv.tendsto_at hz
  have hderiv : TendstoLocallyUniformlyOn (deriv ∘ X) (deriv Y) atTop (ball 0 1) :=
    hconv.deriv (Eventually.of_forall h_mem_1673) isOpen_ball
  have h_mem_1749 : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => deriv (X k) z) atTop (𝓝 (deriv Y z)) :=
    fun z hz => hderiv.tendsto_at hz
  have h_mem_1528 : Y 0 = x := by
    have h := exists_ad_nilpotent_eigenvector_of_row_pairings 0 h0
    simp only [h_loc_24386] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  set f : ℕ → ℂ → ℝ := fun k z => exists_bounded_radical_certificate (deriv (X k) z) / exists_bounded_radical_certificate (X k z) with hf
  set g : ℂ → ℝ := fun z => exists_bounded_radical_certificate (deriv Y z) / exists_bounded_radical_certificate (Y z) with hg
  have hfg : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => f k z) atTop (𝓝 (g z)) := by
    intro z hz
    exact ((continuous_complex_coordinate_function.tendsto _).comp (h_mem_1749 z hz)).div ((continuous_complex_coordinate_function.tendsto _).comp (exists_ad_nilpotent_eigenvector_of_row_pairings z hz))
      (gauge_pos_of_ne_zero (h_mem_2190 z hz).1).ne'
  have h_le_12 : ∀ k z, 0 ≤ f k z := fun k z => div_nonneg (hyperbolic_bound_nonneg _) (hyperbolic_bound_nonneg _)
  have h_le_1650 : ∀ z, 0 ≤ g z := fun z => div_nonneg (hyperbolic_bound_nonneg _) (hyperbolic_bound_nonneg _)
  set μ := volume.restrict (ball (0 : ℂ) 1) with hμ
  have hfi : ∀ k, Integrable (f k) μ := fun k => (hX k).2.2
  have hae : ∀ᵐ z ∂μ, z ∈ ball (0 : ℂ) 1 := ae_restrict_mem measurableSet_ball
  have hgm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hfi k).aestronglyMeasurable)
      (hae.mono fun z hz => hfg z hz)
  have h_loc_24751 : ∀ k, ∫⁻ z, ENNReal.ofReal (f k z) ∂μ = ENNReal.ofReal (lattice_weight_sum (X k)) := fun k =>
    (ofReal_integral_eq_lintegral_ofReal (hfi k) (Eventually.of_forall (h_le_12 k))).symm
  have h_le_5128 : ∫⁻ z, ENNReal.ofReal (g z) ∂μ ≤ liminf (fun k => ENNReal.ofReal (lattice_weight_sum (X k))) atTop := by
    calc ∫⁻ z, ENNReal.ofReal (g z) ∂μ = ∫⁻ z, liminf (fun k => ENNReal.ofReal (f k z)) atTop ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [hae] with z hz
          exact (((ENNReal.continuous_ofReal.tendsto _).comp (hfg z hz)).liminf_eq).symm
      _ ≤ liminf (fun k => ∫⁻ z, ENNReal.ofReal (f k z) ∂μ) atTop :=
          lintegral_liminf_le' (fun k => (hfi k).aemeasurable.ennreal_ofReal)
      _ = liminf (fun k => ENNReal.ofReal (lattice_weight_sum (X k))) atTop := by simp_rw [h_loc_24751]
  have h_loc_6962 : liminf (fun k => ENNReal.ofReal (lattice_weight_sum (X k))) atTop ≤ ENNReal.ofReal L :=
    liminf_le_of_frequently_le' (Frequently.of_forall fun k => ENNReal.ofReal_le_ofReal (h_loc_24591 k))
  have hgi : Integrable g μ := by
    refine ⟨hgm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h_le_1650)]
    exact (h_le_5128.trans h_loc_6962).trans_lt ENNReal.ofReal_lt_top
  have h_loc_10470 : C.BoundedAdjointLattice x Y := ⟨⟨hY, h_mem_2190⟩, ⟨1, by rw [one_smul, h_mem_1528]⟩, hgi⟩
  have h_loc_17103 : ENNReal.ofReal (lattice_weight_sum Y) = ∫⁻ z, ENNReal.ofReal (g z) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall h_le_1650)
  have h_le_4520 : ∀ k, 0 ≤ lattice_weight_sum (X k) := fun k => integral_nonneg (h_le_12 k)
  have h_le_5172 : 0 ≤ lattice_weight_sum Y := integral_nonneg h_le_1650
  have h_le_4240 : ∀ t > 0, ∀ᶠ k in atTop, lattice_weight_sum Y - t ≤ lattice_weight_sum (X k) := by
    intro t ht
    by_cases hpos : lattice_weight_sum Y - t ≤ 0
    · exact Eventually.of_forall fun k => hpos.trans (h_le_4520 k)
    · replace hpos := not_le.mp hpos
      have hlt : ENNReal.ofReal (lattice_weight_sum Y - t) < liminf (fun k => ENNReal.ofReal (lattice_weight_sum (X k))) atTop := by
        calc ENNReal.ofReal (lattice_weight_sum Y - t) < ENNReal.ofReal (lattice_weight_sum Y) :=
              (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
          _ ≤ _ := h_loc_17103 ▸ h_le_5128
      filter_upwards [eventually_lt_of_lt_liminf hlt] with k hk
      exact ((ENNReal.ofReal_lt_ofReal_iff' ).1 hk).1.le
  have h_loc_1193 : Tendsto (fun k => measurable_fiber_integral_sum (X k 0) (deriv (X k) 0)) atTop (𝓝 (measurable_fiber_integral_sum (Y 0) (deriv Y 0))) := by
    simp only [h_loc_24386, h_mem_1528]
    exact ((continuous_fiber_integral_sum x).tendsto _).comp (h_mem_1749 0 h0)
  obtain ⟨b, hb⟩ := hD N n C δ φ hφ
  have h_le_298 : ∀ t > 0, ∀ᶠ k in atTop, C.complex_curve_bound δ φ Y ≤ C.complex_curve_bound δ φ (X k) + t := by
    intro t ht
    set K := |b| * (|L| + lattice_weight_sum Y) with hK
    have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg b) (add_nonneg (abs_nonneg L) h_le_5172)
    set s := t / (4 * (K + 1)) with hs
    have hs0 : 0 < s := by positivity
    have hKs : K * s ≤ t / 4 := by
      rw [hs, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    set r := Real.exp (-s) with hr
    have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, by rw [Real.exp_lt_one_iff]; linarith⟩
    have h_loc_10641 : -Real.log r = s := by rw [hr, Real.log_exp, neg_neg]
    have hlim := AnalyticMapContinuity.growth_of_locally_uniform_limit hF C δ φ hφ X Y (fun k => (hX k).1)
      ⟨hY, h_mem_2190⟩ hconv r hr1
    have exi_115 := hlim.eventually (Ioi_mem_nhds (by linarith : C.complex_curve_bound δ φ (fun z => Y (r * z)) - t / 4 <
      C.complex_curve_bound δ φ (fun z => Y (r * z))))
    filter_upwards [exi_115] with k hk
    have h_loc_2453 := abs_le.mp (hb x Y h_loc_10470 r hr1).2.2
    have h_loc_1268 := abs_le.mp (hb x (X k) (hX k) r hr1).2.2
    rw [h_loc_10641] at h_loc_2453 h_loc_1268
    have h1 : b * lattice_weight_sum Y * s ≤ |b| * lattice_weight_sum Y * s := mul_mul_le_abs_mul_mul h_le_5172 le_rfl hs0.le
    have h2 : b * lattice_weight_sum (X k) * s ≤ |b| * |L| * s := mul_mul_le_abs_mul_mul (h_le_4520 k) ((h_loc_24591 k).trans (le_abs_self L)) hs0.le
    have h3 : K * s = |b| * |L| * s + |b| * lattice_weight_sum Y * s := by rw [hK]; ring
    linarith [h_loc_2453.1, h_loc_2453.2, h_loc_1268.1, h_loc_1268.2]
  refine ⟨h_loc_10470, fun θ hθ => ?_⟩
  have h1 := h_loc_1193.eventually (Iio_mem_nhds (by linarith : measurable_fiber_integral_sum (Y 0) (deriv Y 0) <
    measurable_fiber_integral_sum (Y 0) (deriv Y 0) + θ / 3))
  have h2 := h_le_298 (θ / 3) (by positivity)
  have h3 := h_le_4240 (θ / (3 * ε)) (by positivity)
  refine Eventually.frequently ?_
  filter_upwards [h1, h2, h3] with k val_151 valuation_condition_of_analytic_hypotheses prime_measure_eq_4
  have h4 : ε * (lattice_weight_sum Y - θ / (3 * ε)) ≤ ε * lattice_weight_sum (X k) := mul_le_mul_of_nonneg_left prime_measure_eq_4 hε.le
  have h5 : ε * (θ / (3 * ε)) = θ / 3 := by field_simp
  rw [mul_sub, h5] at h4
  unfold ConeMatrixWitness.local_exponent_sum_sub_correction
  linarith

end DifferentiableContinuity_2

end w_arith.Hyperbolic_1
