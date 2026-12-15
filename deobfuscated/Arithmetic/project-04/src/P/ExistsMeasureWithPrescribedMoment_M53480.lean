import P.ExistsLocalEvaluationCharts_M18942

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.ContinuousMeasureBounds
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n}

theorem measurable_tsum_over_fiber (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_condition) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {g : X → ℝ≥0∞} (hg : Measurable (U.Ω.domRestrict g)) : Measurable fun ξ => ∑' x : U.exists_nearby_value_with_bounded_finset ξ, g x := by
  obtain ⟨c, r, h_loc_16502⟩ := exists_countable_ball_cover (is_open_polynomial_nonvanishing U.Δ)
  set T : Space_1 n → ℝ≥0∞ := fun ξ => ∑' x : U.exists_nearby_value_with_bounded_finset ξ, g x with hT
  have hball : ∀ k, Measurable fun ξ : ball (c k) (r k) => T ξ := fun k => by
    obtain ⟨σ, hσ, hbij⟩ := (sh n X U hU).2.2.1 (ball (c k) (r k)) isOpen_ball (convex_ball _ _)
      fun ξ hξ => (h_loc_16502.subset (mem_iUnion_of_mem k hξ) :)
    have e : (fun ξ : ball (c k) (r k) => T ξ) =
        fun ξ : ball (c k) (r k) => ∑ i, U.Ω.domRestrict g ⟨σ i ξ, ((hσ i).2.2 ξ ξ.2).1⟩ :=
      funext fun ξ => sum_eq_sum_of_bijective (hbij ξ ξ.2) g
    rw [e]
    exact Finset.measurable_sum _ fun i _ =>
      hg.comp ((continuousOn_iff_continuous_domRestrict.1 (hσ i).2.1).subtype_mk _).measurable
  have house_zero_2 : Measurable fun ξ : ↥{ξ : Space_1 n | MvPolynomial.eval ξ U.Δ ≠ 0}ᶜ => T ξ := by
    have e : (fun ξ : ↥{ξ : Space_1 n | MvPolynomial.eval ξ U.Δ ≠ 0}ᶜ => T ξ) = fun _ => 0 := funext fun ξ => by
      have : IsEmpty (U.exists_nearby_value_with_bounded_finset ξ) := isEmpty_coe_sort.2 (fiber_empty_of_discriminant_zero hU (not_not.1 ξ.2))
      exact tsum_empty
    rw [e]
    exact measurable_const
  intro u hu
  have local_sq_error_cutoff_estimate : ∀ {s : Set (Space_1 n)}, MeasurableSet s → Measurable (fun ξ : s => T ξ) → MeasurableSet (s ∩ T ⁻¹' u) :=
    fun hs h => by
      rw [← Subtype.image_preimage_coe]
      exact hs.subtype_image (h hu)
  rw [← univ_inter (T ⁻¹' u), ← union_compl_self {ξ : Space_1 n | MvPolynomial.eval ξ U.Δ ≠ 0},
    union_inter_distrib_right]
  refine .union ?_ (local_sq_error_cutoff_estimate (is_open_polynomial_nonvanishing U.Δ).measurableSet.compl house_zero_2)
  rw [← h_loc_16502, iUnion_inter]
  exact .iUnion fun k => local_sq_error_cutoff_estimate measurableSet_ball (hball k)

theorem lintegral_comp_projection_le (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_condition) (u : Space_1 n → ℝ≥0∞) :
    U.paired_integrals_eq_diagonal (fun x => u (U.p x)) ≤ U.finrank_adjoin_le_card_of_galois_labels * ∫⁻ ξ, u ξ := by
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_mono fun ξ => ?_
  by_cases hξ : MvPolynomial.eval ξ U.Δ = 0
  · have : IsEmpty (U.exists_nearby_value_with_bounded_finset ξ) := isEmpty_coe_sort.2 (fiber_empty_of_discriminant_zero hU hξ)
    simp
  · obtain ⟨r, hr, σ, -, hσ, hbij⟩ := exists_local_evaluation_charts sh hU hξ
    have h_mem_1479 := mem_ball_self (x := ξ) hr
    simp [sum_eq_sum_of_bijective (hbij ξ h_mem_1479) fun x => u (U.p x), fun i => ((hσ i).2.2 ξ h_mem_1479).2]

omit [TopologicalSpace X] in
private theorem dom_restrict_indicator_image (A : Set U.Ω) :
    U.Ω.domRestrict ((Subtype.val '' A).indicator (1 : X → ℝ≥0∞)) = A.indicator 1 :=
  funext fun _ => indicator_image Subtype.val_injective

omit [TopologicalSpace X] in
private theorem measure_eq_indicator_integral [MeasurableSpace U.Ω] {μ : Measure U.Ω}
    (hμ : ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → U.paired_integrals_eq_diagonal g = ∫⁻ x, g x.1 ∂μ) {A : Set U.Ω}
    (hA : MeasurableSet A) : μ A = U.paired_integrals_eq_diagonal ((Subtype.val '' A).indicator 1) := by
  rw [hμ _ (dom_restrict_indicator_image A ▸ measurable_one.indicator hA), ← lintegral_indicator_one hA,
    ← dom_restrict_indicator_image A]
  rfl

theorem exists_measure_with_prescribed_moment (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_condition) [MeasurableSpace U.Ω] [BorelSpace U.Ω] :
    ∃ μ : Measure U.Ω, ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → U.paired_integrals_eq_diagonal g = ∫⁻ x, g x.1 ∂μ := by
  let κ : Space_1 n → Measure U.Ω := fun ξ => Measure.sum fun x : U.exists_nearby_value_with_bounded_finset ξ => Measure.dirac ⟨x.1, x.2.1⟩
  have hκ : ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → ∀ ξ, ∫⁻ x, g x.1 ∂κ ξ = ∑' x : U.exists_nearby_value_with_bounded_finset ξ, g x :=
    fun g hg ξ => by
      rw [lintegral_sum_measure]
      exact tsum_congr fun x => lintegral_dirac' _ hg
  have hm : Measurable κ := Measure.measurable_of_measurable_coe _ fun A hA => by
    have hA' : Measurable (U.Ω.domRestrict ((Subtype.val '' A).indicator (1 : X → ℝ≥0∞))) :=
      dom_restrict_indicator_image A ▸ measurable_one.indicator hA
    convert measurable_tsum_over_fiber sh hU hA' using 2 with ξ
    rw [← hκ _ hA', ← lintegral_indicator_one hA, ← dom_restrict_indicator_image A]
    rfl
  refine ⟨Measure.bind volume κ, fun g hg => ?_⟩
  exact (lintegral_congr fun ξ => (hκ g hg ξ).symm).trans
    (Measure.lintegral_bind hm.aemeasurable hg.aemeasurable).symm

theorem locally_finite_of_integral_representation (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_condition) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {μ : Measure U.Ω} (hμ : ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → U.paired_integrals_eq_diagonal g = ∫⁻ x, g x.1 ∂μ) :
    IsLocallyFiniteMeasure μ := by
  have hp : Continuous (U.Ω.domRestrict U.p) := continuousOn_iff_continuous_domRestrict.1 (sh n X U hU).1
  refine ⟨fun x => ⟨U.Ω.domRestrict U.p ⁻¹' ball (U.p x) 1,
    (isOpen_ball.preimage hp).mem_nhds (mem_ball_self one_pos), ?_⟩⟩
  have hu : Measurable ((ball (U.p x) 1).indicator (1 : Space_1 n → ℝ≥0∞)) := measurable_one.indicator measurableSet_ball
  have key := lintegral_comp_projection_le sh hU ((ball (U.p x) 1).indicator 1)
  rw [hμ (fun y => (ball (U.p x) 1).indicator 1 (U.p y)) (hu.comp hp.measurable),
    lintegral_indicator_one measurableSet_ball] at key
  rw [← lintegral_indicator_one (hp.measurable measurableSet_ball)]
  exact lt_of_le_of_lt key (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top)

theorem open_pos_of_integral_representation (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_condition) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {μ : Measure U.Ω} (hμ : ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → U.paired_integrals_eq_diagonal g = ∫⁻ x, g x.1 ∂μ) :
    μ.IsOpenPosMeasure := by
  refine ⟨fun W hW ⟨x, hx⟩ => ?_⟩
  obtain ⟨r, hr, σ, hσ, h_loc_12867⟩ := exists_local_evaluation_chart sh hU x.2
  have hnhds : σ ⁻¹' (Subtype.val '' W) ∈ 𝓝 (U.p x) := by
    rw [← mem_map, map_nhds_chart sh hU hσ (mem_ball_self hr), h_loc_12867, ← map_nhds_subtype_val]
    exact image_mem_map (hW.mem_nhds hx)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hnhds (ball_mem_nhds _ hr))
  rw [measure_eq_indicator_integral hμ hW.measurableSet]
  refine ((measure_ball_pos volume (U.p x) hε).trans_le ?_).ne'
  rw [← lintegral_indicator_one measurableSet_ball]
  refine lintegral_mono fun ξ => indicator_apply_le' (fun hξ => ?_) fun _ => zero_le
  refine le_trans ?_ (ENNReal.le_tsum (⟨σ ξ, hσ.2.2 ξ (hsub hξ).2⟩ : U.exists_nearby_value_with_bounded_finset ξ))
  exact (indicator_of_mem (show σ ξ ∈ Subtype.val '' W from (hsub hξ).1) (1 : X → ℝ≥0∞)).ge

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.ContinuousMeasureBounds
