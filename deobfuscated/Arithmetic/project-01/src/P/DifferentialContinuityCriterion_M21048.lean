import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1

variable {n : ℕ}

private lemma ae_measurable_of_upper_semicontinuous_on {s : Set (Space_1 n)} {f : Space_1 n → ℝ} (hs : IsOpen s)
    (hf : UpperSemicontinuousOn f s) : AEMeasurable f (volume.restrict s) := by
  classical
  have hopen : ∀ a : ℝ, IsOpen {x | x ∈ s ∧ f x < a} := by
    intro a
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hxa⟩
    have h1 : ∀ᶠ x' in 𝓝[s] x, f x' < a := hf x hx a hxa
    rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hx)] at h1
    filter_upwards [h1, hs.mem_nhds hx] with x' h1 h2 using ⟨h2, h1⟩
  have hm : Measurable (s.piecewise f 0) := by
    refine measurable_of_Iio fun a => ?_
    have : s.piecewise f 0 ⁻¹' Iio a = {x | x ∈ s ∧ f x < a} ∪ (sᶜ ∩ {_x | (0 : ℝ) < a}) := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [this]
    exact (hopen a).measurableSet.union (hs.measurableSet.compl.inter (MeasurableSet.const _))
  refine hm.aemeasurable.congr ?_
  exact (ae_restrict_iff' hs.measurableSet).mpr (Eventually.of_forall fun x hx => by simp [Set.piecewise, hx])

private lemma cont_diff_log_one_add : ContDiff ℝ ∞ (fun ξ : Space_1 n => Real.log (1 + exists_bounded_radical_certificate ξ)) := by
  have h : ContDiff ℝ ∞ (fun ξ : Space_1 n => exists_bounded_radical_certificate ξ) := by
    unfold exists_bounded_radical_certificate
    exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  refine (contDiff_const.add h).log fun ξ => ?_
  have : 0 ≤ exists_bounded_radical_certificate ξ := Finset.sum_nonneg fun i _ => by positivity
  linarith

private lemma second_form_const_mul {f : Space_1 n → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (y v : Space_1 n) :
    mem_weight_subgroup_of_block_diagonal (fun x => c * f x) y v = c * mem_weight_subgroup_of_block_diagonal f y v := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have h_diff_20 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have h1 : fderiv ℝ (fun x => c * f x) = fun x => c • fderiv ℝ f x :=
    funext fun x => fderiv_const_smul (hd x) c
  have h2 : fderiv ℝ (fun x => c • fderiv ℝ f x) y = c • fderiv ℝ (fderiv ℝ f) y :=
    fderiv_const_smul (h_diff_20 y) c
  unfold mem_weight_subgroup_of_block_diagonal
  rw [h1, h2]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma weight_condition_pos_mul {Z : SeparatingFormFamily n} {w : Space_1 n × ℂ → ℝ} (hL : analytic_differential_condition_18)
    (hw : Z.weight_regularity w) {m : ℝ} (hm : 0 < m) : Z.differential_weight_condition (fun p => m * w p) := by
  intro U t hU
  obtain ⟨hW, dif_105⟩ := hw U t hU
  refine ⟨⟨fun x hx y hy => ?_, fun y hy => ?_⟩, fun y hy ψ hψ hmax v => ?_⟩
  · have hlt : w (x, t x) < y / m := by rw [lt_div_iff₀ hm]; linarith
    filter_upwards [hW.1 x hx (y / m) hlt] with x' hx'
    have := (lt_div_iff₀ hm).mp hx'
    linarith
  · obtain ⟨b, hb⟩ := hW.2 y hy
    exact ⟨m * b, hb.mono fun z hz => mul_le_mul_of_nonneg_left hz hm.le⟩
  · obtain ⟨r, hr, c, hc, hT⟩ := dif_105 y hy
    have hψ' : ContDiff ℝ ∞ (fun x => m⁻¹ * ψ x) := contDiff_const.mul hψ
    have h_loc_2442 : IsLocalMax ((fun ξ => w (ξ, t ξ)) - fun x => m⁻¹ * ψ x) y := by
      filter_upwards [hmax] with z hz
      simp only [Pi.sub_apply] at hz ⊢
      have e : ∀ x, w (x, t x) - m⁻¹ * ψ x = m⁻¹ * (m * w (x, t x) - ψ x) := fun x => by
        field_simp
      rw [e, e]
      exact mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hm.le)
    have hD := hT y (mem_ball_self hr) _ hψ' h_loc_2442
    have h2 : ContDiffAt ℝ 2 (fun x => m⁻¹ * ψ x) y := (hψ'.of_le (by simp)).contDiffAt
    have h0 := ((hL n _ y c hc h2 hD).1 v).1
    rw [second_form_const_mul hψ] at h0
    exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hm)).mp h0

private lemma exists_ball_analytic_weight {Z : SeparatingFormFamily n} {w : Space_1 n × ℂ → ℝ} (hw : Z.weight_regularity w)
    {U : Set (Space_1 n)} {t : Space_1 n → ℂ} (hU : Z.evaluation_chart_condition U t) {y : Space_1 n} (hy : y ∈ U) :
    ∃ r > 0, ∃ b c : ℝ, 0 < c ∧ closedBall y r ⊆ U ∧ analytic_weight_condition_2 (ball y r) (fun ξ => w (ξ, t ξ)) ∧
      (∀ ξ ∈ ball y r, |w (ξ, t ξ)| ≤ b) ∧ weight_domain_condition (ball y r) c (fun ξ => w (ξ, t ξ)) := by
  obtain ⟨hW, dif_105⟩ := hw U t hU
  obtain ⟨r₁, hr₁, c, hc, hT⟩ := dif_105 y hy
  obtain ⟨b, hb⟩ := hW.2 y hy
  have height_linear_forms_le : ∀ᶠ z in 𝓝 y, w (z, t z) < w (y, t y) + 1 := by
    have := hW.1 y hy (w (y, t y) + 1) (by linarith)
    rwa [nhdsWithin_eq_nhds.mpr (hU.1.mem_nhds hy)] at this
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hb.and (height_linear_forms_le.and (hU.1.mem_nhds hy)))
  set r := min ε r₁ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by have := min_le_left ε r₁; linarith
  have h_le_3469 : r ≤ r₁ := by have := min_le_right ε r₁; linarith
  have hsub : closedBall y r ⊆ ball y ε := closedBall_subset_ball hrε
  have h_subset_15 : ball y r ⊆ U := fun z hz => (hball (hsub (ball_subset_closedBall hz))).2.2
  refine ⟨r, hr0, max |b| (|w (y, t y)| + 1), c, hc, fun z hz => (hball (hsub hz)).2.2,
    ⟨hW.1.mono h_subset_15, fun z hz => hW.2 z (h_subset_15 hz)⟩, fun ξ hξ => ?_,
    fun z hz ψ hψ hmax => hT z (ball_subset_ball h_le_3469 hz) ψ hψ hmax⟩
  obtain ⟨h1, h2, -⟩ := hball (hsub (ball_subset_closedBall hξ))
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := neg_abs_le b
    have := le_max_left |b| (|w (y, t y)| + 1)
    linarith
  · have := le_abs_self (w (y, t y))
    have := le_max_right |b| (|w (y, t y)| + 1)
    linarith

private lemma exists_evaluation_chart_point (hS : BoxMeasureSpace) (Z : SeparatingFormFamily n) :
    ∃ (U : Set (Space_1 n)) (t : Space_1 n → ℂ) (y : Space_1 n), Z.evaluation_chart_condition U t ∧ y ∈ U := by
  obtain ⟨⟨p, hp⟩, -, exi_115⟩ := hS n 0 0 Z (fun i => i.elim0)
  obtain ⟨a, ha⟩ := exi_115.exists
  obtain ⟨-, -, t, ht, -⟩ := ha p hp
  refine ⟨_, t, p.1, ht, mem_ball_self ?_⟩
  have h1 : 0 < ‖MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral‖ := norm_pos_iff.mpr hp.2
  have h2 : 0 < 2 + exists_bounded_radical_certificate p.1 := by
    have : 0 ≤ exists_bounded_radical_certificate p.1 := Finset.sum_nonneg fun i _ => by positivity
    linarith
  unfold SeparatingFormFamily.field_tower_derivation_property_of_uniformity
  positivity

private lemma exists_linear_independent_of_span_escape {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Set V) (k : ℕ)
    (h : ∀ d < k, ∀ b : Fin d → V, (∀ j, b j ∈ S) → ∃ s ∈ S, s ∉ Submodule.span ℂ (range b)) :
    ∃ v : Fin k → V, (∀ i, v i ∈ S) ∧ LinearIndependent ℂ v := by
  obtain ⟨b, h_le_3715, hlo_136, hli⟩ := exists_linearIndependent ℂ S
  suffices he : Nonempty (Fin k ↪ b) by
    obtain ⟨e⟩ := he
    exact ⟨fun i => (e i : V), fun i => h_le_3715 (e i).2, hli.comp e e.injective⟩
  by_contra eva_108
  have hfin : b.Finite := by
    by_contra hinf
    have : Infinite b := Set.infinite_coe_iff.mpr hinf
    exact eva_108 ⟨Fin.valEmbedding.trans (Infinite.natEmbedding b)⟩
  have := hfin.fintype
  have hlt : Fintype.card b < k := by
    by_contra hle
    exact eva_108 ⟨(Fin.castLEEmb (not_lt.mp hle)).trans (Fintype.equivFin b).symm.toEmbedding⟩
  obtain ⟨s, hs, hns⟩ := h _ hlt (fun j => ((Fintype.equivFin b).symm j : V)) (fun j => h_le_3715 (Subtype.prop _))
  apply hns
  have hr : range (fun j => ((Fintype.equivFin b).symm j : V)) = b := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact Subtype.prop _
    · intro hx
      exact ⟨Fintype.equivFin b ⟨x, hx⟩, by simp⟩
  rw [hr, hlo_136]
  exact Submodule.subset_span hs

private lemma exists_nonzero_row_relation {d k : ℕ} (hdk : d < k) (A : Fin k → Fin d → ℂ) :
    ∃ c : Fin k → ℂ, c ≠ 0 ∧ ∀ j, ∑ i, c i * A i j = 0 := by
  let f : (Fin k → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun c j => ∑ i, c i * A i j
      map_add' := fun c c' => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by ext j; simp [Finset.mul_sum, mul_assoc] }
  have exists_det_difference_representation : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hdk)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot exists_det_difference_representation
  exact ⟨c, hc0, fun j => congrFun (LinearMap.mem_ker.mp hc) j⟩

private lemma ae_bounded_integral_estimate {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g r : X → ℂ} {K : ℝ} (hg : AEStronglyMeasurable g μ)
    (hr : AEStronglyMeasurable r μ) (h_loc_8429 : ∀ᵐ x ∂μ, ‖g x‖ ≤ K) (h_le_8202 : ∀ᵐ x ∂μ, ‖r x‖ ≤ K)
    (h0 : ∫ x, g x * starRingEnd ℂ (r x) ∂μ = 0) :
    ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (‖g x - r x‖ ^ 2) ∂μ := by
  have hK : ∀ᵐ x ∂μ, ‖g x‖ ≤ K ∧ ‖r x‖ ≤ K := h_loc_8429.and h_le_8202
  have compatible_lift_of_unit_eval : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    Integrable.of_bound (hg.norm.pow 2) (K ^ 2) (h_loc_8429.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have ir : Integrable (fun x => ‖r x‖ ^ 2) μ :=
    Integrable.of_bound (hr.norm.pow 2) (K ^ 2) (h_le_8202.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have h_integrable_25 : Integrable (fun x => g x * starRingEnd ℂ (r x)) μ :=
    Integrable.of_bound (hg.mul hr.star) (K * K) (hK.mono fun x hx => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul hx.1 hx.2 (norm_nonneg _) ((norm_nonneg _).trans hx.1))
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x, ‖g x - r x‖ ^ 2 = ‖g x‖ ^ 2 + ‖r x‖ ^ 2 - 2 * (g x * starRingEnd ℂ (r x)).re := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
  have h_integrable_9 : Integrable (fun x => (g x * starRingEnd ℂ (r x)).re) μ := h_integrable_25.re
  have twisted_real_part_cosine_bound : ∫ x, (g x * starRingEnd ℂ (r x)).re ∂μ = 0 := by
    exact (integral_re h_integrable_25).trans (by rw [h0]; simp)
  have h_integrable_72 : Integrable (fun x => ‖g x - r x‖ ^ 2) μ := by
    simp_rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
    exact (compatible_lift_of_unit_eval.add ir).sub (h_integrable_9.const_mul 2)
  have hint : ∫ x, ‖g x - r x‖ ^ 2 ∂μ = ∫ x, ‖g x‖ ^ 2 ∂μ + ∫ x, ‖r x‖ ^ 2 ∂μ := by
    have h_integrable_1 : Integrable (fun x => ‖g x‖ ^ 2 + ‖r x‖ ^ 2) μ := compatible_lift_of_unit_eval.add ir
    simp_rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
    rw [integral_sub h_integrable_1 (h_integrable_9.const_mul 2), integral_add compatible_lift_of_unit_eval ir, integral_const_mul, twisted_real_part_cosine_bound]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal compatible_lift_of_unit_eval (Eventually.of_forall fun x => by positivity),
    ← ofReal_integral_eq_lintegral_ofReal h_integrable_72 (Eventually.of_forall fun x => by positivity), hint]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (integral_nonneg fun x => by positivity))

private lemma paired_integrals_eq_lower_integral {B : Set (Space_1 n)} {φ f : Space_1 n → ℝ}
    (hφ : AEMeasurable φ (volume.restrict B)) (hf : AEMeasurable f (volume.restrict B)) (eq_zero_of_rat_mul_integral : ∀ ξ, 0 ≤ f ξ) :
    paired_integrals_eq_diagonal B f φ = ∫⁻ ξ, ENNReal.ofReal (f ξ)
      ∂((volume.restrict B).withDensity fun ξ => ENNReal.ofReal (Real.exp (-φ ξ))) := by
  have hd : AEMeasurable (fun ξ => ENNReal.ofReal (Real.exp (-φ ξ))) (volume.restrict B) :=
    (Real.measurable_exp.comp_aemeasurable hφ.neg).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul₀ hd hf.ennreal_ofReal, paired_integrals_eq_diagonal]
  refine lintegral_congr fun ξ => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (eq_zero_of_rat_mul_integral ξ), mul_comm]

private lemma finite_measure_exp_density_ball {y : Space_1 n} {r : ℝ} {φ : Space_1 n → ℝ} {b : ℝ}
    (hφ : ∀ ξ ∈ ball y r, b ≤ φ ξ) :
    IsFiniteMeasure ((volume.restrict (ball y r)).withDensity fun ξ => ENNReal.ofReal (Real.exp (-φ ξ))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ ξ, ENNReal.ofReal (Real.exp (-φ ξ)) ∂volume.restrict (ball y r)
      ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-b)) ∂volume.restrict (ball y r) := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun ξ hξ => ?_))
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (hφ ξ hξ)))
    _ < ⊤ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

private lemma norm_sum_sq_of_disjoint {k : ℕ} (a : Fin k → ℂ) (h : ∀ i j, i ≠ j → a i = 0 ∨ a j = 0) :
    ‖∑ i, a i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
  by_cases hj : ∃ j, a j ≠ 0
  · obtain ⟨j, hj⟩ := hj
    have hz : ∀ i, i ≠ j → a i = 0 := fun i hij => (h i j hij).resolve_right hj
    rw [Finset.sum_eq_single j (fun i _ hij => hz i hij) (by simp),
      Finset.sum_eq_single j (fun i _ hij => by simp [hz i hij]) (by simp)]
  · simp only [not_exists, not_not] at hj
    simp [hj]

private lemma integral_comparison_of_nonneg {B : Set (Space_1 n)} {k : ℕ} (f : Fin k → Space_1 n → ℝ) (a : Fin k → ℝ) {φ : Space_1 n → ℝ}
    (hφ : AEMeasurable φ (volume.restrict B)) (ha : ∀ i, 0 ≤ a i) (eq_zero_of_rat_mul_integral : ∀ i ξ, 0 ≤ f i ξ)
    (hf : ∀ i, Continuous (f i)) :
    paired_integrals_eq_diagonal B (fun ξ => ∑ i, a i * f i ξ) φ = ∑ i, ENNReal.ofReal (a i) * paired_integrals_eq_diagonal B (f i) φ := by
  have he : AEMeasurable (fun ξ => Real.exp (-φ ξ)) (volume.restrict B) :=
    Real.measurable_exp.comp_aemeasurable hφ.neg
  unfold paired_integrals_eq_diagonal
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ ξ, ENNReal.ofReal ((∑ i, a i * f i ξ) * Real.exp (-φ ξ)) =
      ∑ i, ENNReal.ofReal (a i) * ENNReal.ofReal (f i ξ * Real.exp (-φ ξ)) := by
    intro ξ
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (ha i) (eq_zero_of_rat_mul_integral i ξ)) (Real.exp_pos _).le]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ENNReal.ofReal_mul (ha i)]
  simp_rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
  refine (lintegral_finsetSum' (f := fun i y => ENNReal.ofReal (a i) * ENNReal.ofReal (f i y * Real.exp (-φ y)))
    _ fun i _ => ?_).trans (Finset.sum_congr rfl fun i _ => ?_)
  · exact (((hf i).aemeasurable.mul he).ennreal_ofReal).const_mul _
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma analytic_sum_disjoint_support {B : Set (Space_1 n)} {k : ℕ} {g : Fin k → Space_1 n → ℂ} {φ : Space_1 n → ℝ}
    (hφ : AEMeasurable φ (volume.restrict B)) (hg : ∀ i, analytic_on_domain_1 B (g i))
    (hd : Pairwise fun i j => Disjoint (tsupport (g i)) (tsupport (g j))) (c : Fin k → ℂ) :
    analytic_on_domain_1 B (fun ξ => ∑ i, c i * g i ξ) ∧
    paired_integrals_eq_diagonal B (fun ξ => ‖∑ i, c i * g i ξ‖ ^ 2) φ = ∑ i, ENNReal.ofReal (‖c i‖ ^ 2) * paired_integrals_eq_diagonal B (fun ξ => ‖g i ξ‖ ^ 2) φ ∧
    paired_integrals_eq_diagonal B (fun ξ => exists_bounded_radical_certificate fun j => directional_derivative (fun z => ∑ i, c i * g i z) ξ (drop_nonpos_of_zero_direction j)) φ =
      ∑ i, ENNReal.ofReal (‖c i‖ ^ 2) * paired_integrals_eq_diagonal B (fun ξ => exists_bounded_radical_certificate fun j => directional_derivative (g i) ξ (drop_nonpos_of_zero_direction j)) φ := by
  have hout : ∀ ξ i j, i ≠ j → ξ ∉ tsupport (g i) ∨ ξ ∉ tsupport (g j) := by
    intro ξ i j hij
    by_contra hc
    simp only [not_or, not_not] at hc
    exact Set.disjoint_left.mp (hd hij) hc.1 hc.2
  have hdiff : ∀ i ξ, DifferentiableAt ℝ (g i) ξ := fun i ξ =>
    ((hg i).1.differentiable (by simp)) ξ
  have h_loc_17974 : ∀ ξ v, directional_derivative (fun z => ∑ i, c i * g i z) ξ v = ∑ i, c i * directional_derivative (g i) ξ v := by
    intro ξ v
    have hf : fderiv ℝ (fun z => ∑ i, c i * g i z) ξ = ∑ i, c i • fderiv ℝ (g i) ξ := by
      rw [fderiv_fun_sum fun i _ => (hdiff i ξ).const_mul (c i)]
      exact Finset.sum_congr rfl fun i _ => fderiv_const_mul (hdiff i ξ) (c i)
    simp only [directional_derivative, hf, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h_loc_9689 : ∀ i ξ v, ξ ∉ tsupport (g i) → directional_derivative (g i) ξ v = 0 := by
    intro i ξ v hξ
    simp [directional_derivative, fderiv_of_notMem_tsupport ℝ hξ]
  have hcont : ∀ i, Continuous (g i) := fun i => (hg i).1.continuous
  have h_cont_95 : ∀ i v, Continuous fun ξ => directional_derivative (g i) ξ v := by
    intro i v
    have h1 : Continuous (fderiv ℝ (g i)) := (hg i).1.continuous_fderiv (by simp)
    unfold directional_derivative
    fun_prop
  have hsub : tsupport (fun ξ => ∑ i, c i * g i ξ) ⊆ ⋃ i, tsupport (g i) := by
    refine closure_minimal (fun ξ hξ => ?_) (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
    exact Set.mem_iUnion.2 ⟨i, subset_tsupport _ (right_ne_zero_of_mul hi)⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ContDiff.sum fun i _ => contDiff_const.mul (hg i).1
  · exact IsCompact.of_isClosed_subset (isCompact_iUnion fun i => (hg i).2.1) (isClosed_tsupport _) hsub
  · exact hsub.trans (Set.iUnion_subset fun i => (hg i).2.2)
  · have h_loc_24996 : (fun ξ => ‖∑ i, c i * g i ξ‖ ^ 2) = fun ξ => ∑ i, ‖c i‖ ^ 2 * ‖g i ξ‖ ^ 2 := by
      funext ξ
      rw [norm_sum_sq_of_disjoint]
      · simp [mul_pow]
      · intro i j hij
        rcases hout ξ i j hij with h | h
        · exact Or.inl (by simp [image_eq_zero_of_notMem_tsupport h])
        · exact Or.inr (by simp [image_eq_zero_of_notMem_tsupport h])
    rw [h_loc_24996, integral_comparison_of_nonneg _ _ hφ (fun i => sq_nonneg _) (fun i ξ => sq_nonneg _)
      (fun i => ((hcont i).norm.pow 2))]
  · have h_loc_24996 : (fun ξ => exists_bounded_radical_certificate fun j => directional_derivative (fun z => ∑ i, c i * g i z) ξ (drop_nonpos_of_zero_direction j)) =
        fun ξ => ∑ i, ‖c i‖ ^ 2 * exists_bounded_radical_certificate fun j => directional_derivative (g i) ξ (drop_nonpos_of_zero_direction j) := by
      funext ξ
      simp only [exists_bounded_radical_certificate, h_loc_17974, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_sum_sq_of_disjoint]
      · simp [mul_pow]
      · intro i i' hii
        rcases hout ξ i i' hii with h | h
        · exact Or.inl (by simp [h_loc_9689 i ξ _ h])
        · exact Or.inr (by simp [h_loc_9689 i' ξ _ h])
    have uniform_point_valuation_bound : ∀ i, Continuous fun ξ => exists_bounded_radical_certificate fun j => directional_derivative (g i) ξ (drop_nonpos_of_zero_direction j) := fun i => by
      unfold exists_bounded_radical_certificate
      exact continuous_finsetSum _ fun j _ => (h_cont_95 i _).norm.pow 2
    have form_nonneg_of_mem : ∀ i ξ, 0 ≤ exists_bounded_radical_certificate fun j => directional_derivative (g i) ξ (drop_nonpos_of_zero_direction j) := fun i ξ => by
      unfold exists_bounded_radical_certificate
      positivity
    rw [h_loc_24996, integral_comparison_of_nonneg (fun i ξ => exists_bounded_radical_certificate fun j => directional_derivative (g i) ξ (drop_nonpos_of_zero_direction j)) (fun i => ‖c i‖ ^ 2) hφ
      (fun i => sq_nonneg _) form_nonneg_of_mem uniform_point_valuation_bound]

theorem differential_continuity_criterion : restriction_condition := by
  intro hL h_le_3861 h_loc_6248 hS h_loc_15655 n Z w hn hw
  obtain ⟨a, ha⟩ := h_loc_15655 n Z
  refine ⟨a, fun C => ?_⟩
  obtain ⟨U, t, y, hU, hy⟩ := exists_evaluation_chart_point hS Z
  obtain ⟨r, hr, b, c, hc, h_loc_3192, hwr, h_loc_19016, hdr⟩ := exists_ball_analytic_weight hw hU hy
  obtain ⟨analytic_matrix_condition_17, h_arg_14670⟩ := ha U t y r hU h_loc_3192
  obtain ⟨τ, hτ, exi_115⟩ := h_loc_6248 n y r (fun ξ => w (ξ, t ξ)) (fun ξ => Real.log (1 + exists_bounded_radical_certificate ξ))
    cont_diff_log_one_add (h_le_3861 n y r b c _ hn hr hc hwr h_loc_19016 hdr) (C + 2 * analytic_matrix_condition_17)
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [exi_115, eventually_ge_atTop 1] with m h_arg_12508 hm1
  obtain ⟨k, g, hk, hgt, hgd, hgm⟩ := h_arg_12508
  have hm : (0 : ℝ) < m := by exact_mod_cast hm1
  have h_le_6863 : 0 < τ * m := mul_pos hτ.1 hm
  set φ : Space_1 n → ℝ := fun ξ => m * w (ξ, t ξ) + τ * m * Real.log (1 + exists_bounded_radical_certificate ξ) with hφ
  have h_loc_13238 : (m : ℝ) • ((fun ξ => w (ξ, t ξ)) + τ • fun ξ => Real.log (1 + exists_bounded_radical_certificate ξ)) = φ := by
    funext ξ; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hφ]; ring
  simp only [h_loc_13238] at hgm
  have h_measurable_34 : AEMeasurable φ (volume.restrict (ball y r)) :=
    ((ae_measurable_of_upper_semicontinuous_on isOpen_ball hwr.1).const_mul _).add
      (cont_diff_log_one_add.continuous.aemeasurable.const_mul _)
  have h_loc_7993 : ∀ ξ ∈ ball y r, -(m * b) ≤ φ ξ := by
    intro ξ hξ
    have h1 := (abs_le.mp (h_loc_19016 ξ hξ)).1
    have h0 : 0 ≤ exists_bounded_radical_certificate ξ := Finset.sum_nonneg fun i _ => by positivity
    have h2 : 0 ≤ τ * m * Real.log (1 + exists_bounded_radical_certificate ξ) := mul_nonneg h_le_6863.le (Real.log_nonneg (by linarith))
    simp only [hφ]; nlinarith
  set μ := (volume.restrict (ball y r)).withDensity fun ξ => ENNReal.ofReal (Real.exp (-φ ξ)) with hμ
  have : IsFiniteMeasure μ := finite_measure_exp_density_ball h_loc_7993
  have hac : μ ≪ volume.restrict (ball y r) := withDensity_absolutelyContinuous _ _
  have hint : ∀ f : Space_1 n → ℂ, ContinuousOn f (ball y r) → (∃ K, ∀ ξ ∈ ball y r, ‖f ξ‖ ≤ K) →
      Integrable f μ := by
    rintro f hf ⟨K, hK⟩
    exact Integrable.of_bound ((hf.aestronglyMeasurable measurableSet_ball).mono_ac hac) K
      (hac.ae_le (ae_restrict_of_forall_mem measurableSet_ball hK))
  have hball : ball y r ⊆ U := ball_subset_closedBall.trans h_loc_3192
  have h_cont_24 : ∀ h, Z.complex_kernel_condition h → ContinuousOn (fun ξ => h (ξ, t ξ)) (ball y r) ∧
      ∃ K, ∀ ξ ∈ ball y r, ‖h (ξ, t ξ)‖ ≤ K := by
    intro h hh
    obtain ⟨K, hK⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn ((hh U t hU).continuousOn.mono h_loc_3192)
    exact ⟨(hh U t hU).continuousOn.mono hball, K, fun ξ hξ => hK ξ (ball_subset_closedBall hξ)⟩
  have mem_bot_of_is_algebraic : ∀ i, Continuous (g i) := fun i => (hgt i).1.1.continuous
  have hgb : ∀ i, ∃ K, ∀ ξ, ‖g i ξ‖ ≤ K := fun i => (mem_bot_of_is_algebraic i).bounded_above_of_compact_support (hgt i).1.2.1
  set P : (Space_1 n × ℂ → ℂ) → Prop := fun h => Z.complex_kernel_condition h ∧
    Z.weighted_function_condition a (fun p => m * w p + τ * m * Real.log (1 + exists_bounded_radical_certificate p.1)) h with hP
  let res : (Space_1 n × ℂ → ℂ) → (Z.homogeneous_system_of_integral_extension → ℂ) := fun h p => h p
  have key : ∀ d < k, ∀ v : Fin d → (Z.homogeneous_system_of_integral_extension → ℂ), (∀ j, v j ∈ res '' {h | P h}) →
      ∃ s ∈ res '' {h | P h}, s ∉ Submodule.span ℂ (range v) := by
    intro d hdk v wed_100
    choose h' hh' hv' using wed_100
    have height_bound_prod : ∀ i j, Integrable (fun ξ => g i ξ * starRingEnd ℂ (h' j (ξ, t ξ))) μ := by
      intro i j
      obtain ⟨K1, hK1⟩ := hgb i
      obtain ⟨hcj, K2, hK2⟩ := h_cont_24 (h' j) (hh' j).1
      refine hint _ ((mem_bot_of_is_algebraic i).continuousOn.mul (Complex.continuous_conj.comp_continuousOn hcj)) ⟨K1 * K2, ?_⟩
      intro ξ hξ
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hK1 ξ) (hK2 ξ hξ) (norm_nonneg _) ((norm_nonneg _).trans (hK1 ξ))
    obtain ⟨cf, h_loc_6369, hcf⟩ := exists_nonzero_row_relation hdk
      (fun i j => ∫ ξ, g i ξ * starRingEnd ℂ (h' j (ξ, t ξ)) ∂μ)
    obtain ⟨h_loc_2815, h_measurable_43, h_loc_19712⟩ := analytic_sum_disjoint_support h_measurable_34 (fun i => (hgt i).1) hgd cf
    set G : Space_1 n → ℂ := fun ξ => ∑ i, cf i * g i ξ with hG
    obtain ⟨h0, log_height_linear_family, h_le_4414, hest⟩ := h_arg_14670 (fun p => (m : ℝ) * w p) (τ * m) G
      (weight_condition_pos_mul hL hw hm) h_le_6863 h_loc_2815
    refine ⟨res h0, ⟨h0, ⟨log_height_linear_family, h_le_4414⟩, rfl⟩, fun hmem => ?_⟩
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    simp only [← hv'] at he
    have h_loc_22623 : ∀ ξ ∈ ball y r, h0 (ξ, t ξ) = ∑ j, e j * h' j (ξ, t ξ) := by
      intro ξ hξ
      have hp : (ξ, t ξ) ∈ Z.homogeneous_system_of_integral_extension := hU.2.2 ξ (hball hξ)
      have := congrFun he ⟨_, hp⟩
      simpa [res] using this.symm
    have h_loc_2977 : ∫ ξ, G ξ * starRingEnd ℂ (h0 (ξ, t ξ)) ∂μ = 0 := by
      have hae : (fun ξ => G ξ * starRingEnd ℂ (h0 (ξ, t ξ))) =ᵐ[μ]
          fun ξ => ∑ j, starRingEnd ℂ (e j) * ∑ i, cf i * (g i ξ * starRingEnd ℂ (h' j (ξ, t ξ))) := by
        refine hac.ae_le (ae_restrict_of_forall_mem measurableSet_ball fun ξ hξ => ?_)
        simp only [hG, h_loc_22623 ξ hξ, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [integral_congr_ae hae, integral_finsetSum _ fun j _ =>
        (integrable_finsetSum _ fun i _ => (height_bound_prod i j).const_mul _).const_mul _]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [integral_const_mul, integral_finsetSum _ fun i _ => (height_bound_prod i j).const_mul _]
      simp only [integral_const_mul]
      rw [hcf j, mul_zero]
    obtain ⟨h_loc_12695, K0, hK0⟩ := h_cont_24 h0 log_height_linear_family
    obtain ⟨intermediate_field_continuity, hKG⟩ := h_loc_2815.1.continuous.bounded_above_of_compact_support h_loc_2815.2.1
    have h_loc_17547 := ae_bounded_integral_estimate (μ := μ) (K := max intermediate_field_continuity K0)
      h_loc_2815.1.continuous.aestronglyMeasurable ((h_loc_12695.aestronglyMeasurable measurableSet_ball).mono_ac hac)
      (Eventually.of_forall fun ξ => (hKG ξ).trans (le_max_left _ _))
      (hac.ae_le (ae_restrict_of_forall_mem measurableSet_ball fun ξ hξ =>
        (hK0 ξ hξ).trans (le_max_right _ _))) h_loc_2977
    have h_measurable_38 : AEMeasurable (fun ξ => ‖G ξ‖ ^ 2) (volume.restrict (ball y r)) :=
      (h_loc_2815.1.continuous.norm.pow 2).aemeasurable
    have h_loc_3820 : paired_integrals_eq_diagonal (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ ≤
        paired_integrals_eq_diagonal (ball y r) (fun ξ => ‖G ξ - h0 (ξ, t ξ)‖ ^ 2) φ := by
      rw [paired_integrals_eq_lower_integral h_measurable_34 h_measurable_38 (fun _ => by positivity),
        paired_integrals_eq_lower_integral h_measurable_34 (f := fun ξ => ‖G ξ - h0 (ξ, t ξ)‖ ^ 2)
          (((h_loc_2815.1.continuous.continuousOn.sub h_loc_12695).norm.pow 2).aestronglyMeasurable
            measurableSet_ball).aemeasurable (fun _ => by positivity)]
      exact h_loc_17547
    have h_loc_23788 : ENNReal.ofReal (τ * m) * paired_integrals_eq_diagonal (ball y r) (fun ξ => ‖G ξ - h0 (ξ, t ξ)‖ ^ 2) φ ≤
        analytic_matrix_condition_17 * paired_integrals_eq_diagonal (ball y r) (fun ξ => exists_bounded_radical_certificate fun j => directional_derivative G ξ (drop_nonpos_of_zero_direction j)) φ := hest
    have hpk : ((C + 2 * analytic_matrix_condition_17 : NNReal) : ENNReal) * paired_integrals_eq_diagonal (ball y r) (fun ξ => exists_bounded_radical_certificate fun j => directional_derivative G ξ (drop_nonpos_of_zero_direction j)) φ ≤
        ENNReal.ofReal (τ * m) * paired_integrals_eq_diagonal (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ := by
      rw [h_loc_19712, h_measurable_43, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm, mul_left_comm (ENNReal.ofReal (τ * m))]
      exact mul_le_mul_of_nonneg_left (hgm i).le (by positivity)
    obtain ⟨i0, mul_vec_mem_kernel⟩ := Function.ne_iff.mp h_loc_6369
    have h_le_6462 : paired_integrals_eq_diagonal (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ ≠ 0 := by
      rw [h_measurable_43]
      refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i0)))
      refine ENNReal.mul_pos (by simpa using mul_vec_mem_kernel) fun h => ?_
      have := (hgm i0)
      rw [h, mul_zero] at this
      exact (ENNReal.not_lt_zero this)
    have h_loc_2266 : paired_integrals_eq_diagonal (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ ≠ ⊤ := by
      rw [paired_integrals_eq_lower_integral h_measurable_34 h_measurable_38 (fun _ => by positivity)]
      refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (hKG ξ) 2)) ?_)
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)
    set x := ENNReal.ofReal (τ * m) * paired_integrals_eq_diagonal (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ with hx
    have hx0 : x ≠ 0 := mul_ne_zero (by simpa using h_le_6863) h_le_6462
    have h_ne_58 : x ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_loc_2266
    have hchain : 2 * x ≤ x := by
      calc 2 * x ≤ 2 * (ENNReal.ofReal (τ * m) * paired_integrals_eq_diagonal (ball y r) (fun ξ => ‖G ξ - h0 (ξ, t ξ)‖ ^ 2) φ) := by
            gcongr; exact mul_le_mul_of_nonneg_left h_loc_3820 (by positivity)
        _ ≤ 2 * (analytic_matrix_condition_17 * paired_integrals_eq_diagonal (ball y r) (fun ξ => exists_bounded_radical_certificate fun j => directional_derivative G ξ (drop_nonpos_of_zero_direction j)) φ) := by gcongr
        _ ≤ ((C + 2 * analytic_matrix_condition_17 : NNReal) : ENNReal) * paired_integrals_eq_diagonal (ball y r) (fun ξ => exists_bounded_radical_certificate fun j => directional_derivative G ξ (drop_nonpos_of_zero_direction j)) φ := by
            rw [← mul_assoc]; gcongr; push_cast; exact le_add_self
        _ ≤ x := hpk
    rw [two_mul] at hchain
    exact (not_le.mpr (ENNReal.lt_add_right h_ne_58 hx0)) hchain
  obtain ⟨v, h_mem_1658, h_linIndep_66⟩ := exists_linear_independent_of_span_escape (res '' {h | P h}) k key
  choose h hh hres using h_mem_1658
  refine ⟨k, h, le_trans ?_ hk, fun i => hh i, fun cc hcc => ?_⟩
  · have : (0 : ℝ) ≤ τ * m ^ n := by have := hτ.1; positivity
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_self_add) this
  · have := Fintype.linearIndependent_iff.mp h_linIndep_66 cc (by
      funext p
      simp only [← hres, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hcc p p.2)
    exact funext this

end w_arith.Hyperbolic_1
