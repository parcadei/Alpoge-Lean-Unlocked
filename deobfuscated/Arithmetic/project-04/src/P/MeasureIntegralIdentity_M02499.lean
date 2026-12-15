import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace measure_integral_identity

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate exists_real_invertible_intertwiner directional_derivative drop_nonpos_of_zero_direction analytic_on_domain_1)

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ}

def theta_coordinate_transform (θ : Space_1 n → ℂ) (j k : Fin n) (z : Space_1 n) : Space_1 n :=
  conj (directional_derivative θ z (drop_nonpos_of_zero_direction j)) • drop_nonpos_of_zero_direction k - conj (directional_derivative θ z (drop_nonpos_of_zero_direction k)) • drop_nonpos_of_zero_direction j

lemma alternating_directional_derivative (w : Space_1 n) (θ : Space_1 n → ℂ) (j k : Fin n) (z : Space_1 n) :
    exi_114 w (theta_coordinate_transform θ j k z) = w k * directional_derivative θ z (drop_nonpos_of_zero_direction j) - w j * directional_derivative θ z (drop_nonpos_of_zero_direction k) := by
  simp [exi_114, theta_coordinate_transform, drop_nonpos_of_zero_direction, Pi.single_apply, mul_sub, Finset.sum_sub_distrib,
    apply_ite (starRingEnd ℂ), mul_ite]

def period_condition_of_factorial_dvd (C : AuxiliaryPolynomialBounds Y n) : Set (Y → Space_1 n) :=
  {t | ∃ (O : Set (Space_1 n)) (σ : Space_1 n → Y) (θ : Space_1 n → ℂ) (j k : Fin n),
    C.evaluation_chart_condition O σ ∧ analytic_on_domain_1 O θ ∧ t = C.lift O σ (theta_coordinate_transform θ j k)}

lemma integral_pairing_lift (C : AuxiliaryPolynomialBounds Y n) (hG : C.Num_100) (hm : C.FiberCountingMeasure) (hg : C.LocalSectionAxioms) {O : Set (Space_1 n)}
    {σ : Space_1 n → Y} (hs : C.evaluation_chart_condition O σ) (f : Space_1 n → Space_1 n) (w : Y → Space_1 n) :
    ∫ x, exi_114 (w x) (C.lift O σ f x) ∂C.μ = ∫ y in O, exi_114 (w (σ y)) (f y) := by
  have := hG.borel
  have hmeas : MeasurableSet (σ '' O) := (hg.analytic_family_specialization_1 O σ hs).1.measurableSet
  have h_loc_24996 : (fun x => exi_114 (w x) (C.lift O σ f x)) =
      (σ '' O).indicator (fun x => exi_114 (w x) (f (C.p x))) := by
    funext x
    by_cases hx : x ∈ σ '' O
    · simp [AuxiliaryPolynomialBounds.lift, Set.indicator_of_mem hx]
    · simp [AuxiliaryPolynomialBounds.lift, Set.indicator_of_notMem hx, exi_114]
  rw [h_loc_24996, integral_indicator hmeas, (hm.analytic_family_specialization_1 ℂ O σ _ hs).1]
  refine setIntegral_congr_fun hs.1.measurableSet (fun y hy => ?_)
  simp [hs.2.2.2 y hy]


lemma integral_pairing_chart_lift (C : AuxiliaryPolynomialBounds Y n) (hG : C.Num_100) (hm : C.FiberCountingMeasure) (hg : C.LocalSectionAxioms) {O : Set (Space_1 n)}
    {σ : Space_1 n → Y} (hs : C.evaluation_chart_condition O σ) (θ : Space_1 n → ℂ) (j k : Fin n) (w : Y → Space_1 n) :
    ∫ x, exi_114 (w x) (C.lift O σ (theta_coordinate_transform θ j k) x) ∂C.μ =
      ∫ y in O, (w (σ y) k * directional_derivative θ y (drop_nonpos_of_zero_direction j) - w (σ y) j * directional_derivative θ y (drop_nonpos_of_zero_direction k)) := by
  rw [integral_pairing_lift C hG hm hg hs]
  simp only [alternating_directional_derivative]

lemma integral_pairing_eq_zero_of_closed (C : AuxiliaryPolynomialBounds Y n) (hG : C.Num_100) (hm : C.FiberCountingMeasure) (hg : C.LocalSectionAxioms) {v : Y → Space_1 n}
    (wed_100 : C.Closed_1 v) : ∀ t ∈ period_condition_of_factorial_dvd C, ∫ x, exi_114 (v x) (t x) ∂C.μ = 0 := by
  rintro t ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  rw [integral_pairing_chart_lift C hG hm hg hs]
  have h := wed_100 O σ hs θ hθ j k
  simp only [Function.comp_apply, Pi.zero_apply, zero_mul, integral_zero] at h
  exact neg_eq_zero.mp h.symm

lemma closed_of_pairing_vanishes (C : AuxiliaryPolynomialBounds Y n) (hG : C.Num_100) (hm : C.FiberCountingMeasure) (hg : C.LocalSectionAxioms) {α : Y → Space_1 n}
    (hα : ∀ t ∈ period_condition_of_factorial_dvd C, ∫ x, exi_114 (α x) (t x) ∂C.μ = 0) : C.Closed_1 α := by
  intro O σ hs θ hθ j k
  have h := hα _ ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  rw [integral_pairing_chart_lift C hG hm hg hs] at h
  simp only [Function.comp_apply, Pi.zero_apply, zero_mul, integral_zero]
  rw [h, neg_zero]

lemma test_function_compact_support (h_loc_2874 : SecondDerivativeLinearity) {O : Set (Space_1 n)} (hO : IsOpen O) {θ : Space_1 n → ℂ}
    (hθ : analytic_on_domain_1 O θ) (j k : Fin n) :
    ContDiff ℝ ∞ (theta_coordinate_transform θ j k) ∧ HasCompactSupport (theta_coordinate_transform θ j k) ∧
      tsupport (theta_coordinate_transform θ j k) ⊆ O := by
  have hc : ∀ i : Fin n, analytic_on_domain_1 O (fun z => conj (directional_derivative θ z (drop_nonpos_of_zero_direction i))) := fun i =>
    (h_loc_2874.parts n O (fun _ => 1) (fun z => directional_derivative θ z (drop_nonpos_of_zero_direction i)) 0 hO contDiffOn_const
      (h_loc_2874.parts n O (fun _ => 1) θ (drop_nonpos_of_zero_direction i) hO contDiffOn_const hθ).2.2.2.1).2.1
  refine ⟨((hc j).1.smul contDiff_const).sub ((hc k).1.smul contDiff_const),
    ((hc j).2.1.smul_right (f' := fun _ => drop_nonpos_of_zero_direction k)).sub
      ((hc k).2.1.smul_right (f' := fun _ => drop_nonpos_of_zero_direction j)), ?_⟩
  refine (tsupport_sub _ _).trans (union_subset ?_ ?_)
  · exact (tsupport_smul_subset_left _ _).trans (hc j).2.2
  · exact (tsupport_smul_subset_left _ _).trans (hc k).2.2

lemma test_section_mem_lp (C : AuxiliaryPolynomialBounds Y n) (h_loc_2874 : SecondDerivativeLinearity) (hm : C.FiberCountingMeasure) (hg : C.LocalSectionAxioms) :
    ∀ t ∈ period_condition_of_factorial_dvd C, MemLp t 2 C.μ := by
  rintro t ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  obtain ⟨h1, h2, h3⟩ := test_function_compact_support h_loc_2874 hs.1 hθ j k
  have hl := hg.lift (Space_1 n) O σ (theta_coordinate_transform θ j k) hs h1 h2 h3
  exact (hm.cont (Space_1 n) _ (hg.smooth (Space_1 n) _ hl.1).1).2.1 _ 2 hl.2.1

lemma chart_factors_congr {g g' : Space_1 n → ℂ} {y : Space_1 n} (h : g =ᶠ[𝓝 y] g') : prime_factors_at_chart g y = prime_factors_at_chart g' y := by
  funext j
  simp only [prime_factors_at_chart, directional_derivative, h.fderiv_eq]

lemma analytic_on_domain_conj (h_loc_2874 : SecondDerivativeLinearity) {O : Set (Space_1 n)} (hO : IsOpen O) {θ : Space_1 n → ℂ}
    (hθ : analytic_on_domain_1 O θ) : analytic_on_domain_1 O (fun z => conj (θ z)) :=
  (h_loc_2874.parts n O (fun _ => 1) θ 0 hO contDiffOn_const hθ).2.1

lemma lifted_section_mem_lp (C : AuxiliaryPolynomialBounds Y n) (hm : C.FiberCountingMeasure) (hg : C.LocalSectionAxioms) (complex_function_pairing : C.DifferentialExactness) (h_loc_2874 : SecondDerivativeLinearity)
    {O : Set (Space_1 n)} {σ : Space_1 n → Y} (hs : C.evaluation_chart_condition O σ) {θ : Space_1 n → ℂ} (hθ : analytic_on_domain_1 O θ) :
    MemLp (C.parabolic_conjugation_integrality (C.lift O σ (fun z => conj (θ z)))) 2 C.μ ∧
      C.Closed_1 (C.parabolic_conjugation_integrality (C.lift O σ (fun z => conj (θ z)))) := by
  have hc := analytic_on_domain_conj h_loc_2874 hs.1 hθ
  have hl := hg.lift ℂ O σ (fun z => conj (θ z)) hs hc.1 hc.2.1 hc.2.2
  have hf := complex_function_pairing.parabolic_conjugation_integrality _ hl.1
  have hex := complex_function_pairing.exact _ hf.1
  exact ⟨(hm.cont (Space_1 n) _ (hg.smooth (Space_1 n) _ hex.1).1).2.1 _ 2 (hf.2 _ hl.2.1), hex.2⟩

lemma integral_pairing_local_test (C : AuxiliaryPolynomialBounds Y n) (hG : C.Num_100) (hm : C.FiberCountingMeasure) (hg : C.LocalSectionAxioms) (h_loc_2874 : SecondDerivativeLinearity)
    (h_loc_15793 : DirectionalDerivativeIdentities) {O : Set (Space_1 n)} {σ : Space_1 n → Y} (hs : C.evaluation_chart_condition O σ)
    {θ : Space_1 n → ℂ} (hθ : analytic_on_domain_1 O θ) (w : Y → Space_1 n) :
    ∫ x, exi_114 (C.parabolic_conjugation_integrality (C.lift O σ (fun z => conj (θ z))) x) (w x) ∂C.μ =
      conj (∫ y in O, ∑ j, w (σ y) j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j)) := by
  have := hG.borel
  have hc := analytic_on_domain_conj h_loc_2874 hs.1 hθ
  have hl := hg.lift ℂ O σ (fun z => conj (θ z)) hs hc.1 hc.2.1 hc.2.2
  have hmeas : MeasurableSet (σ '' O) := (hg.analytic_family_specialization_1 O σ hs).1.measurableSet
  have hae : (fun x => exi_114 (C.parabolic_conjugation_integrality (C.lift O σ (fun z => conj (θ z))) x) (w x)) =ᵐ[C.μ]
      (σ '' O).indicator (fun x => exi_114 (prime_factors_at_chart (fun z => conj (θ z)) (C.p x)) (w x)) := by
    filter_upwards [hm.ae_mem_relations] with x hx
    by_cases h_loc_13692 : x ∈ σ '' O
    · rw [Set.indicator_of_mem h_loc_13692, AuxiliaryPolynomialBounds.parabolic_conjugation_integrality, chart_factors_congr ((hl.2.2 x hx).1 h_loc_13692)]
    · rw [Set.indicator_of_notMem h_loc_13692, AuxiliaryPolynomialBounds.parabolic_conjugation_integrality, chart_factors_congr ((hl.2.2 x hx).2 h_loc_13692)]
      simp [prime_factors_at_chart, directional_derivative, exi_114]
  rw [integral_congr_ae hae, integral_indicator hmeas, (hm.analytic_family_specialization_1 ℂ O σ _ hs).1, ← integral_conj]
  refine setIntegral_congr_fun hs.1.measurableSet (fun y hy => ?_)
  have hst : ∀ v, directional_derivative (fun z => conj (θ z)) y v = conj (exists_real_invertible_intertwiner θ y v) :=
    fun v => (h_loc_15793.star n θ y v).2
  simp only [hs.2.2.2 y hy, exi_114, prime_factors_at_chart, hst, map_sum, map_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end measure_integral_identity

theorem measure_integral_identity : valuation_comparison_of_weighted_integral := by
  intro exists_map_of_projective_relations project n Y _ _ C ψ c a v b hG hψ h_loc_9247 ha height_ratio_le wed_100 hvc
  have hg : C.LocalSectionAxioms := exists_map_of_projective_relations.germ n Y C hG
  have hm : C.FiberCountingMeasure := exists_map_of_projective_relations.mass n Y C hG
  have complex_function_pairing : C.DifferentialExactness := exists_map_of_projective_relations.form n Y C hG
  obtain ⟨α, h_loc_3810, h_mem_2322, h_le_4205, h_analytic_3⟩ := project n Y C.μ ψ c (measure_integral_identity.period_condition_of_factorial_dvd C)
    a (hm.cont ℝ ψ hψ).1 (hm.ae_mem_relations.mono fun x hx => h_loc_9247 x hx)
    (measure_integral_identity.test_section_mem_lp C exists_map_of_projective_relations.second hm hg) ha
  refine ⟨α, h_loc_3810, measure_integral_identity.closed_of_pairing_vanishes C hG hm hg h_mem_2322, ?_, h_le_4205,
    h_analytic_3 v wed_100 (measure_integral_identity.integral_pairing_eq_zero_of_closed C hG hm hg hvc)⟩
  intro O σ hs θ hθ
  obtain ⟨hL, nonvanishing_on_closed_ball_of_frequently⟩ := measure_integral_identity.lifted_section_mem_lp C hm hg complex_function_pairing exists_map_of_projective_relations.second hs hθ
  have key := h_analytic_3 _ hL (measure_integral_identity.integral_pairing_eq_zero_of_closed C hG hm hg nonvanishing_on_closed_ball_of_frequently)
  rw [measure_integral_identity.integral_pairing_local_test C hG hm hg exists_map_of_projective_relations.second exists_map_of_projective_relations.first hs hθ,
    measure_integral_identity.integral_pairing_local_test C hG hm hg exists_map_of_projective_relations.second exists_map_of_projective_relations.first hs hθ] at key
  have commutator_of_weight_vector := (starRingEnd ℂ).injective key
  rw [height_ratio_le O σ hs θ hθ]
  simp only [Function.comp_apply] at commutator_of_weight_vector ⊢
  rw [commutator_of_weight_vector]

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
