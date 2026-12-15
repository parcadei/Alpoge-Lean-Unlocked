import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)


namespace polynomial_property_of_differentiability

open MeasureTheory Set Filter Topology
open Hyperbolic_1 (Space_1 directional_derivative drop_nonpos_of_zero_direction analytic_on_domain_1)
open scoped ContDiff

theorem exists_smooth_local_primitive (hk : NormalLevelSubgroup) (hw : differential_data_analytic_condition) {n : ℕ} {B : Set (Space_1 n)} {w g : Space_1 n → ℂ}
    {v : Space_1 n → Space_1 n} (hB : IsOpen B) (hwk : directional_derivative_condition_1 B w v) (hg : ContDiffOn ℝ ∞ g B)
    (h_loc_6259 : ∀ ξ ∈ B, prime_factors_at_chart g ξ = v ξ) :
    ∃ f : Space_1 n → ℂ, ContDiffOn ℝ ∞ f B ∧ (∀ ξ ∈ B, prime_factors_at_chart f ξ = v ξ) ∧
      w =ᵐ[volume.restrict B] f := by
  have h_le_1496 : MeasurableSet B := hB.measurableSet
  have hgl : LocallyIntegrableOn g B volume := hg.continuousOn.locallyIntegrableOn h_le_1496
  have house_zero_2 : ∀ θ, analytic_on_domain_1 B θ → ∀ j,
      ∫ y in B, (fun y => w y - g y) y * directional_derivative θ y (drop_nonpos_of_zero_direction j) = 0 := by
    intro θ hθ j
    obtain ⟨-, -, -, hdt, -, h_arg_58⟩ := hk.second.parts n B g θ (drop_nonpos_of_zero_direction j) hB hg hθ
    have hpg : ∫ y in B, g y * directional_derivative θ y (drop_nonpos_of_zero_direction j) = -∫ y in B, directional_derivative g y (drop_nonpos_of_zero_direction j) * θ y := h_arg_58
    have hw1 : ∫ y in B, w y * directional_derivative θ y (drop_nonpos_of_zero_direction j) = -∫ y in B, v y j * θ y := hwk.2 θ hθ j
    have hK : IsCompact (tsupport fun z => directional_derivative θ z (drop_nonpos_of_zero_direction j)) := hdt.2.1.isCompact
    have h_le_6544 := hdt.2.2
    have hc : ContinuousOn (fun z => directional_derivative θ z (drop_nonpos_of_zero_direction j)) (tsupport fun z => directional_derivative θ z (drop_nonpos_of_zero_direction j)) :=
      hdt.1.continuous.continuousOn
    have ist_101 : IntegrableOn (fun y => w y * directional_derivative θ y (drop_nonpos_of_zero_direction j)) B := by
      refine IntegrableOn.of_forall_sdiff_eq_zero
        (s := tsupport fun z => directional_derivative θ z (drop_nonpos_of_zero_direction j)) ?_ h_le_1496 ?_
      · exact ((hwk.1.mono_set h_le_6544).integrableOn_isCompact hK).mul_continuousOn hc hK
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy.2]
    have ite_101 : IntegrableOn (fun y => g y * directional_derivative θ y (drop_nonpos_of_zero_direction j)) B := by
      refine IntegrableOn.of_forall_sdiff_eq_zero
        (s := tsupport fun z => directional_derivative θ z (drop_nonpos_of_zero_direction j)) ?_ h_le_1496 ?_
      · exact ((hgl.mono_set h_le_6544).integrableOn_isCompact hK).mul_continuousOn hc hK
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy.2]
    have e1 : ∫ y in B, (fun y => w y - g y) y * directional_derivative θ y (drop_nonpos_of_zero_direction j) =
        (∫ y in B, w y * directional_derivative θ y (drop_nonpos_of_zero_direction j)) - ∫ y in B, g y * directional_derivative θ y (drop_nonpos_of_zero_direction j) := by
      have := integral_sub ist_101 ite_101
      simp only [sub_mul] at this ⊢
      exact this
    have e2 : ∫ y in B, directional_derivative g y (drop_nonpos_of_zero_direction j) * θ y = ∫ y in B, v y j * θ y :=
      setIntegral_congr_fun h_le_1496 fun ξ hξ => by
        show prime_factors_at_chart g ξ j * θ ξ = v ξ j * θ ξ
        rw [h_loc_6259 ξ hξ]
    rw [e1, hw1, hpg, e2]
    ring
  obtain ⟨h, hh, hae⟩ := hw n B (fun y => w y - g y) hB (hwk.1.sub hgl) house_zero_2
  have han := ((hk.integral_of_derivation_valuation_bounds n B hB).1 h hh).1
  have h_loc_6867 : ContDiffOn ℝ ∞ h B := (han.contDiffOn hB.uniqueDiffOn).restrict_scalars ℝ
  refine ⟨fun y => g y + h y, hg.add h_loc_6867, fun ξ hξ => ?_, ?_⟩
  · have dg : DifferentiableAt ℝ g ξ := (hg.contDiffAt (hB.mem_nhds hξ)).differentiableAt (by simp)
    have is_homogeneous_det_1 : DifferentiableAt ℝ h ξ :=
      (h_loc_6867.contDiffAt (hB.mem_nhds hξ)).differentiableAt (by simp)
    have h0 : prime_factors_at_chart h ξ = 0 := (hk.first.integral_of_derivation_valuation_bounds n h ξ is_homogeneous_det_1).1 (han ξ hξ).differentiableAt
    funext j
    have := (hk.first.ring n g h ξ (drop_nonpos_of_zero_direction j) dg is_homogeneous_det_1).2.1
    show directional_derivative (fun z => g z + h z) ξ (drop_nonpos_of_zero_direction j) = v ξ j
    rw [this, ← h_loc_6259 ξ hξ]
    show prime_factors_at_chart g ξ j + prime_factors_at_chart h ξ j = prime_factors_at_chart g ξ j
    rw [h0]
    simp
  · filter_upwards [hae] with y hy
    show w y = g y + h y
    rw [← hy]
    ring

theorem evaluation_chart_integrability (hk : AnalyticLevelHypotheses) (hw : differential_data_analytic_condition) {n : ℕ} {Y : Type} [MeasurableSpace Y]
    [TopologicalSpace Y] (C : AuxiliaryPolynomialBounds Y n) (hC : C.Num_100) (u : Y → ℂ) (v : Y → Space_1 n)
    (wed_100 : C.BlockNormalForm v) (hu : ∀ O σ, C.evaluation_chart_condition O σ → directional_derivative_condition_1 O (u ∘ σ) (v ∘ σ)) (x : Y)
    (hx : x ∈ C.prime_quotient_substitution_relations) :
    ∃ (B : Set (Space_1 n)) (f : Space_1 n → ℂ), C.evaluation_chart_condition B (C.sec x) ∧ C.p x ∈ B ∧
      ContDiffOn ℝ ∞ f B ∧ (∀ ξ ∈ B, prime_factors_at_chart f ξ = v (C.sec x ξ)) ∧
      (u ∘ C.sec x) =ᵐ[volume.restrict B] f := by
  obtain ⟨⟨O, hO, h_loc_13692⟩, -⟩ := hC.sec x hx
  obtain ⟨g, hg⟩ := wed_100 x hx
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hg
  have hB : C.evaluation_chart_condition (O ∩ U) (C.sec x) :=
    ⟨hO.1.inter hUo, inter_subset_left.trans hO.2.1, hO.2.2.1.mono inter_subset_left,
      fun ξ hξ => hO.2.2.2 ξ hξ.1⟩
  obtain ⟨f, hf1, hf2, h_loc_17662⟩ := exists_smooth_local_primitive hk.toNormalLevelSubgroup hw hB.1 (hu _ _ hB)
    (fun ξ hξ => (hU ξ hξ.2).1.contDiffWithinAt) (fun ξ hξ => (hU ξ hξ.2).2)
  exact ⟨O ∩ U, f, hB, ⟨h_loc_13692, hxU⟩, hf1, hf2, h_loc_17662⟩

theorem prime_specialization_of_uniformizer : polynomial_relation_principle := by
  intro hk hw n Y _ _ C u v hC wed_100 hu
  have := hC.t2
  have := hC.second
  have := hC.borel
  have hG : C.LocalSectionAxioms := hk.germ n Y C hC
  have hM : C.FiberCountingMeasure := hk.mass n Y C hC
  choose! B f hB using evaluation_chart_integrability hk hw C hC u v wed_100 hu
  set u' : Y → ℂ := fun y => f y (C.p y) with hu'
  have key : ∀ x ∈ C.prime_quotient_substitution_relations, ∀ ξ ∈ B x, u' (C.sec x ξ) = f x ξ := by
    intro x hx ξ hξ
    obtain ⟨hS, -, hfc, -, hae⟩ := hB x hx
    have hpy : C.p (C.sec x ξ) = ξ := hS.2.2.2 ξ hξ
    have hy : C.sec x ξ ∈ C.prime_quotient_substitution_relations := by
      show C.p (C.sec x ξ) ∈ C.base
      rw [hpy]
      exact hS.2.1 hξ
    obtain ⟨hS', h_mem_824, h_cont_25, -, h_loc_1162⟩ := hB _ hy
    rw [hpy] at h_mem_824
    obtain ⟨T, hT, h_loc_3358, h_mem_1314⟩ := eventually_nhds_iff.1 ((hG.analytic_family_specialization_1 _ _ hS).2 ξ hξ)
    have h_loc_22970 : IsOpen (T ∩ B x ∩ B (C.sec x ξ)) := (h_loc_3358.inter hS.1).inter hS'.1
    have hWx : T ∩ B x ∩ B (C.sec x ξ) ⊆ B x := inter_subset_left.trans inter_subset_right
    have h1 : f (C.sec x ξ) =ᵐ[volume.restrict (T ∩ B x ∩ B (C.sec x ξ))] f x := by
      have a1 := ae_restrict_of_ae_restrict_of_subset
        (s := T ∩ B x ∩ B (C.sec x ξ)) inter_subset_right h_loc_1162
      have a2 := ae_restrict_of_ae_restrict_of_subset hWx hae
      filter_upwards [a1, a2, ae_restrict_mem h_loc_22970.measurableSet] with z h1 h2 hz
      rw [← h1, ← h2]
      simp only [Function.comp_apply]
      rw [hT z hz.1.1]
    have := Measure.eqOn_open_of_ae_eq h1 h_loc_22970 (h_cont_25.continuousOn.mono inter_subset_right)
      (hfc.continuousOn.mono hWx)
    show f (C.sec x ξ) (C.p (C.sec x ξ)) = f x ξ
    rw [hpy]
    exact this ⟨⟨h_mem_1314, hξ⟩, h_mem_824⟩
  have hloc : ∀ x ∈ C.prime_quotient_substitution_relations, u' ∘ C.sec x =ᶠ[𝓝 (C.p x)] f x := by
    intro x hx
    obtain ⟨hS, hxB, -⟩ := hB x hx
    filter_upwards [hS.1.mem_nhds hxB] with ξ hξ using key x hx ξ hξ
  refine ⟨u', ⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨hS, hxB, hfc, -⟩ := hB x hx
    exact (hfc.contDiffAt (hS.1.mem_nhds hxB)).congr_of_eventuallyEq (hloc x hx)
  · obtain ⟨hS, hxB, -, hgr, -⟩ := hB x hx
    show prime_factors_at_chart (u' ∘ C.sec x) (C.p x) = v x
    have e : prime_factors_at_chart (u' ∘ C.sec x) (C.p x) = prime_factors_at_chart (f x) (C.p x) := by
      funext j
      simp only [prime_factors_at_chart, Hyperbolic_1.directional_derivative, (hloc x hx).fderiv_eq (𝕜 := ℝ)]
    rw [e, hgr _ hxB, hG.sec_proj_eq_self x hx]
  · have hSo : ∀ x ∈ C.prime_quotient_substitution_relations, IsOpen (C.sec x '' B x) := fun x hx => (hG.analytic_family_specialization_1 _ _ (hB x hx).1).1
    obtain ⟨T, h_loc_10579, hme_102, hTU⟩ :=
      TopologicalSpace.isOpen_biUnion_countable C.prime_quotient_substitution_relations (fun x => C.sec x '' B x) hSo
    have hcov : C.prime_quotient_substitution_relations ⊆ ⋃ x ∈ T, C.sec x '' B x := by
      rw [hTU]
      intro x hx
      exact mem_biUnion hx ⟨C.p x, (hB x hx).2.1, hG.sec_proj_eq_self x hx⟩
    have hmeas : MeasurableSet (⋃ x ∈ T, C.sec x '' B x) :=
      (isOpen_biUnion fun x hx => hSo x (h_loc_10579 hx)).measurableSet
    have h1 : ∀ᵐ y ∂C.μ.restrict (⋃ x ∈ T, C.sec x '' B x), u' y = u y := by
      rw [ae_restrict_biUnion_iff (fun x => C.sec x '' B x) hme_102]
      intro x h_loc_6446
      have hx := h_loc_10579 h_loc_6446
      obtain ⟨hS, -, -, -, hae⟩ := hB x hx
      rw [(hM.ae_and_lintegral_image_chart _ _ hS).1 (fun y => u' y = u y)]
      filter_upwards [hae, ae_restrict_mem hS.1.measurableSet] with ξ h1 h2
      rw [key x hx ξ h2]
      exact h1.symm
    filter_upwards [hM.ae_mem_relations, (ae_restrict_iff' hmeas).1 h1] with y hy h
    exact h (hcov hy)

end polynomial_property_of_differentiability

theorem polynomial_property_of_differentiability : polynomial_relation_principle := by
  exact polynomial_property_of_differentiability.prime_specialization_of_uniformizer

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
