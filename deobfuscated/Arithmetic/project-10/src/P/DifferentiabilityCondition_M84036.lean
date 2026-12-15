module
public import P.ExistsAnnihilatorModPrincipal_M62182

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane CongruenceSubgroup Set
open scoped MatrixGroups ModularForm ENNReal

private noncomputable def complex_scalar_linear_map (c : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ

private lemma det_complex_mul (c : ℂ) : (complex_scalar_linear_map c).det = ‖c‖ ^ 2 := by
  simp [complex_scalar_linear_map, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]

private lemma of_real_abs_det_complex_mul (c : ℂ) :
    ENNReal.ofReal |(complex_scalar_linear_map c).det| = ‖c‖ₑ ^ 2 := by
  rw [det_complex_mul, abs_of_nonneg (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm]

private lemma has_fderiv_at_complex_deriv {g : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ g z) :
    HasFDerivAt g (complex_scalar_linear_map (deriv g z)) z := by
  have := h.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  convert this using 1
  ext
  simp [complex_scalar_linear_map]

private lemma exists_open_inj_on_of_deriv_ne_zero {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {z : ℂ} (hz : z ∈ U) (hd : deriv g z ≠ 0) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ InjOn g V := by
  have hs := ((hg.analyticAt (hU.mem_nhds hz)).hasStrictDerivAt).hasStrictFDerivAt_equiv hd
  refine ⟨_, (hs.toOpenPartialHomeomorph g).open_source, hs.mem_toOpenPartialHomeomorph_source, ?_⟩
  simpa using (hs.toOpenPartialHomeomorph g).injOn

private lemma exists_countable_injective_cover {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) :
    ∃ W : ℕ → Set ℂ, (∀ n, IsOpen (W n)) ∧ (∀ n, InjOn g (W n)) ∧
      {z ∈ U | deriv g z ≠ 0} ⊆ ⋃ n, W n := by
  classical
  have key : ∀ z, ∃ V : Set ℂ, IsOpen V ∧ InjOn g V ∧ (z ∈ U → deriv g z ≠ 0 → z ∈ V) := by
    intro z
    by_cases h : z ∈ U ∧ deriv g z ≠ 0
    · obtain ⟨V, hV, hzV, hi⟩ := exists_open_inj_on_of_deriv_ne_zero hU hg h.1 h.2
      exact ⟨V, hV, hi, fun _ _ => hzV⟩
    · exact ⟨∅, isOpen_empty, injOn_empty _, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose V hV hi hz using key
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable V hV
  obtain ⟨f, hf⟩ := countable_iff_exists_subset_range.mp hT
  refine ⟨fun n => V (f n), fun n => hV _, fun n => hi _, ?_⟩
  rintro z ⟨h_loc_11508, h_lt_573⟩
  have : z ∈ ⋃ i ∈ T, V i := hTU ▸ mem_iUnion.2 ⟨z, hz z h_loc_11508 h_lt_573⟩
  obtain ⟨i, h_mem_2404, hzi⟩ := mem_iUnion₂.1 this
  obtain ⟨n, rfl⟩ := hf h_mem_2404
  exact mem_iUnion.2 ⟨n, hzi⟩

theorem differentiability_condition_7 : complex_derivative_area_formula := by
  intro g U s hU hg hsU hs hC
  classical
  set C := {z ∈ U | deriv g z = 0} with h_loc_13171
  obtain ⟨W, h_loc_22970, h_integrable_60, h_cont_42⟩ := exists_countable_injective_cover hU hg
  set E := disjointed (fun n => (s \ C) ∩ W n) with hE
  have mem_of_coeff_mem : MeasurableSet C := hC.measurableSet
  have h_loc_3361 : ∀ n, MeasurableSet (E n) :=
    MeasurableSet.disjointed fun n => (hs.diff mem_of_coeff_mem).inter (h_loc_22970 n).measurableSet
  have h_subset_149 : ∀ n, E n ⊆ (s \ C) ∩ W n := disjointed_subset _
  have h_loc_5411 : Pairwise (Function.onFun Disjoint E) := disjoint_disjointed _
  have h_loc_21791 : ⋃ n, E n = s \ C := by
    rw [hE, iUnion_disjointed, ← inter_iUnion]
    exact inter_eq_left.2 fun z hz => h_cont_42 ⟨hsU hz.1, fun h => hz.2 ⟨hsU hz.1, h⟩⟩
  have h_loc_24041 : ∀ n, InjOn g (E n) := fun n => (h_integrable_60 n).mono fun z hz => (h_subset_149 n hz).2
  have hderiv : ∀ n, ∀ z ∈ E n, HasFDerivWithinAt g (complex_scalar_linear_map (deriv g z)) (E n) z :=
    fun n z hz => (has_fderiv_at_complex_deriv
      (hg.differentiableAt (hU.mem_nhds (hsU (h_subset_149 n hz).1.1)))).hasFDerivWithinAt
  have h_measurable_3 : ∀ n, MeasurableSet (g '' E n) :=
    fun n => measurable_image_of_fderivWithin (h_loc_3361 n) (hderiv n) (h_loc_24041 n)
  set N : ℂ → ℝ≥0∞ := fun w => ∑' n, (g '' E n).indicator 1 w with hN
  have h_loc_4948 : Measurable N := Measurable.tsum fun n => measurable_one.indicator (h_measurable_3 n)
  have h_loc_13536 : volume (g '' (s ∩ C)) = 0 :=
    ((hC.mono inter_subset_right).image g).measure_zero _
  have h_loc_18314 : ∀ w, w ∉ g '' (s ∩ C) → ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞) = N w := by
    intro w hw
    have hA : s ∩ g ⁻¹' {w} = ⋃ n, E n ∩ g ⁻¹' {w} := by
      rw [← iUnion_inter, h_loc_21791]
      ext z
      simp only [mem_inter_iff, mem_sdiff, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨hzs, hzw⟩
        exact ⟨⟨hzs, fun hzC => hw ⟨z, ⟨hzs, hzC⟩, hzw⟩⟩, hzw⟩
      · rintro ⟨⟨hzs, _⟩, hzw⟩
        exact ⟨hzs, hzw⟩
    have hsub : ∀ n, (E n ∩ g ⁻¹' {w}).Subsingleton := fun n x hx y hy =>
      h_loc_24041 n hx.1 hy.1 (by rw [show g x = w from hx.2, show g y = w from hy.2])
    have hmeas : ∀ n, MeasurableSet (E n ∩ g ⁻¹' {w}) := fun n => (hsub n).finite.measurableSet
    rw [hA, ← Measure.count_apply (MeasurableSet.iUnion hmeas),
      measure_iUnion (fun i j hij => (h_loc_5411 hij).mono inter_subset_left inter_subset_left) hmeas]
    refine tsum_congr fun n => ?_
    rw [Measure.count_apply (hmeas n)]
    by_cases hwn : w ∈ g '' E n
    · obtain ⟨z, hz, rfl⟩ := hwn
      rw [indicator_of_mem (mem_image_of_mem g hz), (hsub n).eq_singleton_of_mem ⟨hz, rfl⟩,
        encard_singleton]
      simp
    · rw [indicator_of_notMem hwn]
      have : E n ∩ g ⁻¹' {w} = ∅ := eq_empty_iff_forall_notMem.2 fun z hz => hwn ⟨z, hz.1, hz.2⟩
      simp [this]
  have hae : (fun w => ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞)) =ᵐ[volume] N := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h_loc_13536] with w hw using h_loc_18314 w hw
  refine ⟨h_loc_4948.aemeasurable.congr hae.symm, ?_⟩
  rw [lintegral_congr_ae hae, lintegral_tsum fun n => (measurable_one.indicator (h_measurable_3 n)).aemeasurable]
  simp_rw [lintegral_indicator_one (h_measurable_3 _)]
  have hs' : ∫⁻ z in s, ‖deriv g z‖ₑ ^ 2 = ∫⁻ z in s \ C, ‖deriv g z‖ₑ ^ 2 :=
    setLIntegral_congr (sdiff_ae_eq_self.2 ((hC.mono inter_subset_right).measure_zero _)).symm
  rw [hs', ← h_loc_21791, lintegral_iUnion h_loc_3361 h_loc_5411]
  refine tsum_congr fun n => ?_
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume (h_loc_3361 n) (hderiv n) (h_loc_24041 n)]
  simp_rw [of_real_abs_det_complex_mul]

end Corollaries_1
