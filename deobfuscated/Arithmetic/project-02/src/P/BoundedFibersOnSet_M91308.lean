import Mathlib

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.rank_one_valuation_condition.ContinuousDifferentiability

open MeasureTheory Set

private theorem det_complex_smul_identity (c : ℂ) : (c • (1 : ℂ →L[ℝ] ℂ)).det = ‖c‖ ^ 2 := by
  have h : ((c • (1 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ c := by
    ext x
    simp
  rw [ContinuousLinearMap.det, h, ← Algebra.norm_apply, Algebra.norm_complex_apply,
    Complex.normSq_eq_norm_sq]

private theorem exists_injective_neighborhood_of_deriv_ne_zero {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hf : DifferentiableOn ℂ f V) {s : ℂ} (hs : s ∈ V) (hd : deriv f s ≠ 0) : ∃ W, IsOpen W ∧ s ∈ W ∧ W ⊆ V ∧ InjOn f W := by
  have h := (hf.analyticOnNhd hV s hs).hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  refine ⟨(h.toOpenPartialHomeomorph f).source ∩ V,
    (h.toOpenPartialHomeomorph f).open_source.inter hV,
    ⟨h.mem_toOpenPartialHomeomorph_source, hs⟩, inter_subset_right, ?_⟩
  have hi := (h.toOpenPartialHomeomorph f).injOn.mono (inter_subset_left (t := V))
  rwa [HasStrictFDerivAt.toOpenPartialHomeomorph_coe] at hi

private theorem lintegral_norm_deriv_sq_eq_image_volume {f : ℂ → ℂ} {V P : Set ℂ} (hV : IsOpen V)
    (hf : DifferentiableOn ℂ f V) (hP : MeasurableSet P) (h_loc_4065 : P ⊆ V) (hinj : InjOn f P) :
    ∫⁻ s in P, ENNReal.ofReal (‖deriv f s‖ ^ 2) = volume (f '' P) := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hP
    (f' := fun s => deriv f s • (1 : ℂ →L[ℝ] ℂ)) ?_ hinj]
  · refine lintegral_congr fun s => ?_
    rw [det_complex_smul_identity, abs_of_nonneg (sq_nonneg _)]
  · intro s hs
    exact (hf.differentiableAt (hV.mem_nhds (h_loc_4065 hs))).hasDerivAt.complexToReal_fderiv.hasFDerivWithinAt

theorem bounded_fibers_on_set {f : ℂ → ℂ} {V S : Set ℂ} {n : ℕ} (hV : IsOpen V)
    (hf : DifferentiableOn ℂ f V) (hS : MeasurableSet S) (h_mem_2400 : S ⊆ V)
    (hle : ∀ s ∈ S, ‖f s‖ ≤ 1)
    (com_102 : ∀ T : Finset ℂ, ↑T ⊆ S → (∀ s ∈ T, ∀ t ∈ T, f s = f t) → T.card ≤ n) :
    ∫⁻ s in S, ENNReal.ofReal (‖deriv f s‖ ^ 2) ≤ n * ENNReal.ofReal Real.pi := by
  classical
  have h_le_3771 : Measurable (deriv f) := measurable_deriv f
  set Z : Set ℂ := deriv f ⁻¹' {0} with int_109
  have h_exists_100 : MeasurableSet Z := h_le_3771 (measurableSet_singleton 0)
  set S₁ := S \ Z with hS₁
  have hW : ∀ s ∈ S₁, ∃ W, IsOpen W ∧ s ∈ W ∧ W ⊆ V ∧ InjOn f W := fun s hs =>
    exists_injective_neighborhood_of_deriv_ne_zero hV hf (h_mem_2400 hs.1) hs.2
  choose! W h_loc_22970 hWs hWV h_integrable_60 using hW
  obtain ⟨u, h_subset_95, huc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := S₁) (f := W)
    (fun s hs => mem_nhdsWithin_of_mem_nhds ((h_loc_22970 s hs).mem_nhds (hWs s hs)))
  obtain ⟨e, he⟩ := Set.countable_iff_exists_subset_range.mp huc
  set Q : ℕ → Set ℂ := fun m => if e m ∈ S₁ then W (e m) else ∅ with hQ
  have h_loc_1754 : ∀ m, IsOpen (Q m) := fun m => by
    by_cases h : e m ∈ S₁ <;> simp [Q, h, h_loc_22970]
  have h_le_5864 : ∀ m, Q m ⊆ V := fun m => by
    by_cases h : e m ∈ S₁ <;> simp [Q, h, hWV]
  have hQi : ∀ m, InjOn f (Q m) := fun m => by
    by_cases h : e m ∈ S₁ <;> simp [Q, h, h_integrable_60]
  set P : ℕ → Set ℂ := fun m => S₁ ∩ disjointed Q m with hP
  have h_loc_542 : ∀ m, MeasurableSet (P m) := fun m =>
    (hS.diff h_exists_100).inter (MeasurableSet.disjointed (fun m => (h_loc_1754 m).measurableSet) m)
  have hPQ : ∀ m, P m ⊆ Q m := fun m => inter_subset_right.trans (disjointed_subset Q m)
  have h_loc_14536 : ∀ m, P m ⊆ S := fun m => inter_subset_left.trans sdiff_subset
  have h_loc_13041 : Pairwise (Function.onFun Disjoint P) := fun a b hab =>
    ((disjoint_disjointed Q hab).mono inter_subset_right inter_subset_right)
  have hPi : ∀ m, InjOn f (P m) := fun m => (hQi m).mono (hPQ m)
  have hIm : ∀ m, MeasurableSet (f '' P m) := fun m =>
    (h_loc_542 m).image_of_continuousOn_injOn (hf.continuousOn.mono ((hPQ m).trans (h_le_5864 m))) (hPi m)
  have hcover : S ⊆ (S ∩ Z) ∪ ⋃ m, P m := by
    intro s hs
    by_cases hz : s ∈ Z
    · exact Or.inl ⟨hs, hz⟩
    · right
      have hs₁ : s ∈ S₁ := ⟨hs, hz⟩
      have : s ∈ ⋃ m, Q m := by
        obtain ⟨x, hx, hsx⟩ := mem_iUnion₂.mp (hcov hs₁)
        obtain ⟨m, rfl⟩ := he hx
        exact mem_iUnion.mpr ⟨m, by simp [Q, h_subset_95 hx, hsx]⟩
      rw [← iUnion_disjointed] at this
      obtain ⟨m, hm⟩ := mem_iUnion.mp this
      exact mem_iUnion.mpr ⟨m, hs₁, hm⟩
  have house_zero_2 : ∫⁻ s in S ∩ Z, ENNReal.ofReal (‖deriv f s‖ ^ 2) = 0 := by
    rw [setLIntegral_congr_fun (hS.inter h_exists_100) (g := fun _ => 0) (fun s hs => by
      have : deriv f s = 0 := hs.2
      simp [this]), lintegral_zero]
  have h_loc_7363 : ∀ α, ∑' m, (f '' P m).indicator 1 α ≤
      (n : ENNReal) * (Metric.closedBall (0 : ℂ) 1).indicator 1 α := by
    intro α
    by_cases hα : α ∈ Metric.closedBall (0 : ℂ) 1
    · rw [indicator_of_mem hα, Pi.one_apply, mul_one]
      refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
      set K := (Finset.range N).filter (fun m => α ∈ f '' P m) with hK
      have hsum : ∑ m ∈ Finset.range N, (f '' P m).indicator (1 : ℂ → ENNReal) α = K.card := by
        simp [indicator_apply, K]
      rw [hsum]
      have hK' : ∀ m ∈ K, ∃ s ∈ P m, f s = α := fun m hm => (Finset.mem_filter.mp hm).2
      choose! pt exists_ad_nilpotent_eigenvector_of_row_pairings hpf using hK'
      have hinj : InjOn pt K := by
        intro a ha b hb hab
        by_contra eva_108
        exact Set.disjoint_left.mp (h_loc_13041 eva_108) (exists_ad_nilpotent_eigenvector_of_row_pairings a ha) (hab ▸ exists_ad_nilpotent_eigenvector_of_row_pairings b hb)
      have hcard := com_102 (K.image pt)
        (by
          intro s hs
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hs
          exact h_loc_14536 m (exists_ad_nilpotent_eigenvector_of_row_pairings m hm))
        (by
          intro s hs t ht
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
          rw [hpf a ha, hpf b hb])
      rw [Finset.card_image_of_injOn hinj] at hcard
      exact_mod_cast hcard
    · have : ∀ m, (f '' P m).indicator (1 : ℂ → ENNReal) α = 0 := by
        intro m
        refine indicator_of_notMem (fun hm => hα ?_) _
        obtain ⟨s, hs, rfl⟩ := hm
        exact mem_closedBall_zero_iff.mpr (hle s (h_loc_14536 m hs))
      simp [this]
  calc ∫⁻ s in S, ENNReal.ofReal (‖deriv f s‖ ^ 2)
      ≤ ∫⁻ s in (S ∩ Z) ∪ ⋃ m, P m, ENNReal.ofReal (‖deriv f s‖ ^ 2) := lintegral_mono_set hcover
    _ ≤ (∫⁻ s in S ∩ Z, ENNReal.ofReal (‖deriv f s‖ ^ 2)) +
        ∫⁻ s in ⋃ m, P m, ENNReal.ofReal (‖deriv f s‖ ^ 2) :=
          lintegral_union_le _ _ _
    _ = ∑' m, volume (f '' P m) := by
        simp only [house_zero_2, zero_add]
        rw [lintegral_iUnion h_loc_542 h_loc_13041]
        exact tsum_congr fun m => lintegral_norm_deriv_sq_eq_image_volume hV hf (h_loc_542 m)
          ((hPQ m).trans (h_le_5864 m)) (hPi m)
    _ = ∫⁻ α, ∑' m, (f '' P m).indicator 1 α := by
        rw [lintegral_tsum fun m => (measurable_one.indicator (hIm m)).aemeasurable]
        exact tsum_congr fun m => (lintegral_indicator_one (hIm m)).symm
    _ ≤ ∫⁻ α, (n : ENNReal) * (Metric.closedBall (0 : ℂ) 1).indicator 1 α := lintegral_mono h_loc_7363
    _ = n * ENNReal.ofReal Real.pi := by
        rw [lintegral_const_mul _ (measurable_one.indicator Metric.isClosed_closedBall.measurableSet),
          lintegral_indicator_one Metric.isClosed_closedBall.measurableSet, Complex.volume_closedBall]
        simp [ENNReal.ofReal_one, ← ENNReal.ofReal_coe_nnreal]

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.rank_one_valuation_condition.ContinuousDifferentiability
