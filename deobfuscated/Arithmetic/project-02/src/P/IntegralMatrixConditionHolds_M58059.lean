import P.ExistsFiniteIterateRepresentatives_M08185
import P.FgAdjoinAndIsTranscendenceBasis_M40265

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical NNReal

theorem integral_matrix_condition_holds : integral_matrix_comparison := by
  intro cl ad scaled_det_eq_of_mem_span definable_of_prime_presentations L Ω F _ _ _ _ _ _ t ht hg X b S M hM
  refine ⟨fun c => ⟨(ad.mean L Ω t ht).residue b c, fun ⟨_, h⟩ => h.le⟩, fun _ _ _ => SquareCornerBounds.plane_interpolation_bound,
    fun _ _ _ _ h h' => ⟨h.add h', h.mul h'⟩, fun _ _ _ _ => residue_algebra_map_mul hM, fun i f g n hf hg => ?_,
    fun i _ s f h => (hM.toCompatibleValuationReductions.residue_sum_smul_2 s f h).symm, fun β n q => ?_, push_add M, push_single M, fun D₀ => ?_⟩
  · rw [hM.reduce_prime_pow_mul i _ _ hf (by simp [hg]), hM.toCompatibleValuationReductions.residue_zpow_1 hg]
  · obtain ⟨h1, -, h0⟩ := scaled_det_eq_of_mem_span.vertex L Ω F t ht X b S M hM.pre β.1
    have h2 := (h1 _ (hM.par β).1.2.1 fun c hc => by
      have := (hM.par β).2.1
      by_cases c0 : c = 0
      · simp [hc, c0, β.2.valuation_eq_exp_neg_order] at this
      · simp [hc, cl.field_algebra_condition L _ β.2 c c0] at this).2
    have h3 : M.v β.1 (X.D (M.par β) / X.D (M.z β.1)) = 1 := by
      rw [map_div₀, h2, div_self (by simpa using h0)]
    have h4 : q / X.D (M.par β) ^ n = q / X.D (M.z β.1) ^ n / (X.D (M.par β) / X.D (M.z β.1)) ^ n := by
      rw [div_zpow, div_div_div_cancel_right₀ (zpow_ne_zero _ h0)]
    have h5 := (definable_of_prime_presentations L Ω F t ht hg X b S M hM).1 β.1 _ (hM.par β).1.2.1
    rw [AnalyticLocalSection.cusp_norm_bounds, zpow_one] at h5
    rw [h4]
    refine ⟨by rw [map_div₀, map_zpow₀, h3, one_zpow, div_one, AnalyticLocalSection.complex_differentiable_iff_antilinear_zero], fun hq => ?_⟩
    rw [hM.toCompatibleValuationReductions.reduction_div_of_unit hq (by rw [map_zpow₀, h3, one_zpow]), hM.toCompatibleValuationReductions.residue_zpow_1 h3, h5]
    rfl
  · have : ∀ i, ∃ x, (M.sp x).1 = i ∧ M.sp x ∉ S.filtration_data_of_injective_cast ∧ x ∉ D₀ := fun i => by
      obtain ⟨P, hP, hP'⟩ := (S.unmarked_fiber_infinite cl.algebraic_field_condition_1 i).exists_notMem_finite
        ((D₀.image M.sp).finite_toSet.preimage (sigma_mk_injective (β := fun i => Place_1 L (S.K i)) (i := i)).injOn)
      obtain ⟨x, hx⟩ := hM.exists_strip_exp_power ⟨i, P⟩
      have hx : M.sp x = ⟨i, P⟩ := hx.elim id fun h => h.trans (S.not_mem_iff_fixed.1 hP)
      exact ⟨x, by rw [hx], hx ▸ hP, fun h => hP' (Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, h, hx⟩))⟩
    choose y h1 h2 h3 using this
    refine ⟨Finset.univ.image y, ⟨?_, by simpa using h2, fun i => ⟨y i, by simp, h1 i⟩⟩,
      Finset.disjoint_right.2 (by simpa using h3)⟩
    intro x hx x' hx' h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx'
    rw [← h1 i, h, h1 j]

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
