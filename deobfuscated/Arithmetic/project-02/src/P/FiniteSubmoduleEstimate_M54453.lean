import P.FgAdjoinAndIsTranscendenceBasis_M40265

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical NNReal

theorem finite_submodule_estimate_2 : finite_submodule_hypothesis := by
  intro cl scaled_det_eq_of_mem_span definable_of_prime_presentations la partial_derivative_relations L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a i hd hf ha hz
  have le := hM.aev_100 i a (fun c => by rw [ha c, hM.ext]; exact hd c) hz
  choose s s1 s2 using hM.exists_at_valuation i
  have key : ∀ h, M.v i h ≤ 1 → M.red i (a (s (M.red i h))) = M.red i (a h) := fun h hh => by
    rw [hM.toCompatibleValuationReductions.witt_reduction_eq_iff ((le _).trans (s1 _)) ((le _).trans hh), ← map_sub]
    exact (le _).trans_lt ((hM.toCompatibleValuationReductions.witt_reduction_eq_iff (s1 _) hh).1 (s2 _))
  have mul_vec_eq_zero_of_det_ne_zero := fun y => (le _).trans (s1 y)
  have mul : ∀ y y', M.red i (a (s (y * y'))) = y * M.red i (a (s y')) + y' * M.red i (a (s y)) := fun y y' => by
    have := key _ (hM.toCompatibleValuationReductions.valuation_mul_le_one_1 (s1 y) (s1 y'))
    rwa [hM.reduce_prime_pow_mul i _ _ (s1 y) (s1 y'), a.leibniz, smul_eq_mul, smul_eq_mul, hM.residue_reduction_add i _ _
      (hM.toCompatibleValuationReductions.valuation_mul_le_one_1 (s1 y) (mul_vec_eq_zero_of_det_ne_zero y')) (hM.toCompatibleValuationReductions.valuation_mul_le_one_1 (s1 y') (mul_vec_eq_zero_of_det_ne_zero y)), hM.reduce_prime_pow_mul i _ _ (s1 y) (mul_vec_eq_zero_of_det_ne_zero y'),
      hM.reduce_prime_pow_mul i _ _ (s1 y') (mul_vec_eq_zero_of_det_ne_zero y), s2, s2] at this
  have algebraic_relation_of_cofinite_specializations : ∀ l : L, M.red i (a (s (algebraMap L _ l))) = 0 := fun l => by
    have h : M.v i (a (algebraMap Ω F (algebraMap L Ω l))) < 1 := by rw [ha, hM.ext]; exact hf l
    rw [← hM.map_algebra_map_eq_algebra_map_residue, key _ (by rw [hM.ext]; exact b.valuation_algebra_map_le_one l), (hM.ad_mul_vec_eq_zero_map i _ h.le).2 h]
  let δ : Derivation L (S.K i) (S.K i) := Derivation.mk'
    { toFun := fun y => M.red i (a (s y))
      map_add' := fun y y' => by
        have := key _ ((M.v i).map_add_le (s1 y) (s1 y'))
        rwa [hM.residue_reduction_add i _ _ (s1 y) (s1 y'), map_add, hM.residue_reduction_add i _ _ (mul_vec_eq_zero_of_det_ne_zero y) (mul_vec_eq_zero_of_det_ne_zero y'), s2, s2] at this
      map_smul' := fun l y => by simp [Algebra.smul_def, mul, algebraic_relation_of_cofinite_specializations] } mul
  have one : ∀ h, M.v i h ≤ 1 → M.red i (a h) = derivation_component M a i * (S.X i).D (M.red i h) := fun h hh => by
    have := congrArg (fun D : Derivation L (S.K i) (S.K i) => D (M.red i h))
      (cl.field_algebra_condition_10 L _ (S.X i).D δ _ (S.X i).hD)
    rw [← key h hh, derivation_component, ← key _ (hM.frame i).1, (hM.frame i).2]
    exact this
  refine ⟨one, fun n q hq => ?_⟩
  have z0 := (scaled_det_eq_of_mem_span.vertex L Ω F t ht X b S M hM.pre i).2.2
  have h1 : M.v i (X.D (a (M.z i)) / X.D (M.z i)) ≤ 1 := by
    rw [div_eq_inv_mul]
    exact (hM.aev_100 i (exists_finite_valuation_test X (X.D (M.z i))⁻¹) (by simp) (by simp [z0]) _).trans hz
  have h2 := (definable_of_prime_presentations L Ω F t ht hg X b S M hM).1 i _ hz
  rw [AnalyticLocalSection.cusp_norm_bounds, zpow_one] at h2
  obtain ⟨h3, h4⟩ := residue_algebra_map_mul hM (square_corner_bounds_int_cast n) (hM.toCompatibleValuationReductions.valuation_mul_le_one_1 h1 hq)
  rw [Algebra.smul_def, map_intCast, ← mul_assoc] at h3 h4
  rw [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, AnalyticLocalSection.cusp_norm_bounds, (((la Ω F X).2.2.2 d a ha).2 n _ q z0)]
  refine ⟨(M.v i).map_add_le ((le _).trans hq) h3, ?_⟩
  rw [hM.residue_reduction_add i _ _ ((le _).trans hq) h3, h4, hM.reduce_prime_pow_mul i _ _ h1 hq, h2, one _ hq]
  simp [coordinate_power_transform, exists_simple_lie_retract, (S.X i).hD, AnalyticLocalSection.cusp_norm_bounds, derivation_component, Algebra.smul_def, mul_assoc]

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
