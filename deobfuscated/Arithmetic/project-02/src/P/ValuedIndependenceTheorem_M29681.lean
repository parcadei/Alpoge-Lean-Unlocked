import P.DisjointAverageNormDistBounds_M26994
import P.ExistsFiniteFiberOffExceptionalSet_M85140
import P.FgAdjoinAndIsTranscendenceBasis_M40265

namespace w_arith.IntermediateFieldIndependence_2.SubmoduleSystem

open Module uniform_ideal_estimate
open scoped Classical NNReal

theorem valued_independence_theorem : valuation_independence_reduction := by
  intro GradedFractionGenerators K L Ω F _ _ _ _ _ _ t ht X b S M hP β n q
  have cl := GradedFractionGenerators.has_100
  obtain ⟨f2, v1, v2, def_101⟩ := K.exists_finite_bihomogeneous_relations L Ω F t ht X b S M hP β
  have go := fun h => (K.finite_valuation_condition_8 L Ω F t ht X b S M hP β h).2
  generalize M.gen X β = g at *
  have symmetric_shear_conjugation : g ≠ 0 := fun h => by simp [h, AnalyticLocalSection.complex_differentiable_iff_antilinear_zero] at v1
  have e : ∀ i, q * g ^ n = q / X.D (M.z i) ^ n * (g / X.D (M.z i) ^ (-1 : ℤ)) ^ n := fun i => by
    have := zpow_ne_zero n (K.vertex L Ω F t ht X b S M hP i).2.2
    rw [zpow_neg_one, div_inv_eq_mul, mul_zpow]
    field_simp
  have elliptic_quotient_parameter : ∀ i, M.complex_differentiable_iff_antilinear_zero X (-1) i g = 1 → M.v i (q * g ^ n) = M.complex_differentiable_iff_antilinear_zero X n i q := fun i h => by
    rw [e i, map_mul, map_zpow₀, show M.v i _ = 1 from h, one_zpow, mul_one, AnalyticLocalSection.complex_differentiable_iff_antilinear_zero]
  have s0 := ((K.skel L S).2.2.1 β).1
  have u0 := div_ne_zero (show M.cusp_norm_bounds X (-1) g β.1 ≠ 0 from (hP.toCompatibleValuationReductions.valuation_eq_one_iff_red_ne_zero v1.le).1 v1) s0
  refine ⟨elliptic_quotient_parameter _ v1, elliptic_quotient_parameter _ v2, fun q0 x hx => ?_, _, zpow_ne_zero n u0, ?_, fun h => ?_, fun h => ?_⟩
  · rw [cl.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ q0 (zpow_ne_zero _ symmetric_shear_conjugation), x.valuation_exponent_zpow_1 cl.intermediate_field_polynomial_condition_holds_6 symmetric_shear_conjugation, f2 x hx]
  · rw [β.2.valuation_exponent_zpow_1 cl.intermediate_field_polynomial_condition_holds_6 u0, def_101, mul_zero]
  · rw [β.2.zpow_mem_and_val cl u0 def_101, β.2.transfer_of_surjective_reindexing cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 cl.field_algebra_condition cl.field_extension_condition_31 (c := 1) (by simpa using go h),
      one_zpow]
  · rw [e β.1, hP.reduce_prime_pow_mul _ _ _ h (by rw [map_zpow₀, show M.v _ _ = 1 from v1, one_zpow]), hP.toCompatibleValuationReductions.residue_zpow_1 v1,
      mul_assoc, ← mul_zpow, mul_div_cancel₀ _ s0]
    rfl

end w_arith.IntermediateFieldIndependence_2.SubmoduleSystem
