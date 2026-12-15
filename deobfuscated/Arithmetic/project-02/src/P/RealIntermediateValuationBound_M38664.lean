import P.GradedOperatorExpansion_M36065
import P.ExistsFiniteFiberOffExceptionalSet_M85140

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem real_intermediate_valuation_bound : principal_place_condition := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ
  obtain ⟨c0, h_le_1706, h_loc_24894, hxy⟩ := (hM.par β).2.2 hβ
  have v2 : M.v (S.adj_100 β).1 (M.par β) = b.1 c0 := by
    rw [← hM.ext (S.adj_100 β).1, ← hxy, map_mul, (K.coord L Ω F t hB X b S M hM _).2.2.1, mul_one]
  have nz : ∀ {c : Ω}, c ≠ 0 → b.1 c ≠ 0 := fun h => (map_ne_zero _).mpr h
  have sq : ∀ c, c ≠ 0 → 2 * eta_100 (b.1 c) = M.sum_nat_abs_coeff_le β → b.1 c ^ 2 = b.1 c0 := fun c hc h => by
    rw [AnalyticLocalSection.sum_nat_abs_coeff_le, v2, ← Nat.cast_two, ← matrix_bounds_of_pow] at h
    exact le_antisymm ((multiplier_le_iff (nz h_le_1706) (pow_ne_zero _ (nz hc))).mp h.ge)
      ((multiplier_le_iff (pow_ne_zero _ (nz hc)) (nz h_le_1706)).mp h.le)
  have mid : ∀ c, c ≠ 0 → 2 * eta_100 (b.1 c) = M.sum_nat_abs_coeff_le β → M.AdjointInvariantProjector b.1 β c := fun c hc h => by
    have c1 : b.1 c < 1 := by rwa [← sq c hc h, pow_lt_one_iff two_ne_zero] at h_loc_24894
    refine ⟨c1, fun _ => ?_⟩
    rw [v2, ← sq c hc h, pow_two]
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr (nz hc)) c1
  refine ⟨?_, mid, ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := hB.local_implicit_function_estimate c0 two_pos
    exact ⟨c, fun h => h_le_1706 (by simp [h]), by rw [AnalyticLocalSection.sum_nat_abs_coeff_le, v2, map_pow, matrix_bounds_of_pow, Nat.cast_two]⟩
  · rintro m m' ⟨c, hc, h1, h2⟩ ⟨c', hc', h_loc_21736, h2'⟩
    obtain ⟨m₀, -, hu⟩ := K.middle L Ω F t hB X b S M hM β c hc (mid c hc h1)
    exact (hu c m rfl h2).trans (hu c' m' ((pow_left_inj₀ zero_le zero_le two_ne_zero).mp
      ((sq c' hc' h_loc_21736).trans (sq c hc h1).symm)) h2').symm
  · rintro m ⟨c, hc, h1, h2, h3⟩
    refine ⟨c, hc, h1.trans ((K.coord L Ω F t hB X b S M hM β).2.2.2 hβ).2.symm, ?_, M.atlas_invariant_under_adjoint β ▸ h3⟩
    have cF : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
    have x0 : M.par β ≠ 0 := fun h => h2.local_factor_congruence (by rw [h, zero_div])
    rw [show M.par (S.adj_100 β) / algebraMap Ω F c = (c0 / c ^ 2) • (M.par β / algebraMap Ω F c)⁻¹ by
      rw [Algebra.smul_def, map_div₀, ← hxy, map_pow]
      field_simp]
    exact h2.exi_104.map_smul_of_threshold_family (by rw [map_div₀, map_pow, sq c hc h1, div_self (nz h_le_1706)])

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
