import P.IterateGrowthBounds_M33989
import P.IsTranscendenceBasisSumElim_M75217
import P.PointedExtensionBound_M03145
set_option autoImplicit false
namespace UniformPoints_1.ValuationIntegrality_7.W
open UniformPoints_1.W UniformBounds_1

theorem intermediate_valuation_of_ideal_extension (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) : UniformPoints_1.W.bounded_correspondence_of_valuation_approximation := by
  refine ⟨fun s => (s + 1) * ((s * (s + 1)) ^ s + 1), fun s => has_normalized_inverse_data.mono (j := 5) (.mul (.resolution_step_of_smooth .measure_singleton_eq_zero) (.resolution_step_of_smooth (.pow (.mul .measure_singleton_eq_zero (.resolution_step_of_smooth .measure_singleton_eq_zero)) .measure_singleton_eq_zero))), ?_⟩
  intro s k K _ _ _ _ fg σ _ _ z D exists_valuation_comparison_family ι _ x top hs l u ⟨_, u0, g_of_lefschetz_and_symmetric_operators, compact_chart_density_gluing⟩ t _ w hw dep
  obtain ⟨A, exists_preimage_of_mem_degree_zero, d, e⟩ := exists_quartic_duplication_matrix (n := Fintype.card σ) (s := s) x top (by rw [← exists_valuation_comparison_family.tb.cardinalMk_eq_trdeg, Cardinal.mk_fintype]) (fun b exi_122 =>
    ⟨ThetaAdditionLaw D (l * b), u ^ b, pow_ne_zero _ u0, (uniform_algebra_bounds_of_dehomogenization k K fg σ z D exists_valuation_comparison_family _).1, compact_chart_density_gluing b exi_122, fun τ _ y a hy ha => mem_valuation_submodule_iff.2 fun O hO => by
      have evr_100 := (UniformPoints_1.ValuationIntegrality_7.pointed_extension_bound (b := x) (O := O)).1 le_rfl
      rw [mul_comm l, mul_comm (u ^ b)]
      refine ((g_of_lefschetz_and_symmetric_operators O hO).pow b).smul ?_
      rw [inv_pow, mul_inv_le_iff₀ (pow_pos (zero_lt_one.trans_le evr_100.1) _), one_mul, map_prod]
      refine (Finset.prod_le_prod' fun i _ => (map_pow _ _ _).trans_le (pow_le_pow_left₀ zero_le (UniformPoints_1.ValuationIntegrality_7.valuation_span_le O hO.2 evr_100.2 (hy i)) _)).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ evr_100.1 ha⟩) w hw dep
  refine ⟨A, exists_preimage_of_mem_degree_zero, d.trans (Nat.mul_le_mul (by omega) (Nat.succ_le_succ ?_)), e⟩
  rcases Nat.eq_zero_or_pos s with rfl | p
  · rw [Nat.le_zero.1 hs]
  · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _).trans (Nat.pow_le_pow_right (Nat.mul_pos p s.succ_pos) hs)

end UniformPoints_1.ValuationIntegrality_7.W
