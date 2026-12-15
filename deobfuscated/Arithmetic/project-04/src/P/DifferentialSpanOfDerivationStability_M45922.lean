import P.ScaleDominates_M61470
import P.ValueDirectSumGeLogCard_M84011

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.IntermediateFieldSpan_1.C
open IntermediateField Set Module Submodule Filter

theorem differential_span_of_derivation_stability (uniform_points_of_matrix_condition : UniformPoints_1.C.period_growth_and_box_induction) (scaled_ratio_mem_valuation_subring : UniformBounds_1.number_field_analytic_bound_criterion) : UniformPoints_1.C.absolute_value_bound_statement := by
  intro k K _ _ _ _ fg g n e U τ valuation_ideal_data_of_condition _ g1 t0 ana_103 h
  refine value_direct_sum_ge_log_card scaled_ratio_mem_valuation_subring (c := 2 ^ (2 * (n + 2) ^ 2)) (by positivity) t0 ana_103 h (fun F _ _ _ _ d exi_145 g e d0 => ?_) n k le_rfl g e 1 0 1 0 one_pos one_pos le_rfl
    ((scaled_ratio_mem_valuation_subring k k K _ _).1 (by rw [pow_zero]; exact one_ne_zero)) (by simp) (fun i _ _ => ?_) fun z => (z rfl).elim
  · have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
    have f1 : UniformBounds_1.extension_valuation_condition F K := by
      obtain ⟨s, hs⟩ := fg
      have : (⊤ : IntermediateField k K) ≤ (adjoin F (s : Set K)).restrictScalars k := hs.ge.trans (adjoin_le_iff.2 (subset_adjoin F _))
      exact ⟨s, eq_top_iff.2 fun x _ => this IntermediateField.mem_top⟩
    have f2 : (span F (U : Set K)).FG := by
      obtain ⟨s, rfl⟩ := valuation_ideal_data_of_condition
      exact ⟨s, (span_span_of_tower k F _).symm⟩
    obtain ⟨F', ne, g', j, eventually_eq_of_equal_invariants, T, adjoint_relation_of_local_coordinates, j', derivation_coordinate_eq_sum, N, cn, b, l⟩ := uniform_points_of_matrix_condition F K f1 g d e d0 _ f2 (UniformBounds_1.DifferentialFieldExtensions.ideal_set_condition_mono g1 subset_span)
    have ad_intertwine_mul_vec : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 eventually_eq_of_equal_invariants.ne'
    refine ⟨F', ne, g', j, eventually_eq_of_equal_invariants, T / j, by positivity, ?_, j * j', Nat.mul_pos eventually_eq_of_equal_invariants derivation_coordinate_eq_sum, N, Nat.pos_of_ne_zero fun z => (Nat.mul_pos adjoint_relation_of_local_coordinates derivation_coordinate_eq_sum).not_ge (l.trans_eq (by rw [z, mul_zero])), b, ?_⟩
    · rintro E q t _ i0 ⟨i, rfl⟩
      have a := cn E q t i (Nat.pos_of_mul_pos_left i0)
      rw [← pow_mul, automorphism_pow_properties, UniformBounds_1.exi_111, span_span_of_tower] at a
      rw [Nat.cast_mul j, ← mul_assoc, div_mul_cancel₀ _ ad_intertwine_mul_vec, UniformBounds_1.exi_111, UniformBounds_1.exi_111]
      exact_mod_cast a
    · rw [Nat.cast_mul j, ← mul_assoc, div_mul_cancel₀ _ ad_intertwine_mul_vec]
      exact_mod_cast l.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
  · rw [Finset.Ico_self, Finset.prod_empty, one_mul, UniformBounds_1.exi_111, span_eq]
end UniformPoints_1.IntermediateFieldSpan_1.C
