import P.IsHypersurfacePresentation_M09621
import P.ExistsBoundedAnnihilatorOfAeval_M98675

set_option autoImplicit false
namespace estimate_le_of_index_le.PrimitiveRecursion_2
open ConvexCoordinateChart

theorem prime_power_move_estimate : polynomial_support_condition_2 := by
  intro Γ ι _ κ _ n
  refine ⟨primrec_range_iff_ratio_closure.2 iterated_ratio_closure_zero, fun h => primrec_range_iff_ratio_closure.2 (iterated_ratio_closure_fin_val h), fun h => ⟨primrec_range_iff_ratio_closure.2 (primrec_range_iff_ratio_closure.1 h).opt, fun h' => primrec_range_iff_ratio_closure.2 ((primrec_range_iff_ratio_closure.1 h).fif_100 h'),
    fun h' => ⟨primrec_range_iff_ratio_closure.2 ((primrec_range_iff_ratio_closure.1 h).witt_filtration_finset_prod (primrec_range_iff_ratio_closure.1 h')), primrec_range_iff_ratio_closure.2 ((primrec_range_iff_ratio_closure.1 h).pol_100 (primrec_range_iff_ratio_closure.1 h'))⟩⟩, fun _ => .rfl,
    fun v => exists_polynomial_eval_sum_det (u := fun a => period_endomorphism_algebra.cd (v a).1) (v := fun a => period_endomorphism_algebra.cd (v a).2), fun w i h h' => ?_,
    fun v h => ⟨is_term_conditional_prod Primrec.succ h, (is_term_conditional_prod exi_101 h :), (is_term_conditional_prod thi_100 h :), fun v' h' => ?_, fun A h' => valuation_bound_mapped_linear_sum dependent_pair_germ_bound h' h⟩, _, Primrec.const 0, fun _ => rfl⟩
  · obtain ⟨g, p, q⟩ := valuation_bound_mapped_linear_sum (primrec_decoded_list_get 0) h h'
    exact ⟨g, p, fun a => (pullback_of_parameter_condition (period_endomorphism_algebra.cd ∘ w a) (i a)).trans (q a)⟩
  · obtain ⟨g, p, q⟩ := h
    obtain ⟨g', p', q'⟩ := h'
    exact ⟨_, Primrec.eq.comp p p', fun a => by rw [← q, ← q']; exact period_endomorphism_algebra.inj.eq_iff.symm⟩

end estimate_le_of_index_le.PrimitiveRecursion_2
