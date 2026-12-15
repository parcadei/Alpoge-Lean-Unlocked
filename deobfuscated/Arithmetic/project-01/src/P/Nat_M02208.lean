import P.RationalBoxApproximation_M48317
import P.IsTranscendenceBasisSumElim_M42163
set_option autoImplicit false

theorem CanonicalHeights_1.P.fin (hul : CanonicalHeights_1.house_bound_condition) : CanonicalHeights_1.complex_family_condition := by
  intro g I G _ _ e Λ u H ϑ y f
  obtain ⟨c, group_action_of_lie_data⟩ := CanonicalHeights_1.P.Mie_100.both f.base.exists_kernel_vector_or_bounded_multiplier.1 f.base.exists_kernel_vector_or_bounded_multiplier.2 f.base.exists_theta_mem_mul_with_smul_identity f.base.ker f.base.tor
  refine ⟨fun R hR => ⟨fun K submodule_size_bound two => ?_, fun l analytic_at_of_local_condition => ?_⟩, ?_⟩
  · obtain ⟨U, N, is_compatible_lie_extension, hU, h⟩ := hul g G e Λ u f.base I H y K ⟨ϑ, f.aeval_mem_span_of_quotient_span, f.ne, f.val⟩
    exact group_action_of_lie_data K U N is_compatible_lie_extension hU (fun z a m => ⟨fun p => submodule_size_bound ((h z a m).1 p), (h z a m).2⟩) two
  · rw [c l analytic_at_of_local_condition.ne']
    exact Nat.cast_le.2 (Nat.pow_le_pow_right analytic_at_of_local_condition hR)
  · rw [c 2 two_ne_zero, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
