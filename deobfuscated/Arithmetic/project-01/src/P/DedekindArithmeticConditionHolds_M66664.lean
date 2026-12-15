import P.ExplicitInequalities_M86570
import P.AnalyticAtMatrixOf_M60607
import P.EquivariantPeriodAction_M91709

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set Eff_100 CategoryTheory AlgebraicGeometry

theorem dedekind_arithmetic_condition_holds_4 : dedekind_arithmetic_condition_71 := by
  intro K _ A e m c U t u hu k Z
  obtain ⟨X, h_mem_2487, is_unit_of_matrix_base_change, hact⟩ := dedekind_arithmetic_condition_71.uniform_bound_on_compact_flats hu Z
  obtain ⟨Y, hY⟩ := X.exists_relative_slope_measure
  refine ⟨Y, hY.period.trans h_mem_2487, fun a => ?_, fun σ a a' => ?_⟩
  · rw [ComplexTorusAction.mem_period_lattice_iff]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact is_unit_of_matrix_base_change ▸ (hY.mem_iff b).1 hb
    · intro h
      obtain ⟨l, rfl⟩ := Z.kernel a h
      refine ⟨(fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)), (hY.mem_iff _).2 ?_, ?_⟩
      · rw [is_unit_of_matrix_base_change]
        convert h using 2
        ext <;> simp [exists_kernel_vector_or_bounded_multiplier, chain_of_injective_reindexing]
      · ext <;> simp [exists_kernel_vector_or_bounded_multiplier, chain_of_injective_reindexing]
  · rw [hY.action_eq_iff_map_action_eq, PeriodCoverData.TranslatedFrame, ← hact, is_unit_of_matrix_base_change]
    exact ⟨fun h => (congrArg WittCoordinateLift.derivation_compatibility_of_realizations h).symm, fun h => WittCoordinateLift.ext h.symm⟩

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
