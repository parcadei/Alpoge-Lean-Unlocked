import P.WeightedIrreducibilityBounds_M55354
import P.ScaledMulMemFiltration_M16758

set_option autoImplicit false
namespace UniformPoints_1.EffectiveValuation
theorem lie_102 (arithmetic_analytic_parametrization_base_change : SmoothHypersurfaces_1.EffectiveForm_1.primrec_computable_arithmetic_closure) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) : UniformPoints_1.intermediate_field_valuation_extension_property := by
  refine ⟨fun s => s * (s * (s + 1)) ^ s, ((arithmetic_analytic_parametrization_base_change id _).2 Computable.id ((arithmetic_analytic_parametrization_base_change _ id).2 ((arithmetic_analytic_parametrization_base_change id _).2 Computable.id Computable.succ).2.1 Computable.id).2.2.1).2.1, fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D exists_valuation_comparison_family hs ι _ x l u b J exists_witness_of_auxiliary_minor y _ j eventually_eq_of_equal_invariants t mt t' mt'
  have p := UniformBounds_1.ValuationSupport_2.coordinate_pow_mem_of_homogeneous_system.1 exists_witness_of_auxiliary_minor.2.2.1
  have f := fun m => (uniform_algebra_bounds_of_dehomogenization k K fg σ z D exists_valuation_comparison_family m).1
  by_cases exi_122 : x b = 0
  · exact exists_quartic_duplication_matrix f hs exists_witness_of_auxiliary_minor.2.2.2 (mul_ne_zero exists_witness_of_auxiliary_minor.2.1 one_ne_zero) (p none) (fun i => by simp [y, exi_122]) eventually_eq_of_equal_invariants mt mt'
  · refine exists_quartic_duplication_matrix f hs exists_witness_of_auxiliary_minor.2.2.2 (mul_ne_zero exists_witness_of_auxiliary_minor.2.1 exi_122) (p (some b)) (fun i => ?_) eventually_eq_of_equal_invariants mt mt'
    rw [mul_assoc, mul_div_cancel₀ _ exi_122]
    exact p (some (J i))
end UniformPoints_1.EffectiveValuation
