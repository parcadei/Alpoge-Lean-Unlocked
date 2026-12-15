import P.ExplicitInequalities_M86570
import P.AnalyticAtMatrixOf_M60607
import P.IterateUpperBoundTriple_M05515
import P.ComputableDoubleSumRange_M16940

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open NumberFieldEmbeddings_1.Closed_1

theorem large_degree_power_bounds : CommonModulusApproximation_1 := fun e C => ⟨CommonModulusApproximation_1.computable_binary_prime_function, fun G hG he hC g d => by
  have : WeightedLevelRepresentation (jump_1 G) C := ⟨fun n d => (hC n d).trans (hG.le_jump_of_two_iterate_bounds _)⟩
  have : ArithmeticHypotheses (jump_1 G) e := @WeightedLevelRepresentation.bound _ e ⟨he⟩ hG
  have key := CommonModulusApproximation_1.prime_power_bound_le_jump (E := e) (C := C) hG.jump_1 g d
  rw [Function.iterate_succ_apply']
  exact key.trans (hG.jump_1.jump_1.le_jump_of_two_iterate_bounds _)⟩

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
