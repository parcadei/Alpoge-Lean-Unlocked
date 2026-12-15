import P.FiniteFamilyAndUniformBinaryImplicatio_M23792
import P.ExistsAdditiveBaseChange_M12365
import P.ApproximateTranslationWeightBound_M48846
import P.ThetaBoundSq_M42647
import P.IdealBoundOfPolynomialGrowth_M19516

namespace NumberFieldEmbeddings_1

theorem finite_condition_of_integer_ring (h : integer_ring_condition) : finite_family_and_uniform_binary_implications := by
  refine ⟨fun _ => exists_additive_base_change, fun ⟨e, C, pow_dvd_of_mem_sup_span⟩ => ?_, fun ⟨e, C, he, hC, pow_dvd_of_mem_sup_span⟩ => ?_⟩
  · obtain ⟨M, C', t, -⟩ := (h e C pow_dvd_of_mem_sup_span).1
    obtain ⟨D, -, p⟩ := number_field_computability_1
    exact ⟨ideal_bound_of_polynomial_growth theta_bound_sq t, fun g => ⟨_, (t g).1, (t g).2.1, fun d k z => ⟨_, _, p g _ d k _ _ (t g).1 (t g).2.1 z
      (t g).2.2 fun _ l => Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩, integer_ring_computability.1 (ideal_bound_of_polynomial_growth theta_bound_sq t)⟩
  · obtain ⟨M, C', hM, hC', t⟩ := (h e C pow_dvd_of_mem_sup_span).2 he hC
    exact ⟨ideal_condition_of_computable_bounds theta_bound_sq t hM hC', integer_ring_computability.2.1 (ideal_condition_of_computable_bounds theta_bound_sq t hM hC'),
      integer_ring_computability.2.2 M C' number_field_computability_1 hM hC' t⟩

end NumberFieldEmbeddings_1
