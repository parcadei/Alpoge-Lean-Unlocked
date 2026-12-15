import P.FieldRangeLeOfRatiosGenerate_M86899
import P.ExistsUniversalSupportPolynomial_M79042

set_option autoImplicit false
namespace UniformPoints_1.PrimeIdealExtensions

theorem uniform_points_polynomial_condition_1 : UniformPoints_1.subfield_generation_condition := fun _ _ _ _ _ _ _ _ => ⟨fun _ => minimal_relation_of_independent_eval, fun _ i => ⟨fun _ h p => le_antisymm
  (fun _ a => Ideal.mem_span_singleton.2 (gen i p h a)) ((Ideal.span_singleton_le_iff_mem _).2 h),
    fun n => ((RingHom.ker_isPrime _).exists_mem_prime_of_ne_bot n).imp fun _ q => ⟨q.1, q.2.irreducible⟩⟩⟩

end UniformPoints_1.PrimeIdealExtensions
