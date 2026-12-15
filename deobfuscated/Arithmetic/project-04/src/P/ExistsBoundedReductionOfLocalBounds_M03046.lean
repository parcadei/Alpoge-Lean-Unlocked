import P.ArithmeticProjectorData_M80563
import P.ExistsLinearCombinationWitness_M30056

set_option autoImplicit false
namespace UniformBounds_1.IntermediateAlgebras

theorem exi_110 (sub : UniformBounds_1.parabolic_automorphism_condition) (rat : UniformBounds_1.theta_valuation_condition) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) : UniformBounds_1.scalar_matrix_of_derivation_relations := by
  intro F K _ _ _ _ r ψ B μ δ gt exists_iterate_stable_prime_subset li top hδ
  obtain ⟨L, _, _, _, _, j, fr⟩ := exists_ring_model_of_product_independence.2 F K gt.1 (AlgebraicClosure F)
  obtain ⟨d, hd⟩ := exists_linear_combination_witness j fr.1 δ
  exact scalar_of_preserves_annihilator j fr.1 ((exists_ring_model_of_product_independence.1 F (AlgebraicClosure F) L K j gt.1 exists_iterate_stable_prime_subset fr).2.1 _ ψ li) top hδ hd fun ⟨K₀, t, tr, sum_vanishes_iff_on_uniqueness_sets⟩ => adjoin_transcendental_ne_top_of_general_type j sub rat gt fr.1 K₀ t tr sum_vanishes_iff_on_uniqueness_sets

end UniformBounds_1.IntermediateAlgebras
