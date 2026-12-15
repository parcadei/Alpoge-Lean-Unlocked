import P.TowerConstantsUnary_M67761
import P.PolynomialBoundSpec_M92281
import P.ThetaFrameEqPeriodFrameDiv_M15926
import P.GenericPointRelationSum_M24285

namespace NumberFieldEmbeddings_1

open w_arith.AbelianHeights_1.RealPolynomialCoordinates

theorem computable_uniform_bounds : (degree_growth_condition_4 core_dimension_bound ∧ polynomial_bound_condition_6 core_dimension_bound_1 ∧
      uniform_length_degree_bounds genus_bound_3 core_height_bound) ∧
    (Computable core_dimension_bound ∧ (Computable fun x : ℕ × ℕ × ℕ => core_dimension_bound_1 x.1 x.2.1 x.2.2) ∧
      Computable genus_bound_3 ∧ Computable₂ core_height_bound) ∧
    ∀ r, 5 ≤ r → (∀ g, core_dimension_bound g ≤ ack r (g + 5)) ∧ (∀ g N k, core_dimension_bound_1 g N k ≤ ack r (g + N + k + 5)) ∧
      (∀ g, genus_bound_3 g ≤ ack r (g + 5)) ∧ ∀ g M, core_height_bound g M ≤ ack r (g + M + 5) :=
  ⟨⟨polynomial_bound_spec, polynomial_parameter_spec, polynomial_pair_spec⟩, computable_auxiliary_bounds_2,
    fun _ => exists_ackermann_bounds⟩

end NumberFieldEmbeddings_1
