import P.CommonFormallyEtaleHypersurfaceChart_M76733

namespace w_arith.IntermediateFieldIndependence_2.FieldPointFunctor

theorem block_evaluation_bound (h1 : intermediate_field_independence_condition_3) (h2 : field_independence_condition_1) (h3 : intermediate_field_independence_condition_1) (h4 : uniform_polynomial_growth) (h5 : subobject_modular_independence_condition) (abv_100 : differential_continuity_of_boundary_growth)
    (h7 : extension_independence_condition) (h_loc_9582 : linear_independence_condition_9) (h_loc_102 : intermediate_field_independence_condition_2) (k : NormalLevelSubgroup) (b : derivation_scalar_integrality) :
    ring_independence_condition ∧ intermediate_field_independence_condition_4 ∧ relative_basis_condition ∧ intermediate_integrality_condition_1 :=
  have v := h3 k
  have f := h4 k v
  ⟨h1 k, h7 k b (h1 k) (h2 k) v f (h5 k f), h_loc_9582 k f (abv_100 k v f), h_loc_102 k v f⟩

end w_arith.IntermediateFieldIndependence_2.FieldPointFunctor
