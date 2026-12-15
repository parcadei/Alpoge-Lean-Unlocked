import P.NumberFieldCoordinateConditions_M62711
import P.ContDiffClmApplyOfContDiff_M59309
set_option autoImplicit false

theorem CanonicalHeights_1.P.vanishing_of_monomial_relations : CanonicalHeights_1.irreducibility_polynomial_measure_condition := fun _ _ _ _ _ L h =>
  ⟨CanonicalHeights_1.P.filtered_span_condition.rel_index_bound_and_finite_cover (L := L) (lw := CanonicalHeights_1.exists_computable_theta_level L) (fun _ _ _ => rfl) h.ne h.add, fun k m => CanonicalHeights_1.P.filtered_span_condition.exists_level_compatible_map (L := L) (lw := CanonicalHeights_1.exists_computable_theta_level L) (fun _ _ _ => rfl) h.ne h.add k m⟩
