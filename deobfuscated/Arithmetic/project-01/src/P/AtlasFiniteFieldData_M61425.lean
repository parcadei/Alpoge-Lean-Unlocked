import P.BihomogeneousAtlasHypotheses_M32477
import P.ExistsRightInverseMinorBound_M97571

set_option autoImplicit false
theorem ProjectiveVarieties_1.D.atlas_finite_field_data : ProjectiveVarieties_1.D.BihomogeneousAtlasHypotheses → ProjectiveVarieties_1.D.finite_polynomial_stabilizer_of_cone_transform := fun o _ _ _ _ _ _ _ _ _ _ h => h.trans.elim fun _ => ProjectiveVarieties_1.D.mv_polynomial_continuity_condition.prime_specialization_of_uniformizer o.matrix_action_on_polynomial o.smooth_hypersurface_condition_1
