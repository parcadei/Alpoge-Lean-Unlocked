import P.ShafarevichOfFieldBounds_M99734
import P.ScaledBallMeanLeIntegral_M96102

theorem ProjectiveVarieties_1.L.intermediate_field_condition_of_valuation : ProjectiveVarieties_1.C.SharpConductorHypotheses → ProjectiveVarieties_1.L.dedekind_height_condition_2 → ProjectiveVarieties_1.L.dedekind_integrality_condition_6 := fun o _ =>
  ⟨fun s => (1 + s.factorial + 2 + 1) * 4, ((o.primitive_recursive _ _).2 (Computable.succ.comp ((o.primitive_recursive _ _).2 ((o.primitive_recursive _ _).2
    (Computable.const 1) ((o.primitive_recursive _ _).2 Computable.id Computable.id).2.2.2).1 (Computable.const 2)).1)
      (Computable.const 4)).2.1, fun s _ _ _ _ _ _ _ _ p => ProjectiveVarieties_1.L.is_admissible_complex_tuple.prime_specialization_of_uniformizer o.hull s p⟩
