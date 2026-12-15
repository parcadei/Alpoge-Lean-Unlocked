import P.FieldRangeLeOfRatiosGenerate_M86899
import P.ExistsIntermediateFieldWithIndepGenera_M97091

set_option autoImplicit false
namespace UniformPoints_1.RecursiveDegreeBounds
theorem uniform_points_of_torsion_orbit_sum (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) : UniformPoints_1.dominance_of_smooth_homogeneous_hypersurfaces := by
  intro k _ _ _ N σ δ F h3 hσ l h s
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h3
  obtain ⟨L, _, _, ξ, e, g, ind⟩ := gen (by omega) h s
  obtain ⟨a, a1, a2, a3⟩ := smooth_exterior_expression (k := k) hσ ξ
  obtain ⟨q, u, D, f, exists_valuation_comparison_family, pair_eq_code_of_equality, r⟩ := prime_quotient_substitution_relations h s exists_homogeneous_of_bounded_polynomial l ((e F).2 fun _ x => x) g ind _ rfl
  exact ⟨L, inferInstance, inferInstance, ξ, a, _, _, e, a1, a2, congrArg _ a3.symm, q, _, u, D, 1, f, exists_valuation_comparison_family.tb,
    Matrix.ext fun i j => (exists_valuation_comparison_family.dual i j).trans Matrix.one_apply.symm, Nat.one_pos, by omega, pair_eq_code_of_equality, r⟩
end UniformPoints_1.RecursiveDegreeBounds
