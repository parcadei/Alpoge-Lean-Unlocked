import P.SharpConductorHypotheses_M17918
import P.BlockMatrixCommutatorEq_M23630

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.C
open estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20

theorem finite_condition_of_polynomial_extension : PolynomialExtensionAxioms → polynomial_relation_condition_70 := by
  intro o Γ D k hs hN hn _ _ _ _ hT hk hG hy _ p τ hp hτ
  have K := o.toNormalLevelSubgroup
  have s := binary_cubic_value_1.prime_specialization_of_uniformizer K o.auxiliary_polynomial_condition_5 o.polynomial_family_condition_6 o.polynomial_composition_condition (analytic_relation_fraction K (prime_linear_presentation_add K hs (algebraic_relation_of_cofinite_specializations 1))) hN (prime_linear_presentation_add K hn (algebraic_relation_of_cofinite_specializations 1)) hk hT hp hG hy hτ
  refine symplectic_similitude_restriction s fun z => exists_congr fun e => and_congr_right' (exists_congr fun χ => ⟨fun ⟨a, f, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, h_loc_20248, x, t, i, v1, v2, v3, le_mul_pow_succ_of_div_le⟩ =>
    ⟨a none, fun o => a (some o), f, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero none, fun o => triple_sub_one_mul_eq_zero (some o), u4, fun x t h => (h_loc_20248 x t h.1 h.2.1 h.2.2).imp_right fun w u => w u.1 u.2, x, t, ⟨v1, v2, v3⟩, i, le_mul_pow_succ_of_div_le⟩,
    fun ⟨a₀, a, f, u1, mem_subfield_of_algebraic_sequence, u0, triple_sub_one_mul_eq_zero, u4, h_loc_20248, x, t, v, i, le_mul_pow_succ_of_div_le⟩ => ⟨fun o => o.elim a₀ a, f, u1, mem_subfield_of_algebraic_sequence, Option.forall.2 ⟨u0, triple_sub_one_mul_eq_zero⟩, u4,
      fun x t h1 h2 h3 => (h_loc_20248 x t ⟨h1, h2, h3⟩).imp_right fun w i j => w (i, j), x, t, i, v.1, v.2.1, v.2.2, le_mul_pow_succ_of_div_le⟩⟩)

end ProjectiveVarieties_1.C
