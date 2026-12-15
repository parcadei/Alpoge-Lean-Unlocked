import P.IndependentResidueFamily_M00897
import P.ExistsLogHeightBoundAeval_M63374
set_option autoImplicit false
namespace UniformPoints_1.IntermediateFieldValuations_2.V
theorem aeval_map_subring (uniform_points_polynomial_bound_3 : UniformPoints_1.valuation_extension_condition_170) : UniformPoints_1.V.intermediate_field_valuation_principle_3 := ⟨_, fun _ => norm_sq_mul_pow_le_sum_of_squares rfl, fun _ _ _ _ _ _ _ _ _ _ _ ⟨n, hz, hs, _, top, _, base_change_morphism, h⟩ hu ⟨_, psi_cast_add, h'⟩ =>
  let ⟨p, θ, χ, p0, d, t, ⟨g, symmetric_shear_conjugation, a, b⟩, e⟩ := transcendence_basis_degree_estimate uniform_points_polynomial_bound_3 n hz hs top base_change_morphism (singleton_minor_iff_exists_multiplier.1 h).1 ((singleton_minor_iff_exists_multiplier.1 h).2 0) hu psi_cast_add (singleton_minor_iff_exists_multiplier.1 h').1 (singleton_minor_iff_exists_multiplier.1 h').2 rfl
  ⟨p, θ, χ, p0, d.trans (Nat.le_add_right _ _), t, ⟨g, symmetric_shear_conjugation, singleton_minor_iff_exists_multiplier.2 ⟨a.mono (Nat.le_add_left _ _), fun i => (b i).mono (Nat.le_add_left _ _)⟩⟩, e⟩⟩
end UniformPoints_1.IntermediateFieldValuations_2.V
