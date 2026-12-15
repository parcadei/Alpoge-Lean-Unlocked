import P.ArithmeticFunctionFamily_M32806
import P.ExistsNormLePolynomialOnCompactDomain_M87415
set_option autoImplicit false

namespace UniformBounds_1.PolynomialArithmetic_1

theorem exists_uniform_section_bound : UniformBounds_1.intermediate_ideal_condition_1 := fun _ _ _ _ _ _ U d h hd => ⟨finrank_pow_le_polynomial U d h hd, fun _ => (finrank_pow_le_polynomial U d h hd).elim fun _ w => exists_norm_le_polynomial_on_compact_domain w⟩

end UniformBounds_1.PolynomialArithmetic_1
