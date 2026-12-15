import P.DifferentialHeightData_M94968
import P.DifferentiableOnFderivApply_M96353
set_option autoImplicit false

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem differential_norm_property : cont_diff_on_of_complex_differentiable_on := fun _ _ _ _ _ _ _ _ f _ o d => contDiffOn_infty.2 fun n => exists_preimage_of_mem_degree_zero.analytic_on_nhd_of_line_differentiable o n f d

end ProjectiveVarieties_1.centralizes_rational_vector
