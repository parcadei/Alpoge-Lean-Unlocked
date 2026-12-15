import P.ExistsSubstHomPreservingConstant_M19671
import P.IsIntegralOfPrimeLocalTests_M88208
set_option autoImplicit false
namespace UniformPoints_1.ValuationIntegrality_7

theorem ideal_tuple_iff : UniformPoints_1.coeff_mem_adjoin_and_nonzero_criterion := by
  intro k K _ _ _ _ fg ι _ _ _ _ τ y h F
  obtain ⟨a1, a2⟩ := polynomial_relation_over_algebraic_closure fg h F (UniformPoints_1.sum_sq_norm_inner_matrix_mul_vec_eq k y F) rfl
  exact ⟨a1, a2.trans ⟨fun ⟨c, c0, P, p, e⟩ => ⟨_, c, c0, P, ⟨p, rfl⟩, e⟩, fun ⟨_, c, c0, P, p, e⟩ => ⟨c, c0, P, p.1, e⟩⟩⟩

end UniformPoints_1.ValuationIntegrality_7
