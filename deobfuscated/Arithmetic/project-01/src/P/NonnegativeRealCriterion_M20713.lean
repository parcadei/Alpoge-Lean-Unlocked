import P.DisjointIndexBlocks_M18618
import P.MatrixFamilyPairingComm_M10674

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100

theorem nonnegative_real_criterion : finite_arithmetic_comparison := by
  intro X _ _ _ y z r e hr hd tendsto_inv_pow_at_top_zero he
  have exi_200 : isi_100 y ≤ e + r := (dist_triangle y z 0).trans (add_le_add hd hr.le)
  have q0 : 0 ≤ e ^ 2 / r := by positivity
  have sq := pow_le_pow_left₀ dist_nonneg hd 2
  rw [dist_sq_eq_symm_integral, hr] at sq
  refine (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_
  rw [dist_sq_eq_symm_integral, gauss_valuation_smul, bilinear_form_smul_left, hr, NNReal.coe_inv, NNReal.coe_ofNat]
  have cross : r / 4 * (e ^ 2 / r) ≤ (r - isi_100 y / 2) * (e ^ 2 / r) := mul_le_mul_of_nonneg_right (by linarith) q0
  rw [show r / 4 * (e ^ 2 / r) = e ^ 2 / 4 by field_simp] at cross
  nlinarith [sq_nonneg (r - isi_100 y), sq_nonneg (e ^ 2 / r)]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
