import P.HasBoundedResidueWeight_M97865
import P.WeightedMatrixConditionDirectSum_M89923

open Filter
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1

theorem residue_class_condition_of_residue_weight (comm : has_bounded_residue_weight) (the_104 : residue_scale_condition) (exists_integral_tuple_of_valuation_bound : has_residue_weight) : even_theta_residue_shift_bound := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c t coordinate_coefficient_family N N' hc h_loc_10644 hunif h_le_634 h_loc_1758 h_le_3876 h_arg_7687
  obtain ⟨c', hc'⟩ := exists_integral_tuple_of_valuation_bound p W Dg S U lam m hU hI ok o ho ι c coordinate_coefficient_family N' hc h_loc_10644 hunif h_le_3876 h_arg_7687
  have hC := comm p W Dg S U lam m hU hI ok o ho ι N N' h_le_634 h_loc_1758 h_le_3876 h_arg_7687
  have hk := the_104 p W Dg S U lam m hU hI ok o ho ι c coordinate_coefficient_family N N' hc h_loc_10644 hunif h_le_634 h_loc_1758 h_le_3876 h_arg_7687
  refine ⟨c' + c', hc'.mono fun D hD => ?_⟩
  have e : transform_padic_unit D t⁻¹ = (transform_padic_unit D t)⁻¹ := by simp [transform_padic_unit]
  rw [e]
  exact PrimeMeasure_18.weighted_matrix_condition_direct_sum (Fact.out : p.Prime).ne_zero hC hk hD (transform_padic_unit D t)

end w_arith.AllDegreesForm_1.ExactFibreBounds
