import Mathlib
import P.CubicConstantCoeff_M39309
import P.MulMemLatticeIffSmulEqZero_M52327
import P.BoundedEliminantAdd_M94408
import P.WeierstrassMapAdditive_M72305
import P.WeierstrassFieldConditionHolds_M29465
import P.WeierstrassArithmeticLaw_M59705

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.G.WeierstrassExtensions

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem marked_label_algebra_map (analytic_at_of_local_condition : algebraicClosure ℚ ℂ) :
    (residue_matrix_condition_6.MarkedLabel analytic_at_of_local_condition).map (algebraMap (algebraicClosure ℚ ℂ) ℂ) =
      residue_matrix_condition_6.MarkedLabel (algebraMap (algebraicClosure ℚ ℂ) ℂ analytic_at_of_local_condition) := by
  ext <;> simp [residue_matrix_condition_6.MarkedLabel, residue_matrix_condition_6.exists_adjoin_generator_smul_sq]

theorem elliptic_algebra_condition : EllipticFunctionArithmetic.G.weierstrass_arithmetic_hypothesis := by
  intro l L hl hc w N hN hw L' hL'
  obtain ⟨analytic_at_of_local_condition, rfl⟩ : ∃ analytic_at_of_local_condition : algebraicClosure ℚ ℂ, algebraMap (algebraicClosure ℚ ℂ) ℂ analytic_at_of_local_condition = l :=
    ⟨⟨l, mem_algebraicClosure_iff.2 hl⟩, rfl⟩
  set ι := algebraMap (algebraicClosure ℚ ℂ) ℂ with h_arg_7691
  obtain ⟨m, h_inj_166, h_arg_9908⟩ := residue_matrix_condition_6.C.weierstrass_arithmetic_law (algebraicClosure ℚ ℂ) ℂ ι analytic_at_of_local_condition
  have hfin := period_point_torsion_of_multiple_mem_lattice (ι analytic_at_of_local_condition) L hc w N hN hw
  have adj_101 : ∃ adjoint_relation_of_local_coordinates : (residue_matrix_condition_6.MarkedLabel analytic_at_of_local_condition).toAffine.Point, m adjoint_relation_of_local_coordinates = period_point L (ι analytic_at_of_local_condition) w := by
    cases hT : period_point L (ι analytic_at_of_local_condition) w with
    | zero => exact ⟨0, map_zero m⟩
    | some x y h =>
      have h_loc_11950 : addOrderOf (Point.some x y h : (residue_matrix_condition_6.MarkedLabel (ι analytic_at_of_local_condition)).toAffine.Point) ≠ 0 := by
        rw [← hT]
        exact (addOrderOf_pos_iff.2 hfin).ne'
      obtain ⟨hx, hy⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_algebraic_relation (ι analytic_at_of_local_condition) hl x y h h_loc_11950
      obtain ⟨x0, rfl⟩ : ∃ x0 : algebraicClosure ℚ ℂ, ι x0 = x :=
        ⟨⟨x, mem_algebraicClosure_iff.2 hx⟩, rfl⟩
      obtain ⟨frame_residual, rfl⟩ : ∃ frame_residual : algebraicClosure ℚ ℂ, ι frame_residual = y :=
        ⟨⟨y, mem_algebraicClosure_iff.2 hy⟩, rfl⟩
      have h0 : (residue_matrix_condition_6.MarkedLabel analytic_at_of_local_condition).toAffine.Nonsingular x0 frame_residual := by
        refine (WeierstrassCurve.Affine.map_nonsingular (residue_matrix_condition_6.MarkedLabel analytic_at_of_local_condition).toAffine ι.injective x0 frame_residual).1 ?_
        convert h using 2
        exact marked_label_algebra_map analytic_at_of_local_condition
      obtain ⟨h', e⟩ := h_arg_9908 x0 frame_residual h0
      exact ⟨_, e⟩
  obtain ⟨adjoint_relation_of_local_coordinates, adj_101⟩ := adj_101
  have h_loc_12523 : IsOfFinAddOrder adjoint_relation_of_local_coordinates := by
    rw [← addOrderOf_pos_iff, ← addOrderOf_injective m h_inj_166, adj_101, addOrderOf_pos_iff]
    exact hfin
  have : Finite (AddSubgroup.zmultiples adjoint_relation_of_local_coordinates) := h_loc_12523.finite_zmultiples
  have wed_100 := (residue_matrix_condition_6.F.weierstrass_field_condition_holds_2 (algebraicClosure ℚ ℂ) ℂ ι analytic_at_of_local_condition m h_arg_9908
    (AddSubgroup.zmultiples adjoint_relation_of_local_coordinates)).2.2.2.2
  rw [AddMonoidHom.map_zmultiples, adj_101] at wed_100
  have h_mem_1872 : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h1 := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_zeta_property_1 (ι analytic_at_of_local_condition) L L' hc h_mem_1872
  rw [marked_label_span_eq_zmultiples (ι analytic_at_of_local_condition) L L' hc w hL'] at h1
  have h_loc_2947 : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L' (residue_matrix_condition_6.exists_adjoin_generator_smul_sq (ι analytic_at_of_local_condition)) = (residue_matrix_condition_6.g analytic_at_of_local_condition (AddSubgroup.zmultiples adjoint_relation_of_local_coordinates)).map ι := by
    rw [h1]
    convert wed_100 using 2
  have c1 := congrArg (fun p : ℂ[X] => p.coeff 1) h_loc_2947
  have c0 := congrArg (fun p : ℂ[X] => p.coeff 0) h_loc_2947
  simp only [coeff_map, (cubic_constant_coeff L' _).1, (cubic_constant_coeff L' _).2] at c1 c0
  have ha : residue_matrix_condition_6.exists_adjoin_generator_smul_sq (ι analytic_at_of_local_condition) = ι (residue_matrix_condition_6.exists_adjoin_generator_smul_sq analytic_at_of_local_condition) := by simp [residue_matrix_condition_6.exists_adjoin_generator_smul_sq]
  rw [ha] at c1 c0
  set bracket_quadratic_form_le := (residue_matrix_condition_6.g analytic_at_of_local_condition (AddSubgroup.zmultiples adjoint_relation_of_local_coordinates)).coeff 1
  set q0 := (residue_matrix_condition_6.g analytic_at_of_local_condition (AddSubgroup.zmultiples adjoint_relation_of_local_coordinates)).coeff 0
  have hg2 : L'.g₂ = ι (4 * (residue_matrix_condition_6.exists_adjoin_generator_smul_sq analytic_at_of_local_condition ^ 2 / 3 - bracket_quadratic_form_le)) := by
    simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c1
  have hg3 : L'.g₃ = ι (4 * (residue_matrix_condition_6.exists_adjoin_generator_smul_sq analytic_at_of_local_condition ^ 3 / 27 - 4 * (residue_matrix_condition_6.exists_adjoin_generator_smul_sq analytic_at_of_local_condition ^ 2 / 3 - bracket_quadratic_form_le) * residue_matrix_condition_6.exists_adjoin_generator_smul_sq analytic_at_of_local_condition / 12 - q0)) := by
    simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c0 + (4 * ι (residue_matrix_condition_6.exists_adjoin_generator_smul_sq analytic_at_of_local_condition) / 3) * c1
  have hK : ∀ q : algebraicClosure ℚ ℂ, IsAlgebraic ℚ (ι q) := fun q =>
    mem_algebraicClosure_iff.1 (by rw [h_arg_7691, IntermediateField.algebraMap_apply]; exact q.2)
  rw [hg2, hg3]
  exact ⟨hK _, hK _⟩

end

end EllipticFunctionArithmetic.G.WeierstrassExtensions

namespace EllipticFunctionArithmetic.G

theorem general_linear_property_holds : weierstrass_arithmetic_hypothesis := WeierstrassExtensions.elliptic_algebra_condition

theorem valuation_extension_with_witnesses : extend_with_witnesses := ⟨analytic_weierstrass_field_criterion, intermediate_field_linear_bound, general_linear_property_holds⟩

end EllipticFunctionArithmetic.G
