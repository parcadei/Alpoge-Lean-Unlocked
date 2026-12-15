import P.ExistsMemberOfBinaryOpenCover_M03748

set_option autoImplicit false
namespace BasicConstructions_4
open PolynomialMethods PolynomialMethods.J Foundations_1
theorem finite_scale_transfer_elim (h : ArithmeticDifferentials.FiniteScaleHypotheses) {P : Prop} (k : ∀ F, EffectiveMatrixTransfer F → AdjointGeneratingTriple.square_corner_polynomial_condition F → P) : P :=
  have o : PairedCoreHypotheses := ⟨h⟩
  (exists_explicit_unit_ratio_bounds (fixed_subfield_valuation_of_core o)).elim fun S n => use 14 fun F e g l => k (mem_succ_of_bounded_iteration^[900] F)
    ⟨⟨coeff_eq_zero_of_independent_powers.at g l 900, small_range_sequence_bound e 900⟩, fixed_subfield_valuation_of_core o, (degree_generators o).at g l 900, (finite_index_generators_1 o S n).at g l 900, (theta_field_generators o S n).at g l 900⟩
    ((number_field_adjoint_generators o).at g l 900)
end BasicConstructions_4
