import P.ThetaMatrixRelationRefl_M14342
import P.BoundedNumeratorLift_M80776
import P.ThetaCoefficientNeZero_M86088
import P.DimensionDvdScale_M38581
import P.ThetaValueEqPhaseMul_M08198

namespace NumberFieldEmbeddings_1

open Height Module

theorem exists_polynomial_growth_multiple_1 (h : NumberFieldPolynomials_2.ValuationIntegralityCriterion ∨ w_arith.AbelianHeights_1.number_field_arithmetic_condition_5) :
    ∃ M C, polynomial_growth_bounds_compatible M C ∧ ∀ g, differential_dimension_bound g ∣ M g := by
  rcases h with ⟨e, _, h⟩ | h
  · exact ⟨_, _, polynomial_growth_of_scale h, dimension_dvd_scale e⟩
  choose M hM h using fun g => h g 1 one_pos
  have ne (g) : 8 * differential_dimension_bound g * M g ≠ 0 := mul_ne_zero (by unfold differential_dimension_bound; positivity) (hM g).ne'
  choose C hC using fun g => h g _ (ne g).bot_lt (dvd_mul_left _ _)
  refine ⟨_, fun g d => g + 1 + ⌈C g d⌉₊, fun g => ⟨ne g, (dvd_mul_right _ _).mul_right _, fun L _ _ z => ?_⟩,
    fun g => (dvd_mul_left _ _).mul_right _⟩
  obtain ⟨y, hy, e⟩ := z.exists_theta_coordinates_same_height (ne g)
  have := e ▸ (hC g _ _ z.exi_130 L _ y rfl hy).trans (add_le_add_right (Nat.le_ceil _) _)
  have l : 0 ≤ Real.log |(NumberField.discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  nlinarith [logHeight_nonneg z.y, mul_nonneg ⌈C g (finrank ℚ L)⌉₊.cast_nonneg l, g.cast_nonneg (α := ℝ)]

theorem computable_bounds_of_arithmetic (h : NumberFieldPolynomials_2.ValuationIntegralityCriterion ∨ w_arith.AbelianHeights_1.number_field_arithmetic_condition_5) : finite_height_condition_1 ∧ computably_bounded_lattice_representatives :=
  have ⟨_, _, h, level⟩ := exists_polynomial_growth_multiple_1 h
  have k := computable_list_bound_of_level matrix_computability period_matrix_polynomial_height_bound h level
  ⟨k, computable_finset_of_list k⟩

end NumberFieldEmbeddings_1
