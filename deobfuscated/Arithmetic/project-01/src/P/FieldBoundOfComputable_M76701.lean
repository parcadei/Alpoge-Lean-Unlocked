import P.PeriodHeightOfMatrixCondition_M92148
import P.PolynomialLevelBoundMono_M27037
import P.ExistsGroupHomOfMulOnPoints_M84162

namespace NumberFieldEmbeddings_1

theorem lattice_matrix_height_condition.field_bound_of_computable_1 {β : ℕ → ℕ} (h : lattice_matrix_height_condition β) (hβ : Computable β) : arithmetic_scheme_bound β :=
  number_field_bound_of_level_constants hβ residue_matrix_bound_1 number_field_matrix_spec (field_coordinate_relations_of_computable residue_matrix_bound_1 (h.computable_bound_of_matrix_height hβ))
    (computable_ring_condition hβ (h.period_height_of_matrix_condition hβ))

theorem field_bound_const (h : NumberFieldPolynomials_2.ValuationIntegralityCriterion ∨ w_arith.AbelianHeights_1.number_field_arithmetic_condition_5) (b : ℕ) : arithmetic_scheme_bound fun _ => b :=
  have ⟨_, _, h, level⟩ := exists_polynomial_growth_multiple_1 h
  (matrix_height_const h level b).field_bound_of_computable_1 (.const b)

theorem number_field_geometric_computability : arithmetic_geometric_condition :=
  ⟨fun h => field_bound_const (.inl h), fun h => (matrix_height_id h).field_bound_of_computable_1 .id,
    fun _ _ _ _ c c' _ h => affine_cover_comparison c c' h⟩

end NumberFieldEmbeddings_1
