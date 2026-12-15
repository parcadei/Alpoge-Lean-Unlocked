module
public import P.PolynomialConditionOfDivisorSpaces_M11396

public section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1 Matrix

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ProjectiveChartData R K g}
  {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K]

private theorem map_minor_eq_mul_det (π : CompatibleCoordinateModel F B) (E : Fin g → F.rank_condition_eq) :
    algebraMap R K (F.minor E) = F.volume * (of fun i j => F.index_eq (E i) j).det := by
  rw [IsScalarTower.algebraMap_apply R B K, ← π.scaled_minor_formula, π.polynomial_eq_1.matrix_strict_bound,
    π.residue_value_eq, π.eq_trans_2]

theorem polynomial_system_theorem : divisor_space_polynomial_system_condition := by
  intro R K _ _ _ g F B _ _ _ _ π
  refine ⟨fun E => ?_, fun E j f => ?_⟩
  · have h : F.scale.mapMatrix (of fun i j => F.index_eq (E i) j) =
        (2 ^ F.unit_value_1 : K) • of fun i j => F.index_eq (E i) j := by
      ext i j
      simp [F.coordinate_condition_1]
    rw [map_minor_eq_mul_det π, map_mul, RingHom.map_det, F.polynomial_relation_2, h, det_smul,
      Fintype.card_fin, pow_add, pow_mul]
    ring
  · simp_rw [π.polynomial_eq_1.derivative_eq_det_update_row, π.deriv_eq, π.residue_value_eq, π.eq_trans_2]
    have h : F.scale.mapMatrix ((of fun i j => F.index_eq (E i) j).updateRow j
        fun l => F.deriv l f) = of fun i l => (if i = j then 1 else 2 ^ F.unit_value_1) *
          ((of fun i j => F.index_eq (E i) j).updateRow j fun l => F.deriv l (F.scale f)) i l := by
      ext i l
      by_cases hi : i = j <;> simp [updateRow_apply, hi, F.coordinate_condition_1, F.local_chart_condition]
    rw [map_mul, RingHom.map_det, F.polynomial_relation_2, h, det_mul_column]
    cases g with
    | zero => exact j.elim0
    | succ g =>
      rw [Fin.prod_univ_succAbove _ j]
      simp [Fin.succAbove_ne, pow_add, pow_mul]
      ring

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
