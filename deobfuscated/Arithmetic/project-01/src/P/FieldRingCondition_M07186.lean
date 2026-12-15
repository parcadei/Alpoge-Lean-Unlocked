module
public import P.ModelCoordinate_M85616

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.projective_chart_coordinate_regularity

open PolynomialAlgebra_1

public theorem field_ring_condition_7 : polynomial_elimination_condition_15 := by
  intro R K _ _ _ g F B _ _ _ _ π f i d blo_104 hd b
  let D' : Derivation ℤ B K := d.compAlgebraMap B
  have hD : ∀ x, D' x = d (algebraMap B K x) := fun _ => rfl
  have key := congrArg D'.liftKaehlerDifferential ((π.univariate_coordinate_grading f).expand b)
  simp only [map_smul, map_sum, Derivation.liftKaehlerDifferential_comp_D, hD,
    ← IsScalarTower.algebraMap_apply, hd, Algebra.smul_def] at key
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), mul_zero])
    (fun h => absurd (Finset.mem_univ i) h), if_pos rfl] at key
  exact mul_left_cancel₀ blo_104 (key.trans (mul_comm _ _))

end w_arith.AbelianHeights_1.GradedOperatorExpansion.projective_chart_coordinate_regularity
