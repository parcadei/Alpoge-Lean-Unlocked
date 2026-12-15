import P.NumberFieldMeasureHypothesis_M92620

noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

theorem prime_natural_bound_1 : prime_indexed_map_preserves_inf := by
  intro A ℓ U U'
  have h := A.B.local_lattice_map_eq_inf ℓ (1 : Matrix Unit Unit ℤ) U U'
  have hc : cast_int_matrix A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [int_102.Sub.comap_valuation_eq_one_iff_3] using h

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
