import P.NumberFieldMeasureHypothesis_M21912

open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.ArithmeticPrimeBounds
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace number_field_measure_hypothesis

theorem local_average_sup_comparison (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.local_matrix_error ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (S.sum_index_submodule S') =
      (A.B.pl ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ (S ⊔ S')) (A.B.disjoint_average_norm_dist_bounds ℓ S ⊔ A.B.disjoint_average_norm_dist_bounds ℓ S') := by
  have cast : cast_int_matrix A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols (1 : Matrix Unit Unit A.F) (1 : Matrix Unit Unit A.F) := by
    ext k (i | i) <;> simp
  rw [PrimeLocalModels.local_matrix_error, cast, A.B.prime_comparison_eq, int_102.Sub.map_sum_index_from_cols, int_102.Sub.map_sum_index_from_cols,
      int_102.Sub.map_one_1,
    int_102.Sub.map_one_1, int_102.Sub.map_one_1, int_102.Sub.map_one_1]

theorem sum_submodule_lifting_formula (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    Real.log ℓ * A.B.prime_local_discrepancy ℓ S S' =
      (ENNReal.ofReal (Real.log ℓ) *
        A.B.local_matrix_error ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
            (S.sum_index_submodule S')).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), local_average_sup_comparison]
  rfl

end number_field_measure_hypothesis

theorem number_field_measure_theorem : number_field_measure_hypothesis := by
  intro A S S' h h'
  have fin := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (S.sum_index_submodule S')
    (int_102.GeneratedSublattice.sum_index_submodule h h')
  simpa only [number_field_measure_hypothesis.sum_submodule_lifting_formula] using ENNReal.summable_toReal fin

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.ArithmeticPrimeBounds
