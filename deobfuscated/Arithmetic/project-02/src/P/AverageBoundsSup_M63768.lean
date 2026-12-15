import P.NumberFieldMeasureHypothesis_M92620

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets w_arith.AllDegreesForm_1.EquivariantRadialContraction

namespace number_field_measure_hypothesis

theorem average_bounds_sup (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.local_matrix_error ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.sum_index_submodule U') =
      (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ (U ⊔ U')) (A.B.disjoint_average_norm_dist_bounds ℓ U ⊔ A.B.disjoint_average_norm_dist_bounds ℓ U') := by
  have cast : cast_int_matrix A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [PrimeLocalModels.local_matrix_error, cast, A.B.prime_comparison_eq, int_102.Sub.map_sum_index_from_cols, int_102.Sub.map_one_1]

theorem sum_projection_measure_finite (A : MaskedCoefficientBounds) {U U' : A.M.Sub Unit} (hU : A.GeneratedSublattice U) (hU' : A.GeneratedSublattice U') :
    A.B.matrix_subspace_measure (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.sum_index_submodule U') ≠ ∞ :=
  A.dg.summable _ _ (int_102.GeneratedSublattice.sum_index_submodule hU hU')

theorem finite_of_log_weighted_tsum_ne_top {f : Nat.Primes → ℝ≥0∞} (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞)
    (ℓ : Nat.Primes) :
    f ℓ ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem summable_log_weighted_to_real {f : Nat.Primes → ℝ≥0∞} (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  refine (ENNReal.summable_toReal h).congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

end number_field_measure_hypothesis

open number_field_measure_hypothesis in
theorem number_field_measure_theorem : number_field_measure_hypothesis := by
  intro A U U' hU hU'
  have h := sum_projection_measure_finite A hU hU'
  simp only [PrimeLocalModels.matrix_subspace_measure, average_bounds_sup] at h
  exact ⟨finite_of_log_weighted_tsum_ne_top h, summable_log_weighted_to_real h⟩

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
