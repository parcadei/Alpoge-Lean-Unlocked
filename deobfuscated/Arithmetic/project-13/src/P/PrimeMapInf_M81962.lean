import P.NumberFieldMeasureHypothesis_M21912

open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.ArithmeticPrimeBounds
open Ari_102 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

private theorem prime_map_inf (A : MaskedCoefficientBounds) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.disjoint_average_norm_dist_bounds q (S ⊓ S') = A.B.disjoint_average_norm_dist_bounds q S ⊓ A.B.disjoint_average_norm_dist_bounds q S' := by
  classical
  simpa only [FiniteMatrix_5.cast_int_matrix_one_1, int_102.Sub.comap_valuation_eq_one_iff_3] using A.B.local_lattice_map_eq_inf q 1 S S'

private theorem average_bounds_sup (A : MaskedCoefficientBounds) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.local_matrix_error q (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.sum_index_submodule S') =
      (A.B.pl q).T.rel (A.B.disjoint_average_norm_dist_bounds q (S ⊔ S')) (A.B.disjoint_average_norm_dist_bounds q S ⊔ A.B.disjoint_average_norm_dist_bounds q S') := by
  have cast : cast_int_matrix A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [PrimeLocalModels.local_matrix_error, cast, A.B.prime_comparison_eq, int_102.Sub.map_sum_index_from_cols, int_102.Sub.map_one_1]

private theorem disjoint_average_join_ne_top (A : MaskedCoefficientBounds) (q : Nat.Primes) {S S' : A.M.Sub Unit} (hS : A.GeneratedSublattice S)
    (hS' : A.GeneratedSublattice S') : (A.B.pl q).T.rel (A.B.disjoint_average_norm_dist_bounds q (S ⊔ S')) (A.B.disjoint_average_norm_dist_bounds q S ⊔ A.B.disjoint_average_norm_dist_bounds q S') ≠ ∞ := by
  have h := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.sum_index_submodule S')
      (int_102.GeneratedSublattice.sum_index_submodule hS hS')
  have hq : ENNReal.ofReal (Real.log q) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast q.2.one_lt))).ne'
  rw [← average_bounds_sup]
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h q (by rw [htop, ENNReal.mul_top hq])

theorem prime_bound_holds : local_mass_supermodular_up_to_discrepancy := by
  intro A q S S' n hS hS'
  simp only [PrimeLocalModels.local_subspace_mass, PrimeLocalModels.prime_local_discrepancy, prime_map_inf]
  exact Closed_1.relative_weight_sup_bound (A.B.prime_congruence_1 q S).1 (A.B.prime_congruence_1 q S').1 (A.B.prime_congruence_1 q _).1
    ((A.B.disjoint_average_norm_dist_bounds q).mono.le_map_sup S S') (disjoint_average_join_ne_top A q hS hS') n.pt.2

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.ArithmeticPrimeBounds
