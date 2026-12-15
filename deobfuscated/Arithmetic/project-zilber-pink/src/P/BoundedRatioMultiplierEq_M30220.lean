module

public import P.CastIntMatrixFromCols_M85005
public import P.OriginMemClosedFamily_M51193
public import P.LieRepresentationOfAdjointGeneration_M35296
public import P.RelSupAddRelInf_M21322
public import P.PowUnit_M60539

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone PrimeLocalAnalysis

theorem cast_from_cols_identity (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] :
    cast_int_matrix K (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols (1 : Matrix ι ι K) (1 : Matrix ι ι K) := by
  ext i j
  rcases j with j | j <;> simp [cast_int_matrix, Matrix.one_apply] <;> split_ifs <;> simp

theorem subobject_ratio_comparison (A : DenseRationalPlaceSystem) (P : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] (S S' : A.M.Sub ι) :
    Fin_101.eta_100 (M := (A.res P).M) (A.red P S ⊔ A.red P S') = (A.pl P).T.exi_111 (A.disjoint_average_norm_dist_bounds P S ⊔ A.disjoint_average_norm_dist_bounds P S') := by
  have h := submodule_measure_matrix_bound P (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) (S.sum_index_submodule S')
  rw [A.scalar_extension_subspace_comparison, A.prime_comparison_eq, cast_from_cols_identity, int_102.Sub.map_sum_index_from_cols, int_102.Sub.map_sum_index_from_cols,
    int_102.Sub.map_one_1, int_102.Sub.map_one_1, int_102.Sub.map_one_1, int_102.Sub.map_one_1] at h
  exact h

theorem bounded_ratio_multiplier_eq (A : DenseRationalPlaceSystem) : dense_rational_place_system_condition_1 A := by
  classical
  intro P ι _ S S'
  have hX := A.prime_congruence_1 P S
  have hY := A.prime_congruence_1 P S'
  have h_loc_23015 : A.disjoint_average_norm_dist_bounds P S ≤ (A.pl P).T.o.pow ι := hX.1.2.1
  have h_loc_9511 : A.disjoint_average_norm_dist_bounds P S' ≤ (A.pl P).T.o.pow ι := hY.1.2.1
  have variable_mem_family := valuation_descent.rel_pow_ne_top h_loc_23015 zero_le_one
  have valuation_cutoff_1 := valuation_descent.rel_pow_ne_top h_loc_9511 zero_le_one
  have h_loc_18750 := valuation_descent.rel_pow_ne_top (sup_le h_loc_23015 h_loc_9511) zero_le_one
  have hm := (A.pl P).T.rel_sup_add_rel_inf (A := (A.pl P).T.exists_group_factorization 1 (A.disjoint_average_norm_dist_bounds P S))
    (a := (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic 1 ((A.pl P).T.o.pow ι)) (B := (A.pl P).T.exists_group_factorization 1 (A.disjoint_average_norm_dist_bounds P S'))
    (b := (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic 1 ((A.pl P).T.o.pow ι)) le_sup_right le_sup_right
  have hj : (A.pl P).T.exists_group_factorization 1 (A.disjoint_average_norm_dist_bounds P S) ⊔ (A.pl P).T.exists_group_factorization 1 (A.disjoint_average_norm_dist_bounds P S') =
      (A.disjoint_average_norm_dist_bounds P S ⊔ A.disjoint_average_norm_dist_bounds P S') ⊔ (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic 1 ((A.pl P).T.o.pow ι) := by
    simp only [Closed_1.exists_group_factorization]
    rw [sup_sup_sup_comm, sup_idem]
  rw [sup_idem, inf_idem, hj] at hm
  simp only [Closed_1.exists_group_factorization, RelativeSubmoduleMeasure.rel_sup_right_1] at hm
  have weighted_polynomial_value : (A.pl P).T.rel ((A.pl P).T.exists_group_factorization 1 (A.disjoint_average_norm_dist_bounds P S) ⊓ (A.pl P).T.exists_group_factorization 1 (A.disjoint_average_norm_dist_bounds P S'))
      ((A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic 1 ((A.pl P).T.o.pow ι)) ≠ ⊤ := by
    intro htop
    simp only [Closed_1.exists_group_factorization] at htop
    rw [htop, add_top] at hm
    exact ENNReal.add_ne_top.2 ⟨variable_mem_family, valuation_cutoff_1⟩ hm
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add variable_mem_family valuation_cutoff_1, ENNReal.toReal_add h_loc_18750 (by simpa only [Closed_1.exists_group_factorization] using weighted_polynomial_value)] at hr
  have hl := Fin_101.weight_sup_add_weight_inf (M := (A.res P).M) (A.red P S) (A.red P S')
  rw [subobject_ratio_comparison A P S S', A.eventually_exists_bounded_ratio_multiplier_1, A.eventually_exists_bounded_ratio_multiplier_1] at hl
  simp only [Closed_1.exi_111, Closed_1.exists_group_factorization] at hX hY hl ⊢
  linarith [hX.2, hY.2]

theorem dense_place_measure (A : DenseRationalPlaceSystem) : dense_place_measure_condition A :=
  dense_place_measure_of_prime_condition (bounded_ratio_multiplier_eq A)

end com_125
