module
public import P.ExistsAlgClosedValuationExtension_M10891
public import P.FrobeniusDescentEqMap_M02088
public import P.LieRepresentationOfAdjointGeneration_M35296
public import P.RelSupAddRelInf_M21322
public import P.PowUnit_M60539

@[expose] public section

noncomputable section
namespace com_125.Field.PrimeIdealModel
open Ari_102
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}

theorem map_from_cols_one {O K : Type} [CommRing O] [CommRing K] (f : O →+* K) (κ : Type) [DecidableEq κ] :
    (toPol_101 (Matrix.fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ)) : Matrix κ (κ ⊕ κ) O).map f =
      Matrix.fromCols (1 : Matrix κ κ K) (1 : Matrix κ κ K) := by
  ext i j
  rcases j with j | j <;> simp [Matrix.one_apply]

theorem subobject_ratio_comparison (Z : GradedCoefficientSystem B ι R) {κ : Type} [Fintype κ] [DecidableEq κ] (S S' : M.Sub κ) :
    Fin_101.eta_100 (M := R) (Z.red S ⊔ Z.red S') = B.T.exi_111 (B.disjoint_average_norm_dist_bounds S ⊔ B.disjoint_average_norm_dist_bounds S') := by
  have h := Z.matrix_submodule_compatibility_3 (toPol_101 (Matrix.fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ))) (S.sum_index_submodule S')
  rw [Z.scalar_extension_subspace_comparison, B.prime_comparison_eq, B.frobenius_descent_eq_map, map_from_cols_one, int_102.Sub.map_sum_index_from_cols, int_102.Sub.map_sum_index_from_cols,
    int_102.Sub.map_one_1, int_102.Sub.map_one_1, int_102.Sub.map_one_1, int_102.Sub.map_one_1] at h
  exact h

theorem bounded_ratio_multiplier_eq (Z : GradedCoefficientSystem B ι R) {κ : Type} [Fintype κ] (S S' : M.Sub κ) :
    B.T.exi_111 (B.T.exists_group_factorization 1 (B.disjoint_average_norm_dist_bounds S) ⊓ B.T.exists_group_factorization 1 (B.disjoint_average_norm_dist_bounds S')) = Fin_101.eta_100 (M := R) (Z.red S ⊓ Z.red S') := by
  classical
  have hX := B.prime_congruence_1 S
  have hY := B.prime_congruence_1 S'
  have h_loc_23015 : B.disjoint_average_norm_dist_bounds S ≤ B.T.o.pow κ := hX.1.2.1
  have h_loc_9511 : B.disjoint_average_norm_dist_bounds S' ≤ B.T.o.pow κ := hY.1.2.1
  have variable_mem_family := valuation_descent.rel_pow_ne_top h_loc_23015 zero_le_one
  have valuation_cutoff_1 := valuation_descent.rel_pow_ne_top h_loc_9511 zero_le_one
  have h_loc_18750 := valuation_descent.rel_pow_ne_top (sup_le h_loc_23015 h_loc_9511) zero_le_one
  have hm := B.T.rel_sup_add_rel_inf (A := B.T.exists_group_factorization 1 (B.disjoint_average_norm_dist_bounds S)) (a := B.T.exists_uniform_valuation_bound_of_is_algebraic 1 (B.T.o.pow κ))
    (B := B.T.exists_group_factorization 1 (B.disjoint_average_norm_dist_bounds S')) (b := B.T.exists_uniform_valuation_bound_of_is_algebraic 1 (B.T.o.pow κ)) le_sup_right le_sup_right
  have hj : B.T.exists_group_factorization 1 (B.disjoint_average_norm_dist_bounds S) ⊔ B.T.exists_group_factorization 1 (B.disjoint_average_norm_dist_bounds S') =
      (B.disjoint_average_norm_dist_bounds S ⊔ B.disjoint_average_norm_dist_bounds S') ⊔ B.T.exists_uniform_valuation_bound_of_is_algebraic 1 (B.T.o.pow κ) := by
    simp only [Closed_1.exists_group_factorization]
    rw [sup_sup_sup_comm, sup_idem]
  rw [sup_idem, inf_idem, hj] at hm
  simp only [Closed_1.exists_group_factorization, RelativeSubmoduleMeasure.rel_sup_right_1] at hm
  have weighted_polynomial_value : B.T.rel (B.T.exists_group_factorization 1 (B.disjoint_average_norm_dist_bounds S) ⊓ B.T.exists_group_factorization 1 (B.disjoint_average_norm_dist_bounds S')) (B.T.exists_uniform_valuation_bound_of_is_algebraic 1 (B.T.o.pow κ)) ≠ ⊤ := by
    intro htop
    simp only [Closed_1.exists_group_factorization] at htop
    rw [htop, add_top] at hm
    exact ENNReal.add_ne_top.2 ⟨variable_mem_family, valuation_cutoff_1⟩ hm
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add variable_mem_family valuation_cutoff_1, ENNReal.toReal_add h_loc_18750 (by simpa only [Closed_1.exists_group_factorization] using weighted_polynomial_value)] at hr
  have hl := Fin_101.weight_sup_add_weight_inf (M := R) (Z.red S) (Z.red S')
  rw [subobject_ratio_comparison Z S S', Z.eventually_exists_bounded_ratio_multiplier_1, Z.eventually_exists_bounded_ratio_multiplier_1] at hl
  simp only [Closed_1.exi_111, Closed_1.exists_group_factorization] at hX hY hl ⊢
  linarith [hX.2, hY.2]

end com_125.Field.PrimeIdealModel
