import P.NonnegativeHeightBound_M53901

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.Box
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace nonnegative_height_bound

theorem cast_from_cols_one (K : Type) [CommRing K] :
    cast_int_matrix K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
  ext i (j | j) <;> simp

theorem prime_bound_sum_ne_top (A : MaskedCoefficientBounds) (P : Nat.Primes) {U U' : A.M.Sub Unit} (h : A.GeneratedSublattice U) (h' : A.GeneratedSublattice U') :
    A.B.local_matrix_error P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.sum_index_submodule U') ≠ ∞ := by
  have sum := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.sum_index_submodule U') (int_102.GeneratedSublattice.sum_index_submodule h h')
  have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])

theorem average_subspace_sup_comparison (A : MaskedCoefficientBounds) (P : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.local_matrix_error P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.sum_index_submodule U') =
      (A.B.pl P).T.rel (A.B.disjoint_average_norm_dist_bounds P (U ⊔ U')) (A.B.disjoint_average_norm_dist_bounds P U ⊔ A.B.disjoint_average_norm_dist_bounds P U') := by
  rw [PrimeLocalModels.local_matrix_error, cast_from_cols_one, int_102.Sub.map_sum_index_from_cols, A.B.prime_comparison_eq, int_102.Sub.map_sum_index_from_cols]
  simp only [int_102.Sub.map_one_1]

theorem distance_map_sup_bound (A : MaskedCoefficientBounds) (P : A.IntegralFieldRealization) (U U' : A.M.Sub Unit) :
    Con_101.is_term_conditional_prod (A.dist_le_of_rare_residue_error P (U ⊔ U')) (A.dist_le_of_rare_residue_error P U ⊔ A.dist_le_of_rare_residue_error P U') =
      ((A.exists_residue_specialization P).M.rel (A.dist_le_of_rare_residue_error P (U ⊔ U')) (A.dist_le_of_rare_residue_error P U ⊔ A.dist_le_of_rare_residue_error P U')).toReal := by
  have le : A.dist_le_of_rare_residue_error P U ⊔ A.dist_le_of_rare_residue_error P U' ≤ A.dist_le_of_rare_residue_error P (U ⊔ U') := (A.dist_le_of_rare_residue_error P).mono.le_map_sup U U'
  rw [Fin_101.relative_value_eq_sub_of_le le, Fin_101.relative_rank_eq_sub le]

theorem residue_subspace_sup_comparison (A : MaskedCoefficientBounds) (P : A.IntegralFieldRealization) (U U' : A.M.Sub Unit) :
    Con_101.is_term_conditional_prod (A.dist_le_of_rare_residue_error P (U ⊓ U')) (A.dist_le_of_rare_residue_error P U ⊓ A.dist_le_of_rare_residue_error P U') =
      Con_101.is_term_conditional_prod (A.dist_le_of_rare_residue_error P (U ⊔ U')) (A.dist_le_of_rare_residue_error P U ⊔ A.dist_le_of_rare_residue_error P U') := by
  have le₁ : A.dist_le_of_rare_residue_error P U ⊔ A.dist_le_of_rare_residue_error P U' ≤ A.dist_le_of_rare_residue_error P (U ⊔ U') := (A.dist_le_of_rare_residue_error P).mono.le_map_sup U U'
  have le₂ : A.dist_le_of_rare_residue_error P (U ⊓ U') ≤ A.dist_le_of_rare_residue_error P U ⊓ A.dist_le_of_rare_residue_error P U' := (A.dist_le_of_rare_residue_error P).mono.map_inf_le U U'
  rw [Con_101.controlled_product_with_indicator_comm, Fin_101.relative_value_eq_sub_of_le le₁, Fin_101.relative_value_eq_sub_of_le le₂]
  have above := Con_101.sym_101 U U'
  have below := Con_101.sym_101 (A.dist_le_of_rare_residue_error P U) (A.dist_le_of_rare_residue_error P U')
  simp only [Fin_101.val_eq_ratio_multiplier, A.eventually_exists_bounded_ratio_multiplier_1] at above below ⊢
  linarith

theorem bound_of_disjoint_prime_supports (A : MaskedCoefficientBounds) {U U' : A.M.Sub Unit} (h : A.GeneratedSublattice U) (h' : A.GeneratedSublattice U') (P : Nat.Primes)
    (s : Finset (A.Pol_101 →+* witt_vector_ring P)) :
    ∑ τ ∈ s, Con_101.is_term_conditional_prod (A.dist_le_of_rare_residue_error ⟨P, τ⟩ (U ⊔ U')) (A.dist_le_of_rare_residue_error ⟨P, τ⟩ U ⊔ A.dist_le_of_rare_residue_error ⟨P, τ⟩ U') ≤ A.dim * A.B.prime_local_discrepancy P U U' := by
  have bound := A.B.relation_bound_map_int_matrix P s (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.sum_index_submodule U')
  have fin := prime_bound_sum_ne_top A P h h'
  rw [← PrimeLocalModels.local_matrix_error] at bound
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => Fin_101.rel_ne_top_of_generic_fiberwise _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    average_subspace_sup_comparison] at real
  simp only [cast_from_cols_one, int_102.Sub.map_sum_index_from_cols, A.B.scalar_extension_subspace_comparison, int_102.Sub.map_one_1] at real
  rw [Finset.sum_congr rfl fun τ _ => distance_map_sup_bound A ⟨P, τ⟩ U U']
  exact real

end nonnegative_height_bound

open nonnegative_height_bound in
theorem sup_inf_comparison_bounds : nonnegative_height_bound := by
  intro A U U' h h'
  have sup : A.rooted_direction_relation (fun P => Con_101.is_term_conditional_prod (A.dist_le_of_rare_residue_error P (U ⊔ U')) (A.dist_le_of_rare_residue_error P U ⊔ A.dist_le_of_rare_residue_error P U')) (fun ℓ => A.B.prime_local_discrepancy ℓ U U') :=
    ⟨fun P => by simp only [distance_map_sup_bound]; exact ENNReal.toReal_nonneg, bound_of_disjoint_prime_supports A h h'⟩
  refine ⟨sup, ?_⟩
  simpa only [residue_subspace_sup_comparison] using sup

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.Box
