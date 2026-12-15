import P.HasAnalyticBound_M12227

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform Polynomial

namespace has_prime_divisor

variable {K : Type} [Field K]

def split_first_coord (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv x := by rcases x with _ | j <;> simp

theorem reindex_split_inverse_mul (e : ℕ) : reindexing_matrix K (split_first_coord e).symm * reindexing_matrix K (split_first_coord e) = 1 := by
  ext i j
  simp [Matrix.mul_apply, reindexing_matrix, Matrix.one_apply, eq_comm]

theorem reindexing_matrix_mul_symm (e : ℕ) : reindexing_matrix K (split_first_coord e) * reindexing_matrix K (split_first_coord e).symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, reindexing_matrix, Matrix.one_apply, eq_comm]

theorem matrix_eq_binary_monomial_row (e : ℕ) :
    cast_int_matrix K (left_projection_matrix Unit (Fin e)) * reindexing_matrix K (split_first_coord e) = binary_monomial_row ((0 : K), 1) (e + 1) := by
  ext u i
  cases i using Fin.cases <;> simp [Matrix.mul_apply, left_projection_matrix, reindexing_matrix, split_first_coord, binary_monomial_row, cast_int_matrix]

theorem map_matrix_eq_linear_form_matrix (e : ℕ) :
    reindexing_matrix K (split_first_coord e).symm * cast_int_matrix K (inr_matrix Unit (Fin e)) = linear_form_mul_matrix (1 : K) 0 e := by
  ext i j
  simp [Matrix.mul_apply, inr_matrix, reindexing_matrix, split_first_coord, linear_form_mul_matrix, cast_int_matrix, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all

theorem symmetric_power_translation_apply (a : K) (n : ℕ) (i j : Fin n) :
    symmetric_power_matrix (two_by_two_matrix a) n i j = ((X + C a) ^ (j : ℕ)).coeff i := by
  simp [symmetric_power_matrix, matrix_row_polynomial, two_by_two_matrix]

theorem symmetric_power_mul_neg_eq_one (a : K) (n : ℕ) :
    symmetric_power_matrix (two_by_two_matrix a) n * symmetric_power_matrix (two_by_two_matrix (-a)) n = 1 := by
  rw [← symmetric_power_matrix_mul, ← symmetric_power_matrix_one n]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [two_by_two_matrix]

theorem symmetric_power_neg_translation_mul (a : K) (n : ℕ) :
    symmetric_power_matrix (two_by_two_matrix (-a)) n * symmetric_power_matrix (two_by_two_matrix a) n = 1 := by
  simpa using symmetric_power_mul_neg_eq_one (-a) n

theorem linear_form_symmetric_power_action (a : K) (e : ℕ) :
    symmetric_power_matrix (two_by_two_matrix a) (e + 1) * linear_form_mul_matrix (1 : K) 0 e = linear_form_mul_matrix 1 a e * symmetric_power_matrix (two_by_two_matrix a) e := by
  ext i j
  have exists_weighted_homogeneous_monic_relation : ((X + C a) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have lhs : (symmetric_power_matrix (two_by_two_matrix a) (e + 1) * linear_form_mul_matrix (1 : K) 0 e) i j = ((X + C a) ^ ((j : ℕ) + 1)).coeff i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [symmetric_power_translation_apply, linear_form_mul_matrix]
    · intro k _ hk
      have : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext (by simpa using h))
      simp [linear_form_mul_matrix, this]
    · simp
  rw [lhs, pow_succ', Matrix.mul_apply]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' ((X + C a) ^ (j : ℕ)) exists_weighted_homogeneous_monic_relation, Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [symmetric_power_translation_apply, affine_matrix_eq_coeff_matrix, rectangular_polynomial_matrix, mul_left_comm, coeff_C_mul, mul_comm]
  simp

end has_prime_divisor

open has_prime_divisor

theorem exists_prime_divisor : has_prime_divisor := by
  intro A k E s hs e
  have hσ : ∀ n, integer_matrix_to_field (symmetric_power_matrix (two_by_two_matrix s) n) = symmetric_power_matrix (two_by_two_matrix (s : A.F)) n := by
    intro n
    rw [integer_matrix_to_field, map_symmetric_power_matrix]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [two_by_two_matrix]
  have h_loc_16197 : ∀ n, A.B.toNormalizedMeasureAction.GeneratedSublattice (E.map_111 n) := fun n => (E.generated_polynomial_filtrations (fun v => (E.fin v).2) n n).2
  have h_loc_20579 : A.B.toNormalizedMeasureAction.GeneratedSublattice (unimodular_atlas_subspace E s (e + 1)) := int_102.GeneratedSublattice.map _ (h_loc_16197 _)
  have h_loc_17604 : A.B.toNormalizedMeasureAction.GeneratedSublattice ((unimodular_atlas_subspace E s (e + 1)).map (reindexing_matrix A.F (split_first_coord e))) :=
    int_102.GeneratedSublattice.map _ h_loc_20579
  have h_loc_11894 := A.dg.cut _ h_loc_17604
  have twisted_real_part_cosine_bound := A.dg.reindex (split_first_coord e) _ h_loc_20579
  have h_loc_6126 : 0 ≤ A.B.local_component_lifting (left_projection_matrix Unit (Fin e)) ((unimodular_atlas_subspace E s (e + 1)).map (reindexing_matrix A.F (split_first_coord e))) :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h_loc_19495 : ((unimodular_atlas_subspace E s (e + 1)).map (reindexing_matrix A.F (split_first_coord e))).map (cast_int_matrix A.F (left_projection_matrix Unit (Fin e))) =
      (E.map_111 (e + 1)).map (binary_monomial_row ((s : A.F), 1) (e + 1)) := by
    rw [unimodular_atlas_subspace, hσ, int_102.Sub.ring_map_comp_compatible, int_102.Sub.ring_map_comp_compatible, matrix_eq_binary_monomial_row, binary_monomial_row_mul_symmetric_power]
    simp [two_by_two_matrix]
  have hoff : E.uniform_polynomial_criterion (-(s : A.F), -1) := by
    refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
    have h := hs.2 v
    simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials] at h ⊢
    intro h'
    exact h (by linear_combination -h')
  have exists_chain_preimage : ((unimodular_atlas_subspace E s (e + 1)).map (reindexing_matrix A.F (split_first_coord e))).exi_108 (cast_int_matrix A.F (inr_matrix Unit (Fin e))) =
      unimodular_atlas_subspace E s e := by
    rw [int_102.Sub.map_eq_comap_of_inverse_2 (reindexing_matrix_mul_symm e) (reindex_split_inverse_mul e), int_102.Sub.matrix_pullback_comp,
      map_matrix_eq_linear_form_matrix, unimodular_atlas_subspace, unimodular_atlas_subspace, hσ, hσ,
      int_102.Sub.map_eq_comap_of_inverse_2 (symmetric_power_mul_neg_eq_one _ _) (symmetric_power_neg_translation_mul _ _),
      int_102.Sub.map_eq_comap_of_inverse_2 (symmetric_power_mul_neg_eq_one _ _) (symmetric_power_neg_translation_mul _ _),
      int_102.Sub.matrix_pullback_comp, linear_form_symmetric_power_action, ← int_102.Sub.matrix_pullback_comp, weighted_atlas_transform.Data_1.pullback_degree_filtration_eq _ hoff]
  have hcard : ((Fintype.card (Unit ⊕ Fin e) : ℕ) : ℝ) = e + 1 := by simp [add_comm]
  rw [twisted_real_part_cosine_bound, h_loc_19495, exists_chain_preimage, hcard] at h_loc_11894
  unfold MaskedCoefficientBounds.finrank_adjoin_le_card_of_galois_labels
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
