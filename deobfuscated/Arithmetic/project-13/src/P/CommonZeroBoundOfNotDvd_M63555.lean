import P.AdjointGeneratingTriple_M27980

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.E.BlockNormalForm
open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform MetricCone Ari_102.int_102.Sub

theorem common_zero_bound_of_not_dvd : card_common_zeros_le_of_not_dvd := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) ℚ := cast_int_matrix ℚ !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, cast_int_matrix, Matrix.det_fin_two]
  have pt : matrix_coordinate_pair g = ((s : ℚ), 1) := by simp [hg, cast_int_matrix, matrix_coordinate_pair]
  have idx : E.exists_common_coordinate_indexing ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) = j + 1 := by
    rw [Data_1.exists_common_coordinate_indexing, show ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j : ℝ) =
        ((E.arithmetic_compatibility_of_three_comparisons - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have exists_glued_residue_data := NumberFieldGenerationBounds.matrix_coordinate_exceptional_fiber E.toData_1 hk det (pt ▸ hs) ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) (j + 1)
  rw [pt, E.fiber_value_eq_of_criterion hs, show E.exi_107.step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) =
      E.model_at_level (j + 1) from congrArg E.model_at_level idx] at exists_glued_residue_data
  have one : trunc ℚ (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.map_111 (j + 1)).exi_108 (symmetric_power_matrix g (j + 1)) ≤ (E.model_at_level (j + 1)).exists_glued_residue_data g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, int_102.Sub.map_one_1]; exact monotone_setoid_comap _ (E.degree_piece_le_of_le le_rfl))
  have unit := (det_symmetric_power_ne_zero det (j + 1)).isUnit
  rw [prime_degree_bounds_map_cast_int_matrix, PrimeMatrixConstructions.cast_symmetric_power_matrix, ← hg]
  have back : E.map_111 (j + 1) = ((E.map_111 (j + 1)).exi_108 (symmetric_power_matrix g (j + 1))).map
      (symmetric_power_matrix g (j + 1)) := by
    rw [map_eq_comap_of_inverse_2 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), matrix_pullback_comp,
      Matrix.mul_nonsing_inv _ unit, comap_valuation_eq_one_iff_3]
  refine back.le.trans (map_monomial_1 _ ((low.trans exists_glued_residue_data).trans (submodule_family_sum_mono fun i => Mri_100.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end w_arith.E.BlockNormalForm
