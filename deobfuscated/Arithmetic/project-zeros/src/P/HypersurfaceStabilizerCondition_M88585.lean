module
public import P.GeneratedSublatticeOfWeightParity_M54562
public import P.EvApplyEqEvProj_M54162
import P.MaskedCoefficientBot_M86432

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.PolynomialMatrixMethods
open int_102 int_102.Sub weighted_atlas_transform DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {k : ℕ} (E : IntegralUnimodularTuple A k)

abbrev total_degree_rename_mul_var_le (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) ℤ := linear_form_mul_matrix 1 0 e

theorem linear_form_identity_matrix (e : ℕ) : cast_int_matrix ℚ (total_degree_rename_mul_var_le e) = linear_form_mul_matrix 1 0 e := by
  ext
  simp [cast_int_matrix, total_degree_rename_mul_var_le, linear_form_mul_matrix, apply_ite]

theorem succ_index_matrix_mul_eq_one (e : ℕ) : reindex_matrix ℤ (Fin.succ : Fin e → Fin (e + 1)) * total_degree_rename_mul_var_le e = 1 := by
  ext
  simp [row_selection_mul, total_degree_rename_mul_var_le, linear_form_mul_matrix, Matrix.one_apply, Fin.ext_iff]

theorem local_image_succ (h₀ : E.uniform_polynomial_criterion (0, 1)) (e : ℕ) :
    local_bound_matrix_image (ev 0 (e + 1)) (E.map_111 (e + 1)) = prime_degree_bounds_map_cast_int_matrix (total_degree_rename_mul_var_le e) (E.map_111 e) := by
  have hoff : E.uniform_polynomial_criterion (0, -1) := ⟨by simp, fun v => by simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials] using h₀.2 v⟩
  have hbot := weighted_atlas_transform.binary_monomial_bound_of_ne_zero (M := A.M) (p := ((0 : ℚ), (1 : ℚ))) (by simp) e
  simp only [neg_zero] at hbot
  simp only [local_bound_matrix_image, prime_degree_bounds_map_cast_int_matrix, cast_eval_eq_monomial_row, Int.cast_zero, hbot, linear_form_identity_matrix]
  rw [← weighted_atlas_transform.Data_1.pullback_degree_filtration_eq (D := E.toData_1) hoff e, int_102.Sub.map_inf_preimage_eq, inf_comm]

theorem degree_transform_le {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.GeneratedSublattice S) :
    d.deg (prime_degree_bounds_map_cast_int_matrix (total_degree_rename_mul_var_le e) S) ≤ d.deg S + 2 * scaled_observable_preserves_invariant_tensors (2 * e + 1) := by
  set p : Matrix (Fin e) (Fin (e + 1)) ℤ := reindex_matrix ℤ Fin.succ
  have hT : A.GeneratedSublattice (prime_degree_bounds_map_cast_int_matrix (total_degree_rename_mul_var_le e) S) := generated_sublattice_map_2 _ hS
  have hlo_120 : prime_degree_bounds_map_cast_int_matrix p (prime_degree_bounds_map_cast_int_matrix (total_degree_rename_mul_var_le e) S) = S := by
    rw [prime_degree_bounds_map_cast_int_matrix, prime_degree_bounds_map_cast_int_matrix, int_102.Sub.ring_map_comp_compatible, cast_matrix_mul_eq_one ℚ (succ_index_matrix_mul_eq_one e), int_102.Sub.map_one_1]
  have hnorm : rational_matrix_height_bound (cast_int_matrix ℚ p) 1 := fun i j => by
    simp [cast_int_matrix, p, reindex_matrix]
    split_ifs <;> simp
  have wed_100 := d.matrix_weight_le_rank_bound hT one_pos hnorm
  rw [d.density_cast_int_matrix hT] at wed_100
  simp [SubspaceDegree.compact_chart_density_gluing, hlo_120, show e + 1 + e = 2 * e + 1 by ring] at wed_100
  have h_loc_6126 : 0 ≤ A.local_component_lifting p (prime_degree_bounds_map_cast_int_matrix (total_degree_rename_mul_var_le e) S) := by simp [local_component_eq_to_real (d.summable _ _ hT)]
  linarith [d.nonpos _ (generated_sublattice_map_3 p hT)]

theorem chart_eval_bound {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.GeneratedSublattice S) : d.compact_chart_density_gluing S (ev 0 e) ≤ 2 * scaled_observable_preserves_invariant_tensors (e + 1) := by
  have hnorm : rational_matrix_height_bound (cast_int_matrix ℚ (ev 0 e)) 1 := fun k i => by
    simp [cast_int_matrix, ev_apply_eq_ev_proj, abs_pow, pow_le_one₀]
  simpa [d.density_cast_int_matrix hS] using d.matrix_weight_le_rank_bound hS one_pos hnorm

theorem degree_filtration_integral_bound (h₀ : E.uniform_polynomial_criterion (0, 1)) (e : ℕ) : A.local_component_lifting (ev 0 (e + 1)) (E.map_111 (e + 1)) ≤
    d.deg (E.map_111 e) - d.deg (E.map_111 (e + 1)) + 4 * scaled_observable_preserves_invariant_tensors (2 * e + 2) := by
  have hW := generated_sublattice_of_weight_parity E.toData_1 E.fin
  have exists_det_difference_representation := local_image_succ E h₀ e ▸ degree_transform_le d (hW e)
  have wed_100 := chart_eval_bound d (hW (e + 1))
  unfold SubspaceDegree.compact_chart_density_gluing at wed_100
  linarith [d.nonpos _ (generated_sublattice_map_2 (cast_int_matrix ℚ (ev 0 (e + 1))) (hW (e + 1))),
    integral_bound_mono_1 (show e + 1 + 1 ≤ 2 * e + 2 by omega), integral_bound_mono_1 (show 2 * e + 1 ≤ 2 * e + 2 by omega)]

theorem one_le_height_3 (hR : 1 ≤ E.arithmetic_compatibility_of_three_comparisons) : 1 ≤ E.H := by
  obtain ⟨v⟩ : Nonempty (Fin k) := by
    by_contra hk
    simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, not_nonempty_iff.1 hk] at hR
  by_contra hH
  have hz : E.exists_factorial_unit_threshold_of_std v = 0 := by
    ext i j
    have h := Finset.sup_le_iff.1 (E.bound v) (i, j) (Finset.mem_univ _)
    simp only [Matrix.zero_apply] at h ⊢
    omega
  simpa [hz] using E.one v

theorem sum_log_bounds_le {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * scaled_observable_preserves_invariant_tensors (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hle_101 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h_loc_14487 : (2 : ℝ) * (4 * R) ≤ (2 * H * R) ^ 3 := by
    have h := one_le_mul_of_one_le_of_one_le hle_101 hR1
    nlinarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ R) hle_101,
      mul_le_mul h h zero_le_one (by positivity)]
  have exh_100 := Real.log_le_log (by positivity) h_loc_14487
  simp only [scaled_observable_preserves_invariant_tensors, Real.log_pow] at exh_100 ⊢
  push_cast at exh_100 ⊢
  nlinarith [mul_le_mul_of_nonneg_left exh_100 (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)]

def hypersurface_stabilizer_condition (ℓ : Nat.Primes) : ℝ := ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), A.prime_subspace_weight ℓ (ev 0 (e + 1)) (E.map_111 (e + 1))

theorem hypersurface_stabilizer_nonneg (ℓ : Nat.Primes) : 0 ≤ hypersurface_stabilizer_condition E ℓ :=
  Finset.sum_nonneg fun _ _ => by simp [matrix_weight_eq_to_real]

theorem valuation_comparison_integral_bound (h₀ : E.uniform_polynomial_criterion (0, 1)) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, hypersurface_stabilizer_condition E ℓ * Real.log ℓ ≤ -d.deg (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) + 2 * E.arithmetic_compatibility_of_three_comparisons * (4 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons)) := by
  have hW := generated_sublattice_of_weight_parity E.toData_1 E.fin
  simp only [hypersurface_stabilizer_condition, mul_comm _ (Real.log _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum
    (g := fun e => d.deg (E.map_111 e) - d.deg (E.map_111 (e + 1)) + 4 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons)) fun e he => ?_).trans ?_
  · have h := degree_filtration_integral_bound d E h₀ e
    unfold DenseRationalPlaceSystem.local_component_lifting at h
    linarith [(summable_log_prime_matrix_measure (d.summable (ev 0 (e + 1)) _ (hW (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (by simp [matrix_weight_eq_to_real]),
      integral_bound_mono_1 (show 2 * e + 2 ≤ 4 * E.arithmetic_compatibility_of_three_comparisons by simp at he; omega)]
  · rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun e => d.deg (E.map_111 e)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast
    linarith [d.nonpos _ (hW 0)]

theorem quadratic_logarithmic_valuation_bound {C₀ C : ℝ} (hC₀ : d.degree_and_prime_error_bounds C₀) (hC : C₀ + 96 ≤ C) (h₀ : E.uniform_polynomial_criterion (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, hypersurface_stabilizer_condition E ℓ * Real.log ℓ ≤ ∑ v, d.D (E.z v) + C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := by
  rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with hR | hR
  · simp [hypersurface_stabilizer_condition, hR, Finset.sum_nonneg fun v _ => d.degree_nonneg_of_rank_zero (E.fin v)]
  have hH := one_le_height_3 E hR
  have hL : 0 ≤ Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := Real.log_nonneg (by norm_cast; nlinarith)
  have hei_109 := (hC₀ E (2 * E.arithmetic_compatibility_of_three_comparisons) (by omega) hR).1
  rw [Finset.sum_neg_distrib] at hei_109
  nlinarith [valuation_comparison_integral_bound d E h₀ s, sum_log_bounds_le hR hH,
    mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.arithmetic_compatibility_of_three_comparisons : ℝ)) hL)]

end Ari_102.PolynomialMatrixMethods
