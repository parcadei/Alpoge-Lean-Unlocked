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
  ext i j
  simp [linear_form_mul_matrix]

theorem succ_index_matrix_mul_eq_one (e : ℕ) : reindex_matrix ℤ (Fin.succ : Fin e → Fin (e + 1)) * total_degree_rename_mul_var_le e = 1 := by
  rw [row_selection_mul]
  ext i j
  simp [linear_form_mul_matrix, Matrix.one_apply, Fin.ext_iff]

theorem local_image_succ (h₀ : E.uniform_polynomial_criterion (0, 1)) (e : ℕ) :
    local_bound_matrix_image (ev 0 (e + 1)) (E.map_111 (e + 1)) = prime_degree_bounds_map_cast_int_matrix (total_degree_rename_mul_var_le e) (E.map_111 e) := by
  have off : E.uniform_polynomial_criterion (0, -1) := ⟨by simp, fun v => by simpa [Data_1.polynomial_expression_bound_map_of_monomials] using h₀.2 v⟩
  rw [local_bound_matrix_image, prime_degree_bounds_map_cast_int_matrix, cast_eval_eq_monomial_row, linear_form_identity_matrix, binary_monomial_bound_of_ne_zero (by simp), ← E.pullback_degree_filtration_eq off e, map_inf_preimage_eq, inf_comm]
  simp

theorem degree_transform_le {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.GeneratedSublattice S) :
    d.deg (prime_degree_bounds_map_cast_int_matrix (total_degree_rename_mul_var_le e) S) ≤ d.deg S + 2 * scaled_observable_preserves_invariant_tensors (2 * e + 1) := by
  have div := d.height_lower_bound_matrix_log hS (p := (0, 1)) isCoprime_one_right
  have split := d.split_matrix_decomposition (LocalDivisorSpaces.triv A) (succ_index_matrix_mul_eq_one e) hS
  rw [d.trivial_divisor_degree, d.trivial_divisor_degree, ← d.density_cast_int_matrix hS, linear_form_identity_matrix] at split
  simp only [ht, Int.natAbs_zero, Int.natAbs_one, zero_le, max_eq_right, Nat.cast_one, Real.log_one, mul_zero,
    Int.cast_one, Int.cast_zero, neg_zero] at div
  linarith

theorem chart_eval_bound {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.GeneratedSublattice S) : d.compact_chart_density_gluing S (ev 0 e) ≤ 2 * scaled_observable_preserves_invariant_tensors (e + 1) := by
  have norm : rational_matrix_height_bound (cast_int_matrix ℚ (ev 0 e)) 1 := fun k i => by
    rcases Nat.eq_zero_or_pos i with h | h
    · simp [ev_apply_eq_ev_proj, h]
    · simp [ev_apply_eq_ev_proj, h.ne']
  simpa [d.density_cast_int_matrix hS] using d.matrix_weight_le_rank_bound hS one_pos norm

theorem degree_filtration_integral_bound (h₀ : E.uniform_polynomial_criterion (0, 1)) (e : ℕ) : A.local_component_lifting (ev 0 (e + 1)) (E.map_111 (e + 1)) ≤
    d.deg (E.map_111 e) - d.deg (E.map_111 (e + 1)) + 4 * scaled_observable_preserves_invariant_tensors (2 * e + 2) := by
  have word := generated_sublattice_of_weight_parity E.toData_1 E.fin
  have h₁ := chart_eval_bound d (word (e + 1))
  have h₂ := degree_transform_le d (word e)
  have h₃ := d.nonpos _ (generated_sublattice_map_2 (cast_int_matrix ℚ (ev 0 (e + 1))) (word (e + 1)))
  have h₄ : scaled_observable_preserves_invariant_tensors (e + 1 + 1) ≤ scaled_observable_preserves_invariant_tensors (2 * e + 2) := integral_bound_mono_1 (by omega)
  have h₅ : scaled_observable_preserves_invariant_tensors (2 * e + 1) ≤ scaled_observable_preserves_invariant_tensors (2 * e + 2) := integral_bound_mono_1 (by omega)
  rw [SubspaceDegree.compact_chart_density_gluing, local_image_succ E h₀] at h₁
  linarith

theorem one_le_height_3 (hR : 1 ≤ E.arithmetic_compatibility_of_three_comparisons) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.exists_factorial_unit_threshold_of_std v = 0 := by
    ext i j
    have : (E.exists_factorial_unit_threshold_of_std v i j).natAbs ≤ valued_linear_size (E.exists_factorial_unit_threshold_of_std v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.exists_factorial_unit_threshold_of_std v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem sum_log_bounds_le {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * scaled_observable_preserves_invariant_tensors (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have h_le_7456 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) h_le_7456
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [scaled_observable_preserves_invariant_tensors]
  push_cast at this ⊢
  linarith

def hypersurface_stabilizer_condition (ℓ : Nat.Primes) : ℝ := ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), A.prime_subspace_weight ℓ (ev 0 (e + 1)) (E.map_111 (e + 1))

theorem hypersurface_stabilizer_nonneg (ℓ : Nat.Primes) : 0 ≤ hypersurface_stabilizer_condition E ℓ := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem valuation_comparison_integral_bound (h₀ : E.uniform_polynomial_criterion (0, 1)) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, hypersurface_stabilizer_condition E ℓ * Real.log ℓ ≤ -d.deg (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) + 2 * E.arithmetic_compatibility_of_three_comparisons * (4 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons)) := by
  have word := generated_sublattice_of_weight_parity E.toData_1 E.fin
  have one : ∀ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), ∑ ℓ ∈ s, A.prime_subspace_weight ℓ (ev 0 (e + 1)) (E.map_111 (e + 1)) * Real.log ℓ ≤
      d.deg (E.map_111 e) - d.deg (E.map_111 (e + 1)) + 4 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons) := fun e he => by
    have part := (summable_log_prime_matrix_measure (d.summable (ev 0 (e + 1)) _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    have height_margin_inequality : scaled_observable_preserves_invariant_tensors (2 * e + 2) ≤ scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons) := integral_bound_mono_1 (by have := Finset.mem_range.1 he; omega)
    simp only [mul_comm _ (Real.log _)]
    exact part.trans ((degree_filtration_integral_bound d E h₀ e).trans (by linarith))
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' fun e => d.deg (E.map_111 e), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_comm] at sum
  simp only [hypersurface_stabilizer_condition, Finset.sum_mul]
  push_cast at sum
  linarith [d.nonpos _ (word 0)]

theorem quadratic_logarithmic_valuation_bound {C₀ C : ℝ} (hC₀ : d.degree_and_prime_error_bounds C₀) (hC : C₀ + 96 ≤ C) (h₀ : E.uniform_polynomial_criterion (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, hypersurface_stabilizer_condition E ℓ * Real.log ℓ ≤ ∑ v, d.D (E.z v) + C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := by
  rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with hR | hR
  · simpa [hypersurface_stabilizer_condition, hR] using Finset.sum_nonneg fun v _ => d.degree_nonneg_of_rank_zero (E.fin v)
  have recursive_weight_bound := (hC₀ E (2 * E.arithmetic_compatibility_of_three_comparisons) (Nat.le_succ _) hR).1
  have log : 0 ≤ Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)
  have := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.arithmetic_compatibility_of_three_comparisons : ℝ)) log)
  rw [Finset.sum_neg_distrib] at recursive_weight_bound
  linarith [valuation_comparison_integral_bound d E h₀ s, sum_log_bounds_le hR (one_le_height_3 E hR)]

end Ari_102.PolynomialMatrixMethods
