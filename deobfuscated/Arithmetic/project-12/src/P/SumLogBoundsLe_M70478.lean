module

public import P.MatrixActionMemOfMapsLe_M07785
public import P.ExistsBoundedIndexSpanningFamily_M22145
import P.Core_M38654

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace PrimeMatrixConstructions
open DenseRationalPlaceSystem weighted_atlas_transform int_102.Sub
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {p : ℤ × ℤ}

theorem one_le_valuation_max_coordinate (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem height_eq_log_den (h : p.1.natAbs < p.2.natAbs) : ht p = Real.log |(p.2 : ℝ)| := by
  rw [ht, max_eq_right h.le, Nat.cast_natAbs, Int.cast_abs]

theorem binary_monomial_row_height (p : ℤ × ℤ) (j : ℕ) :
    rational_matrix_height_bound (binary_monomial_row (eventually_bounded_family_relation_of_mem_adjoin p) (j + 1)) (((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j) := fun _ i => by
  have h₁ : |(p.1 : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_left _ _
  have h₂ : |(p.2 : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_right _ _
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [binary_monomial_row, eventually_bounded_family_relation_of_mem_adjoin, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow]
  gcongr

theorem local_divisor_weight_of_coprime (ν : LocalDivisorSpaces A) (h : IsCoprime p.1 p.2) {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.GeneratedSublattice S) :
    d.local_divisor_weight_1 ν (prime_degree_bounds_map_cast_int_matrix (linear_form_mul_matrix p.2 (-p.1) e) S) ≤ d.local_divisor_weight_1 ν S - Fin_101.eta_100 S * ht p + 2 * scaled_observable_preserves_invariant_tensors (2 * e + 1) := by
  obtain ⟨s, hs⟩ := exists_left_inverse_linear_form_matrix h.symm.neg_right e
  have div := d.height_lower_bound_matrix_log hS h
  rw [← Int.cast_neg, ← cast_linear_form_matrix, d.density_cast_int_matrix hS, d.split_matrix_decomposition ν hs hS] at div
  linarith

theorem subspace_degree_succ_bound (h : IsCoprime p.1 p.2) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.GeneratedSublattice S) :
    d.compact_chart_density_gluing S (binary_monomial_row p (j + 1)) ≤ j * ht p * Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (binary_monomial_row p (j + 1)) S) + 2 * scaled_observable_preserves_invariant_tensors (j + 2) := by
  have pos : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast one_le_valuation_max_coordinate h
  have K := d.matrix_weight_le_rank_bound hS (pow_pos pos j) (binary_monomial_row_height p j)
  rw [← cast_binary_monomial_row, d.density_cast_int_matrix hS, Real.log_pow, Fintype.card_fin, Fintype.card_unit] at K
  rw [ht]
  linarith

def toTow_100 (s : ℚ) (R e : ℕ) : Matrix (Fin (2 * R + 1)) (Fin e) ℚ :=
  fun i j => if (i : ℕ) = 2 * R - j then s ^ (j - 2 * R) else 0

theorem rational_transform_height_le_one {s : ℚ} (hs : |s| ≤ 1) (R e : ℕ) : rational_matrix_height_bound (toTow_100 s R e) 1 := fun i j => by
  rw [toTow_100]
  split_ifs
  · exact_mod_cast (abs_pow s _).trans_le (pow_le_one₀ (abs_nonneg s) hs)
  · simp

theorem map_steps_le_odd_block {z : A.M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) (s : ℚ) (e : ℕ) :
    (deriv_eq_sum_of_weighted_sum fun j : Fin e => z.step (R - j)).map (toTow_100 s R e) ≤ odd_block_subobject z R := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_coordinate_product_iff _ _).2 fun i => matrix_action_mem_of_maps_le fun j => ?_
  rw [toTow_100]
  split_ifs with h
  · refine Submodule.smul_mem _ _ ?_
    rcases le_total (j : ℕ) (2 * R) with hj | hj
    · rw [h, Nat.cast_sub hj, show ((2 * R : ℕ) : ℝ) - j - R = R - j by push_cast; ring]
      exact (mem_coordinate_product_iff _ _).1 hx j
    · rw [h, Nat.sub_eq_zero_of_le hj, Nat.cast_zero, zero_sub, hz.2.1]
      exact subfield_condition_top _
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem binary_monomial_row_eq_smul_mul {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (R j : ℕ) : binary_monomial_row (a, b) (j + 1) =
    (b ^ j * (a / b) ^ R) • (rational_row_matrix (b / a) R * toTow_100 (a / b) R (j + 1)) := by
  ext u i
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have hs : a / b ≠ 0 := div_ne_zero ha hb
  have entry : (rational_row_matrix (b / a) R * toTow_100 (a / b) R (j + 1)) u i = (a / b) ^ ((i : ℤ) - R) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨2 * R - i, by omega⟩
      (fun l _ hl => by rw [toTow_100, ite_eq_right fun e => hl (Fin.ext e), mul_zero]) (by simp),
      rational_row_matrix, toTow_100, ite_eq_left rfl, ← inv_div a b, inv_zpow', ← zpow_natCast, ← zpow_add₀ hs]
    congr 1
    simp only
    omega
  rw [Matrix.smul_apply, entry, smul_eq_mul, mul_assoc, ← zpow_natCast (a / b) R, ← zpow_add₀ hs, add_sub_cancel,
    zpow_natCast, binary_monomial_row, add_tsub_cancel_right, div_pow, pow_sub₀ _ hb hi]
  ring

theorem degree_bound_of_step_span (h₀ : p.1 ≠ 0) (h : p.1.natAbs < p.2.natAbs) {z : A.M.F} {R : ℕ} (fin : A.type_a_weight_parity_condition z)
    (hz : is_bounded_integral_filtration z R) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.GeneratedSublattice S)
    (le : S ≤ deriv_eq_sum_of_weighted_sum fun i : Fin (j + 1) => z.step (R - i)) :
    d.compact_chart_density_gluing S (binary_monomial_row p (j + 1)) ≤
      (j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) * Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (binary_monomial_row p (j + 1)) S) +
      d.finite_support_mul_log_norm (odd_block_subobject z R) (rational_row_matrix (p.2 / p.1) R) (prime_degree_bounds_map_cast_int_matrix (binary_monomial_row p (j + 1)) S) + 3 * scaled_observable_preserves_invariant_tensors (2 * R + 1 + (j + 1)) := by
  have ha : (p.1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₀
  have hb : (p.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have hs : |(p.1 / p.2 : ℚ)| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 hb), ← Int.cast_abs, ← Int.cast_abs, Int.cast_le,
      ← Int.natCast_natAbs, ← Int.natCast_natAbs, Nat.cast_le]
    exact h.le
  have inf := d.generated_sublattice_congruence_bound (generated_odd_block fin R) hS (t := rational_row_matrix (p.2 / p.1) R) (t' := binary_monomial_row (eventually_bounded_family_relation_of_mem_adjoin p) (j + 1))
    (mul_ne_zero (pow_ne_zero j hb) (pow_ne_zero R (div_ne_zero ha hb))) (rational_transform_height_le_one hs R _)
    ((map_monomial_1 _ le).trans (map_steps_le_odd_block hz _ _))
    (by rw [← binary_monomial_row_eq_smul_mul ha hb, eventually_bounded_family_relation_of_mem_adjoin, sub_self, matrix_preimage_zero]; exact le_top)
  have log : Real.log |((p.2 ^ j * (p.1 / p.2) ^ R : ℚ) : ℝ)| =
      j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
    have ha' : (p.1 : ℝ) ≠ 0 := by exact_mod_cast ha
    have hb' : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    simp only [height_eq_log_den h, Real.log_abs, Real.log_mul (pow_ne_zero j hb') (pow_ne_zero R (div_ne_zero ha' hb')),
      Real.log_pow, Real.log_div ha' hb', Real.log_div hb' ha']
    ring
  rw [log, ← cast_binary_monomial_row, d.density_cast_int_matrix hS, Fintype.card_fin, Fintype.card_fin] at inf
  linarith

theorem degree_filtration_le_step_sum {k : ℕ} (E : IntegralUnimodularTuple A k) {v : Fin k} (h : E.exists_factorial_unit_threshold_of_std v = 1) (e : ℕ) :
    E.map_111 e ≤ deriv_eq_sum_of_weighted_sum fun j : Fin e => (E.z v).step (E.R v - j) := by
  refine (iInf_le _ v).trans_eq ?_
  rw [E.cast, ← cast_symmetric_power_matrix, h, symmetric_power_matrix_one, cast_int_matrix, Matrix.map_one _ Int.cast_zero Int.cast_one, int_102.Sub.map_one_1]

theorem sum_log_bounds_le (R : ℕ) : (2 * R : ℕ) * (5 * scaled_observable_preserves_invariant_tensors (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : scaled_observable_preserves_invariant_tensors (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [scaled_observable_preserves_invariant_tensors, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

end PrimeMatrixConstructions
end Ari_102
