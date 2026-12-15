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
  by_contra
  exact not_isCoprime_zero_zero (by rwa [show p.1 = 0 by omega, show p.2 = 0 by omega] at h)

theorem height_eq_log_den (h : p.1.natAbs < p.2.natAbs) : ht p = Real.log |(p.2 : ℝ)| := by
  rw [ht, max_eq_right h.le, Nat.cast_natAbs, Int.cast_abs]

theorem binary_monomial_row_height (p : ℤ × ℤ) (j : ℕ) :
    rational_matrix_height_bound (binary_monomial_row (eventually_bounded_family_relation_of_mem_adjoin p) (j + 1)) (((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j) := by
  intro _ i
  have le : ∀ x : ℤ, x.natAbs ≤ max p.1.natAbs p.2.natAbs → |(x : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) :=
    fun x hx => by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hx
  simp only [binary_monomial_row, eventually_bounded_family_relation_of_mem_adjoin, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow, Nat.add_sub_cancel]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le _ (le_max_left _ _)) _)
    (pow_le_pow_left₀ (abs_nonneg _) (le _ (le_max_right _ _)) _) (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 i.2)]

theorem local_divisor_weight_of_coprime (ν : LocalDivisorSpaces A) (h : IsCoprime p.1 p.2) {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.GeneratedSublattice S) :
    d.local_divisor_weight_1 ν (prime_degree_bounds_map_cast_int_matrix (linear_form_mul_matrix p.2 (-p.1) e) S) ≤ d.local_divisor_weight_1 ν S - Fin_101.eta_100 S * ht p + 2 * scaled_observable_preserves_invariant_tensors (2 * e + 1) := by
  obtain ⟨s, hs⟩ := exists_left_inverse_linear_form_matrix h.symm.neg_right e
  have split := d.split_matrix_decomposition ν hs hS
  have low := d.height_lower_bound_matrix_log hS h
  rw [← Int.cast_neg, ← cast_linear_form_matrix, d.density_cast_int_matrix hS] at low
  linarith

theorem subspace_degree_succ_bound (h : IsCoprime p.1 p.2) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.GeneratedSublattice S) :
    d.compact_chart_density_gluing S (binary_monomial_row p (j + 1)) ≤ j * ht p * Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (binary_monomial_row p (j + 1)) S) + 2 * scaled_observable_preserves_invariant_tensors (j + 2) := by
  have pos : (0 : ℝ) < ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j := pow_pos (by exact_mod_cast one_le_valuation_max_coordinate h) _
  have up := d.matrix_weight_le_rank_bound hS pos (binary_monomial_row_height p j)
  rw [← cast_binary_monomial_row, d.density_cast_int_matrix hS, Real.log_pow, Fintype.card_fin, Fintype.card_unit] at up
  rw [ht]
  linarith

def toTow_100 (s : ℚ) (R e : ℕ) : Matrix (Fin (2 * R + 1)) (Fin e) ℚ :=
  fun i j => if (i : ℕ) = 2 * R - j then s ^ (j - 2 * R) else 0

theorem rational_transform_height_le_one {s : ℚ} (hs : |s| ≤ 1) (R e : ℕ) : rational_matrix_height_bound (toTow_100 s R e) 1 := by
  have hs' : |(s : ℝ)| ≤ 1 := by rw [← Rat.cast_abs]; exact_mod_cast hs
  intro i j
  simp only [toTow_100]
  split_ifs
  · rw [Rat.cast_pow, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hs'
  · simp

theorem map_steps_le_odd_block {z : A.M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) (s : ℚ) (e : ℕ) :
    (deriv_eq_sum_of_weighted_sum fun j : Fin e => z.step (R - j)).map (toTow_100 s R e) ≤ odd_block_subobject z R := by
  refine int_102.Sub.subobject_le_iff.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  rw [weighted_atlas_transform.mem_coordinate_product_iff] at hx
  refine (weighted_atlas_transform.mem_coordinate_product_iff _ _).2 fun i => matrix_action_mem_of_maps_le fun j => ?_
  simp only [toTow_100]
  split_ifs with hij
  · refine Submodule.smul_mem _ _ ?_
    by_cases hj : (j : ℕ) ≤ 2 * R
    · have : ((i : ℕ) : ℝ) - R = R - (j : ℕ) := by
        rw [hij, Nat.cast_sub hj]
        push_cast
        ring
      rw [this]
      exact hx j
    · have : (i : ℕ) = 0 := by omega
      rw [this, Nat.cast_zero, zero_sub, hz.2.1]
      exact int_102.Sub.subfield_condition_top _
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem binary_monomial_row_eq_smul_mul {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (R j : ℕ) : binary_monomial_row (a, b) (j + 1) =
    (b ^ j * (a / b) ^ R) • (rational_row_matrix (b / a) R * toTow_100 (a / b) R (j + 1)) := by
  have hx : a / b ≠ 0 := div_ne_zero ha hb
  ext _ k
  have hk : (k : ℕ) ≤ j := Nat.lt_succ_iff.1 k.2
  simp only [binary_monomial_row, Matrix.smul_apply, Matrix.mul_apply, rational_row_matrix, toTow_100, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single ⟨2 * R - k, by omega⟩ (fun i _ hi => by simp only [ne_eq, Fin.ext_iff] at hi; simp [hi])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte]
  have lhs : a ^ (k : ℕ) * b ^ (j - k) = b ^ j * (a / b) ^ (k : ℕ) := by
    rw [div_pow, show b ^ j = b ^ (k : ℕ) * b ^ (j - k) by rw [← pow_add, Nat.add_sub_cancel' hk]]
    field_simp
  rw [Nat.add_sub_cancel, lhs, ← inv_div a b, inv_zpow', ← zpow_natCast (a / b) R, ← zpow_natCast (a / b) (k - 2 * R),
    ← zpow_natCast (a / b) k, mul_assoc, ← zpow_add₀ hx, ← zpow_add₀ hx]
  congr 2
  omega

theorem degree_bound_of_step_span (h₀ : p.1 ≠ 0) (h : p.1.natAbs < p.2.natAbs) {z : A.M.F} {R : ℕ} (fin : A.type_a_weight_parity_condition z)
    (hz : is_bounded_integral_filtration z R) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.GeneratedSublattice S)
    (le : S ≤ deriv_eq_sum_of_weighted_sum fun i : Fin (j + 1) => z.step (R - i)) :
    d.compact_chart_density_gluing S (binary_monomial_row p (j + 1)) ≤
      (j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) * Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (binary_monomial_row p (j + 1)) S) +
      d.finite_support_mul_log_norm (odd_block_subobject z R) (rational_row_matrix (p.2 / p.1) R) (prime_degree_bounds_map_cast_int_matrix (binary_monomial_row p (j + 1)) S) + 3 * scaled_observable_preserves_invariant_tensors (2 * R + 1 + (j + 1)) := by
  have h₂ : p.2 ≠ 0 := fun e => by rw [e] at h; simp at h
  have a0 : (p.1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₀
  have exi_122 : (p.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₂
  have small : |(p.1 : ℚ) / p.2| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 exi_122), ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, Int.abs_eq_natAbs,
      Int.abs_eq_natAbs]
    exact_mod_cast h.le
  have q0 : (p.2 : ℚ) ^ j * ((p.1 : ℚ) / p.2) ^ R ≠ 0 := mul_ne_zero (pow_ne_zero _ exi_122) (pow_ne_zero _ (div_ne_zero a0 exi_122))
  have up := d.generated_sublattice_congruence_bound (t := rational_row_matrix ((p.2 : ℚ) / p.1) R) (t' := binary_monomial_row (eventually_bounded_family_relation_of_mem_adjoin p) (j + 1)) (generated_odd_block fin R)
    hS q0 (rational_transform_height_le_one small R (j + 1)) ((int_102.Sub.map_monomial_1 _ le).trans (map_steps_le_odd_block hz _ _))
    (by rw [show eventually_bounded_family_relation_of_mem_adjoin p = ((p.1 : ℚ), (p.2 : ℚ)) from rfl, binary_monomial_row_eq_smul_mul a0 exi_122, sub_self, int_102.Sub.matrix_preimage_zero]; exact le_top)
  rw [← cast_binary_monomial_row, d.density_cast_int_matrix hS, Fintype.card_fin, Fintype.card_fin] at up
  have exh_100 : Real.log |(((p.2 : ℚ) ^ j * ((p.1 : ℚ) / p.2) ^ R : ℚ) : ℝ)| =
      j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
    have a1 : |(p.1 : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 h₀)
    have evr_100 : |(p.2 : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 h₂)
    rw [height_eq_log_den h]
    push_cast
    rw [abs_mul, abs_pow, abs_pow, abs_div, abs_div, Real.log_mul (pow_ne_zero _ evr_100) (pow_ne_zero _ (div_ne_zero a1 evr_100)),
      Real.log_pow, Real.log_pow, Real.log_div a1 evr_100, Real.log_div evr_100 a1]
    ring
  rw [exh_100] at up
  linarith

theorem degree_filtration_le_step_sum {k : ℕ} (E : IntegralUnimodularTuple A k) {v : Fin k} (h : E.exists_factorial_unit_threshold_of_std v = 1) (e : ℕ) :
    E.map_111 e ≤ deriv_eq_sum_of_weighted_sum fun j : Fin e => (E.z v).step (E.R v - j) := by
  have hg : E.g v = 1 := by rw [E.cast v, h, cast_int_matrix, Matrix.map_one Int.cast Int.cast_zero Int.cast_one]
  refine (iInf_le _ v).trans ?_
  rw [hg, symmetric_power_matrix_one, int_102.Sub.map_one_1]

theorem sum_log_bounds_le (R : ℕ) : (2 * R : ℕ) * (5 * scaled_observable_preserves_invariant_tensors (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [scaled_observable_preserves_invariant_tensors]
  have maximal_valuation_difference : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have analytic_at_of_local_condition : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have h_loc_19327 : 0 ≤ Real.log (2 * ((4 * R + 1 : ℕ) : ℝ)) := Real.log_nonneg (by push_cast; linarith)
  have exponential_coordinate_list : Real.log (2 * ((4 * R + 1 : ℕ) : ℝ)) ≤ 4 * Real.log (2 * R) := by
    rw [show (4 : ℝ) * Real.log (2 * R) = Real.log ((2 * R) ^ 4) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    push_cast
    nlinarith [mul_le_mul maximal_valuation_difference maximal_valuation_difference zero_le_one (by linarith : (0 : ℝ) ≤ R)]
  simp only [scaled_observable_preserves_invariant_tensors]
  push_cast at h_loc_19327 exponential_coordinate_list ⊢
  nlinarith [mul_le_mul_of_nonneg_left exponential_coordinate_list (by positivity : (0 : ℝ) ≤ 10 * R * (4 * R + 1)),
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ R - 1) (by linarith : (0 : ℝ) ≤ R)) analytic_at_of_local_condition]

end PrimeMatrixConstructions
end Ari_102
