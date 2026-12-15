import P.WeightedNormMulLe_M21367

open scoped BigOperators
noncomputable section
namespace w_arith.Flat.One.PolynomialEvaluation_8
open MvPolynomial translated_modular_norm w_arith.ridout_form_condition w_arith.ridout_form_condition.ValuationOperatorBounds

theorem linear_count_le_log_cube {r : ℕ} (f : AdmissiblePolynomialFamily r) : f.e ≤ r ^ 2 := by
  obtain ⟨j, _ | i⟩ := f
  · exact Nat.le_self_pow two_ne_zero r
  · exact i.2

theorem exists_radius_estimate {r : ℕ} (q : SevenIndexConstraint r) : 0 < weighted_norm_mul_le r q ∧ weighted_norm_mul_le r q ≤ 12 * r ^ 2 + 9 := by
  have h := Nat.le_self_pow two_ne_zero r
  rcases q with i | ⟨⟨j, _ | i⟩, s⟩
  · exact ⟨one_pos, by show 1 ≤ _; omega⟩
  · fin_cases s
    · show 0 < 1 ∧ 1 ≤ _; omega
    · show 0 < 2 ∧ 2 ≤ _; omega
    · show 0 < r + 1 ∧ r + 1 ≤ _; omega
  · have := i.2
    fin_cases s
    · show 0 < 4 ∧ 4 ≤ _; omega
    · show 0 < 8 * ((i : ℕ) + 1) + 9 ∧ 8 * ((i : ℕ) + 1) + 9 ≤ _; omega
    · show 0 < 12 * ((i : ℕ) + 1) + 8 ∧ 12 * ((i : ℕ) + 1) + 8 ≤ _; omega

theorem deg_101 (t : ℕ) : 324 ≤ relation_term_weight t ^ 2 ∧
    cross_ratios_in_subfield (pow_four_half_size_sub_one 3 (tuple_height t)) * tuple_height t ≤ polynomial_index_count (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) ∧
    polynomial_index_count (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) ≤ arithmetic_degree_bound_4 (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) ∧
    1 ≤ arithmetic_degree_bound_4 (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) ∧
    20 * relation_term_weight t ^ 2 * arithmetic_degree_bound_4 (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) ≤ residue_degree_eq_finrank_of_surjective t := by
  refine ⟨Nat.pow_le_pow_left (show 18 ≤ relation_term_weight t by unfold relation_term_weight marked_ideal_order; omega) 2,
    Nat.mul_le_mul (Nat.le_mul_of_pos_left _ two_pos) (Nat.le_add_right _ _), Nat.le_mul_of_pos_left _ (Nat.succ_pos _),
    ?_, Nat.le_add_right _ _⟩
  unfold arithmetic_degree_bound_4 polynomial_index_count cross_ratios_in_subfield polynomial_size_bound_add_three
  exact Nat.succ_le_of_lt (by positivity)

theorem relation_weight_sq_le_bound (t : ℕ) : 20 * relation_term_weight t ^ 2 ≤ residue_degree_eq_finrank_of_surjective t :=
  (Nat.le_mul_of_pos_right _ (deg_101 t).2.2.2.1).trans (deg_101 t).2.2.2.2

theorem exponent_le_sum_exponent_of_injective (t : ℕ) (q : SevenIndexConstraint (relation_term_weight t)) : 0 < weighted_norm_mul_le (relation_term_weight t) q ∧ weighted_norm_mul_le (relation_term_weight t) q ≤ residue_degree_eq_finrank_of_surjective t := by
  have h₁ := exists_radius_estimate q
  have h₂ := relation_weight_sq_le_bound t
  have h₃ := (deg_101 t).1
  omega

theorem polynomial_degree_le_residue_bound (t : ℕ) : arithmetic_degree_bound_4 (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) ≤ residue_degree_eq_finrank_of_surjective t :=
  (Nat.le_mul_of_pos_left _ (by have := (deg_101 t).1; omega)).trans (deg_101 t).2.2.2.2

theorem height_bound_of_local_bounds (t : ℕ) (f : AdmissiblePolynomialFamily (relation_term_weight t)) : f.local_exponent_sum_sub_correction (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) ≤ residue_degree_eq_finrank_of_surjective t := by
  obtain ⟨-, h₁, h₂, -, h₃⟩ := deg_101 t
  refine ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
    (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (linear_count_le_log_cube f)))))).trans (le_trans ?_ h₃)
  rw [mul_left_comm]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by norm_num)) (h₁.trans h₂)

private theorem abs_coeff_monomial_le_one {ι : Type} (s a : ι →₀ ℕ) {c : ℤ} (hc : |c| ≤ 1) : |(monomial s c).coeff a| ≤ 1 := by
  classical
  rw [coeff_monomial]
  split_ifs
  · exact hc
  · simp

theorem is_form_of_homogeneous (t : ℕ) (q : SevenIndexConstraint (relation_term_weight t)) {n : ℕ} (hn : n ≤ residue_degree_eq_finrank_of_surjective t) :
    IsForm_1 (residue_degree_eq_finrank_of_surjective t) (weighted_norm_mul_le (relation_term_weight t)) (X q ^ n) (n * weighted_norm_mul_le (relation_term_weight t) q) := by
  refine ⟨(totalDegree_X_pow q n).trans_le hn, fun a => ?_, (isWeightedHomogeneous_X ℤ _ q).pow n, ?_⟩
  · rw [X_pow_eq_monomial]
    exact (abs_coeff_monomial_le_one _ a (by simp)).trans (one_le_pow₀ one_le_two)
  · rw [sq]
    exact Nat.mul_le_mul hn (exponent_le_sum_exponent_of_injective t q).2

theorem weighted_norm_estimate (t : ℕ) (f : AdmissiblePolynomialFamily (relation_term_weight t)) :
    IsForm_1 (residue_degree_eq_finrank_of_surjective t) (weighted_norm_mul_le (relation_term_weight t)) f.rational_shadow_estimate (f.weighted_norm_mul_le 2 + 1) := by
  have h₁ := relation_weight_sq_le_bound t
  have h₂ := (deg_101 t).1
  have h₃ := linear_count_le_log_cube f
  have h₄ : f.weighted_norm_mul_le 2 ≤ 12 * relation_term_weight t ^ 2 + 9 := (exists_radius_estimate (.inr (f, 2))).2
  have hw : f.e * f.weighted_norm_mul_le 0 + f.weighted_norm_mul_le 1 = f.weighted_norm_mul_le 2 + 1 := by
    obtain ⟨j, _ | i⟩ := f
    · show relation_term_weight t * 1 + 2 = relation_term_weight t + 1 + 1
      omega
    · show (i + 1 : ℕ) * 4 + (8 * (i + 1 : ℕ) + 9) = 12 * (i + 1 : ℕ) + 8 + 1
      omega
  have hrel : f.rational_shadow_estimate = monomial (Finsupp.single (.inr (f, 2)) 1 + Finsupp.single (.inl 1) 1) 1 +
      monomial (Finsupp.single (.inr (f, 2)) 1 + Finsupp.single (.inl 0) 1) (-coordinate_derivative_of_simple_root f.1) +
      monomial (Finsupp.single (.inr (f, 0)) f.e + Finsupp.single (.inr (f, 1)) 1) (-1) := by
    simp only [AdmissiblePolynomialFamily.rational_shadow_estimate, exists_branched_fibers_and_pullback, monomial_single_add, ← C_mul_X_pow_eq_monomial, map_neg, map_one, eq_intCast,
      Int.cast_one]
    ring
  have scaled_root_bound : |-coordinate_derivative_of_simple_root f.1| ≤ 1 := by
    generalize f.1 = j
    fin_cases j <;> simp [coordinate_derivative_of_simple_root]
  have exists_weighted_homogeneous_monic_relation : ∀ (x y : SevenIndexConstraint (relation_term_weight t)) (i : ℕ) (c : ℤ), i + 1 ≤ residue_degree_eq_finrank_of_surjective t →
      (monomial (Finsupp.single x i + Finsupp.single y 1) c).totalDegree ≤ residue_degree_eq_finrank_of_surjective t := fun x y i c h =>
    (totalDegree_monomial_le _ _).trans (by
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      exact h)
  have hhom : ∀ (x y : SevenIndexConstraint (relation_term_weight t)) (i : ℕ) (c : ℤ), i * weighted_norm_mul_le (relation_term_weight t) x + weighted_norm_mul_le (relation_term_weight t) y = f.weighted_norm_mul_le 2 + 1 →
      (monomial (Finsupp.single x i + Finsupp.single y 1) c).IsWeightedHomogeneous (weighted_norm_mul_le (relation_term_weight t)) (f.weighted_norm_mul_le 2 + 1) :=
    fun x y i c h => isWeightedHomogeneous_monomial _ _ _ (by
      rw [map_add, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, one_smul, h])
  rw [hrel]
  refine ⟨(totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (exists_weighted_homogeneous_monic_relation _ _ _ _ (by omega)) (exists_weighted_homogeneous_monic_relation _ _ _ _ (by omega)))) (exists_weighted_homogeneous_monic_relation _ _ _ _ (by omega))), fun a => ?_,
    ((hhom _ _ _ _ (by rw [one_mul]; rfl)).add (hhom _ _ _ _ (by rw [one_mul]; rfl))).add (hhom _ _ _ _ hw),
    le_trans (by omega) (Nat.le_self_pow two_ne_zero _)⟩
  rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add (abs_coeff_monomial_le_one _ a (by simp))
    (abs_coeff_monomial_le_one _ a scaled_root_bound)) (abs_coeff_monomial_le_one _ a (by simp))).trans ?_)
  exact le_trans (by norm_num) (pow_le_pow_right₀ one_le_two (show 2 ≤ residue_degree_eq_finrank_of_surjective t by omega))

end w_arith.Flat.One.PolynomialEvaluation_8
