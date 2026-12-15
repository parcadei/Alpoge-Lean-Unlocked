import P.NumberFieldCoordinateConditions_M62711
import P.ExistsExponentialCountingParameters_M92282
set_option autoImplicit false

noncomputable section
open MvPolynomial Matrix CanonicalHeights_1 CanonicalHeights_1.P.ProjectiveOrbitConditions
open Fintype (card)

theorem CanonicalHeights_1.P.number_field_evaluation_estimate (canonical_height_bound : CanonicalHeights_1.uniform_height_difference_bound) (exists_homogeneous_decomposition_2 : CanonicalHeights_1.number_field_absolute_bound_4) : CanonicalHeights_1.eval_zero_set_volume_zero := by
  intro ι κ μ _ _ _ R δ β F G hR hz
  let s : κ ⊕ μ → MvPolynomial ι Q := Sum.elim (fun i => bounded_comparison_of_total_degree (F i)) fun i => bounded_comparison_of_total_degree (G i)
  obtain ⟨t, trdeg_le_of_adjoin_range_eq_top, hm⟩ := exists_homogeneous_decomposition_2 ι R (Set.range s) (by omega) (by
      rintro _ ⟨i | i, rfl⟩
      exacts [⟨δ, by omega, tensor_polynomial_homogeneous _⟩, ⟨β, by omega, tensor_polynomial_homogeneous _⟩]) fun y h =>
    hz y (funext fun i => (eval_tensor_polynomial_eq_dot_product y (G i)).symm.trans (h _ ⟨.inr i, rfl⟩))
      (funext fun i => (eval_tensor_polynomial_eq_dot_product y (F i)).symm.trans (h _ ⟨.inl i, rfl⟩))
  have x1 := canonical_height_bound.2.1 1 R
  have deformed_anticommutator := canonical_height_bound.2.2.1 1 R (exists_ring_maps_with_nilpotent_images 1 R) le_rfl
  rw [one_add_one_eq_two] at deformed_anticommutator
  generalize exists_ring_maps_with_nilpotent_images 1 R = x at trdeg_le_of_adjoin_range_eq_top x1 deformed_anticommutator
  generalize exists_ring_maps_with_nilpotent_images 2 R = Y at deformed_anticommutator ⊢
  have filtration_height_data : 4 ≤ x ∧ card ι ≤ x ∧ δ ≤ x ∧ β ≤ x := by
    clear deformed_anticommutator
    omega
  have x0 : 0 < x := lt_of_lt_of_le four_pos filtration_height_data.1
  obtain ⟨W, _, _, c, γ, j, M, bounded_projection_weight, c1, c2, curve_point_vanishing_of_fiber_hypotheses, hM, d0⟩ := exists_quartic_duplication_matrix t s hm
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := exists_exponential_counting_parameters x t (card ι) (card W) filtration_height_data.1 trdeg_le_of_adjoin_range_eq_top filtration_height_data.2.1 bounded_projection_weight
  replace n1 := n1.trans deformed_anticommutator
  replace power_growth_estimate_of_le_pow := power_growth_estimate_of_le_pow.trans deformed_anticommutator
  clear deformed_anticommutator
  refine ⟨M.det, d0, fun k hk => ?_, fun v => ?_⟩
  · rw [det_apply']
    refine sum_mem fun σ _ => mul_mem (intCast_mem k _) (prod_mem fun i _ => ?_)
    rw [hM]
    generalize j (σ i) = q
    rcases q with l | l
    exacts [matrix_action_apply_mem k _ (fun w => hk (some (.inl (l, w)))) _ _, matrix_action_apply_mem k _ (fun w => hk (some (.inr (l, w)))) _ _]
  have exists_symplectic_action_with_shift : 1 ≤ sum_sq_norm_inner_matrix_mul_vec_eq v (co F G) := (map_one v).ge.trans (valuation_le_factorial_exp_bound v (co F G) none)
  have is_compatible_lie_extension := zero_le_one.trans exists_symplectic_action_with_shift
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ e ≤ x, wt v (card ι ^ e) * sum_sq_norm_inner_matrix_mul_vec_eq v (co F G) ≤ wt v (x ^ x) * sum_sq_norm_inner_matrix_mul_vec_eq v (co F G) := fun e h =>
    mul_le_mul_of_nonneg_right (differential_height_data_mono v ((Nat.pow_le_pow_left filtration_height_data.2.1 e).trans (Nat.pow_le_pow_right x0 h))) is_compatible_lie_extension
  have en : ∀ a b, v (M a b) ≤ wt v (x ^ x) * sum_sq_norm_inner_matrix_mul_vec_eq v (co F G) := fun a b => by
    rw [hM]
    generalize j a = q
    rcases q with l | l
    · exact (norm_le_twice_error v (F l) _ is_compatible_lie_extension (fun w => valuation_le_factorial_exp_bound v (co F G) (some (.inl (l, w)))) _ _).trans (exists_uniform_valuation_bound_of_is_algebraic δ filtration_height_data.2.2.1)
    · exact (norm_le_twice_error v (G l) _ is_compatible_lie_extension (fun w => valuation_le_factorial_exp_bound v (co F G) (some (.inr (l, w)))) _ _).trans (exists_uniform_valuation_bound_of_is_algebraic β filtration_height_data.2.2.2)
  have decode_assignment : 1 ≤ wt v (x ^ x) * sum_sq_norm_inner_matrix_mul_vec_eq v (co F G) := exists_symplectic_action_with_shift.trans (le_mul_of_one_le_left is_compatible_lie_extension (one_le_weight v (pow_pos x0 x)))
  have tot : wt v (card W).factorial * (wt v (x ^ x) * sum_sq_norm_inner_matrix_mul_vec_eq v (co F G)) ^ card W ≤ wt v Y * sum_sq_norm_inner_matrix_mul_vec_eq v (co F G) ^ Y := by
    rw [mul_pow, ← mul_assoc, ← weight_mul_pow]
    exact mul_le_mul (differential_height_data_mono v power_growth_estimate_of_le_pow) (pow_le_pow_right₀ exists_symplectic_action_with_shift n1) (pow_nonneg is_compatible_lie_extension _) (wt_nonneg v _)
  generalize wt v (x ^ x) * sum_sq_norm_inner_matrix_mul_vec_eq v (co F G) = E at en decode_assignment tot
  generalize wt v Y * sum_sq_norm_inner_matrix_mul_vec_eq v (co F G) ^ Y = K at tot ⊢
  refine ⟨(valuation_det_le_mul_prod v M (fun _ => E) en).trans (by rw [Finset.prod_const, Finset.card_univ]; exact tot), fun y frame_residual hG => ?_⟩
  obtain ⟨i0, mul_vec_mem_kernel⟩ := Function.ne_iff.1 frame_residual
  have : Nonempty ι := ⟨i0⟩
  obtain ⟨i, hi⟩ : ∃ i, v (y i) = sum_sq_norm_inner_matrix_mul_vec_eq v y := exists_eq_ciSup_of_finite (f := fun i => v (y i))
  have m0 : 0 < sum_sq_norm_inner_matrix_mul_vec_eq v y := (v.pos mul_vec_mem_kernel).trans_le (valuation_le_factorial_exp_bound v y i0)
  obtain ⟨w, hw⟩ := c2 (Finsupp.single i t) (Finsupp.degree_single _ _)
  obtain ⟨z, hz⟩ : ∃ z : W → Q, ∀ b, z b = eval y (monomial (c b) 1) := ⟨_, fun _ => rfl⟩
  have mixed_monomial_reconstruction : v (z w) = sum_sq_norm_inner_matrix_mul_vec_eq v y ^ t := by rw [hz, hw, ← X_pow_eq_monomial, map_pow, eval_X, map_pow, hi]
  have hom : ∀ (P : MvPolynomial ι Q) d, P.IsHomogeneous d → ∑ b, z b • P.coeff (c b) = if d = t then eval y P else 0 := fun P d hP => by
    split_ifs with q
    · rw [q] at hP
      refine Eq.trans ?_ (congrArg (eval y) (curve_point_vanishing_of_fiber_hypotheses P hP)).symm
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [hz, eval_monomial, eval_monomial, one_mul, smul_eq_mul, mul_comm]
    · exact Finset.sum_eq_zero fun b _ => by rw [hP.coeff_eq_zero fun e => q (e.symm.trans (c1 b)), smul_zero]
  have constantZero_1 : 0 ≤ sum_sq_norm_inner_matrix_mul_vec_eq v y ^ t * sum_sq_norm_inner_matrix_mul_vec_eq v (F *ᵥ compare_compatible_matrix_images δ y) / sum_sq_norm_inner_matrix_mul_vec_eq v y ^ δ :=
    div_nonneg (mul_nonneg (pow_pos m0 t).le (factorial_exp_bound_nonneg v _)) (pow_pos m0 δ).le
  have hb : ∀ a, v (∑ b, z b • M a b) ≤ sum_sq_norm_inner_matrix_mul_vec_eq v y ^ t * sum_sq_norm_inner_matrix_mul_vec_eq v (F *ᵥ compare_compatible_matrix_images δ y) / sum_sq_norm_inner_matrix_mul_vec_eq v y ^ δ := fun a => by
    simp only [hM]
    generalize j a = q
    rcases q with l | l
    · change v (∑ b, z b • (monomial (γ a) 1 * bounded_comparison_of_total_degree (F l)).coeff (c b)) ≤ _
      rw [hom _ _ ((isHomogeneous_monomial 1 rfl).mul (tensor_polynomial_homogeneous (F l)))]
      split_ifs with q
      · rw [map_mul, map_mul, eval_tensor_polynomial_eq_dot_product, le_div_iff₀ (pow_pos m0 δ), ← q, pow_add, mul_right_comm]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (base_change_bound_mono v y _) (pow_pos m0 δ).le) (valuation_le_factorial_exp_bound v (F *ᵥ compare_compatible_matrix_images δ y) l) (v.nonneg _)
          (mul_nonneg (pow_pos m0 _).le (pow_pos m0 δ).le)
      · exact (map_zero v).trans_le constantZero_1
    · change v (∑ b, z b • (monomial (γ a) 1 * bounded_comparison_of_total_degree (G l)).coeff (c b)) ≤ _
      rw [hom _ _ ((isHomogeneous_monomial 1 rfl).mul (tensor_polynomial_homogeneous (G l)))]
      have symmetric_shear_conjugation : G l ⬝ᵥ compare_compatible_matrix_images β y = 0 := congrFun hG l
      rw [map_mul, eval_tensor_polynomial_eq_dot_product, symmetric_shear_conjugation, mul_zero, ite_self]
      exact (map_zero v).trans_le constantZero_1
  have dl := valuation_det_le_mul_prod v (M.updateCol w fun a => ∑ b, z b • M a b)
    (fun b => E * if b = w then sum_sq_norm_inner_matrix_mul_vec_eq v y ^ t * sum_sq_norm_inner_matrix_mul_vec_eq v (F *ᵥ compare_compatible_matrix_images δ y) / sum_sq_norm_inner_matrix_mul_vec_eq v y ^ δ else 1) fun a b => by
      rw [updateCol_apply]
      split_ifs
      · exact (hb a).trans (le_mul_of_one_le_left constantZero_1 decode_assignment)
      · exact (en a b).trans_eq (mul_one E).symm
  rw [det_updateCol_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_ite_eq', if_pos (Finset.mem_univ _),
    smul_eq_mul, map_mul, mixed_monomial_reconstruction, ← mul_assoc] at dl
  have d2 := dl.trans (mul_le_mul_of_nonneg_right tot constantZero_1)
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos m0 δ), mul_assoc, mul_left_comm K] at d2
  exact le_of_mul_le_mul_left d2 (pow_pos m0 t)
