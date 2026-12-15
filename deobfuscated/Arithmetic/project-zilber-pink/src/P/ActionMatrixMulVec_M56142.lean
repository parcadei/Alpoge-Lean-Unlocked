import P.PermutedCoordinateValuationGap_M68241

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.PolynomialDifferentials_2
open Matrix Complex Filter Topology Metric finite_scale_index.L
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition)
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition sum_100)
open finite_scale_index.H
variable {D : IsHypersurfacePresentation}

theorem exists_transform_norm_le {c : D.CompactDomainData} (h : GradedWittAction c) {ε : ℝ} (ε0 : 0 < ε) : ∃ (α : transform_compatible D.n ℚ) (B : ℝ), D.OrderedFamilyIso D α ∧
    ∀ y ∈ c.set, ‖aeval_preserves_congruence D α y‖ ≤ B + ε * ‖y‖ := by
  obtain ⟨π, p1, -, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := h
  obtain ⟨B, hB⟩ := c.norm_sq_mul_pow_le_sum_of_squares
  obtain ⟨s, s0, s1⟩ := exists_rat_btwn (lt_min ε0 one_pos)
  have s2 : 0 < s := by exact_mod_cast s0
  have iso := transpose_mul_form_eq_form_mul s⁻¹ (inv_pos.2 s2)
  have k : (∑ a : Fin 5, s⁻¹ ^ (2 - (a.val : ℤ)) • π a) * π 4 = (s * s) • π 4 := by
    rw [Finset.sum_mul, Finset.sum_eq_single 4 (fun b _ hb => by rw [smul_mul_assoc, projection_eq_of_bracket_eq_zero, if_neg hb, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), smul_mul_assoc, projection_eq_of_bracket_eq_zero, if_pos rfl,
      show (2 - ((4 : Fin 5).val : ℤ)) = -2 from rfl, _root_.inv_zpow', neg_neg, _root_.zpow_two]
  generalize (∑ a : Fin 5, s⁻¹ ^ (2 - (a.val : ℤ)) • π a) = α at iso k
  have shifted_commutator_sandwich_eq_zero : ∀ j, exists_positive_trace_ratio α *ᵥ (fun i => (c.N j i : ℝ)) = (s * s : ℝ) • fun i => (c.N j i : ℝ) := fun j => by
    have e : (fun i => (c.N j i : ℝ)) = cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (c.N j)) := funext fun i => (Rat.cast_intCast _).symm
    have e2 : α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (c.N j) = (s * s) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (c.N j) := by
      rw [← p1 j, mulVec_mulVec, k, smul_mulVec]
    rw [e, lifted_matrix_mul_vec, e2]
    exact funext fun i => by simp [cartier_operator_of_perfect_field]
  obtain ⟨T, hT⟩ : ∃ T : complex_coordinate_condition D.n ℝ →L[ℝ] complex_coordinate_condition D.n ℝ, ∀ v, T v = exists_positive_trace_ratio α *ᵥ v := ⟨LinearMap.toContinuousLinearMap (exists_positive_trace_ratio α).mulVecLin, fun _ => rfl⟩
  refine ⟨α, ‖T‖ * B + ε * B, iso, fun y ⟨t, t0, x, hx, ht⟩ => ?_⟩
  have b := hB t t0 x hx y ht
  have mul_106 : T (∑ j, (t j / 2) • fun i => (c.N j i : ℝ)) = (s * s : ℝ) • ∑ j, (t j / 2) • fun i => (c.N j i : ℝ) := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hT, shifted_commutator_sandwich_eq_zero, smul_comm]
  generalize (∑ j, (t j / 2) • fun i => (c.N j i : ℝ)) = S at b mul_106
  have e1 : aeval_preserves_congruence D α y = T (y + S) - (s * s : ℝ) • S := by rw [map_add, mul_106, add_sub_cancel_right, hT]; rfl
  have e2 : ‖S‖ ≤ B + ‖y‖ := by
    have := norm_sub_le (y + S) y
    rw [add_sub_cancel_left] at this
    linarith
  have spe_100 : (s * s : ℝ) ≤ ε := (mul_le_of_le_one_left s0.le (lt_min_iff.1 s1).2.le).trans (lt_min_iff.1 s1).1.le
  have finite_prime_condition_of_max_valuation_diff := mul_le_mul spe_100 e2 (norm_nonneg _) ε0.le
  have integral_polynomial_hypothesis_of_aux_conditions := norm_sub_le (T (y + S)) ((s * s : ℝ) • S)
  rw [norm_smul, Real.norm_of_nonneg (mul_self_nonneg _)] at integral_polynomial_hypothesis_of_aux_conditions
  rw [e1]
  linarith [T.le_opNorm_of_le b]
theorem action_matrix_mul_vec (γ : matrix_transformation_group D.n) : exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ) = exists_congruent_lift_of_small_coordinates ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem eval_mul_arithmetic_action (α : transform_compatible D.n ℚ) (γ : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : aeval_preserves_congruence D (α * inv_height_bound_iff_mul_mem γ) y = aeval_preserves_congruence D α (arithmeticAction_1 γ y) := by
  show exists_positive_trace_ratio (α * inv_height_bound_iff_mul_mem γ) *ᵥ y = exists_positive_trace_ratio α *ᵥ exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ y
  rw [matrix_transform_mul_1, action_matrix_mul_vec, mulVec_mulVec]
theorem bounded_polynomial_mul_transform {q : ℕ} {α : transform_compatible D.n ℚ} (h : BoundedPolynomialData D q α) {γ : matrix_transformation_group D.n} (g : real_matrix_condition D.L D.y₀ γ) : BoundedPolynomialData D q (α * inv_height_bound_iff_mul_mem γ) := by
  refine ⟨⟨(rank_mul_eq_left_of_isUnit_det _ α (isUnit_det_of_right_inverse (lift_mul_inv_and_inv_mul (R := ℚ) γ).1)).trans h.1.1, rfl,
    SurjectiveParabolicLieEndomorphism.mul h.1.2.2.1 (mul_ad_eq_ad_mul g), fun y hy => ?_⟩, fun i j => ?_⟩
  · show aeval_preserves_congruence D (α * inv_height_bound_iff_mul_mem γ) y ∈ D.X
    rw [eval_mul_arithmetic_action]
    exact h.1.2.2.2 _ (holds_after_finite_extension.NaturalScalarFamilyCondition.matrix_action_mem_of_maps_le g hy)
  rw [mul_apply]
  refine Finset.sum_induction _ (fun x : ℚ => x.den ∣ q) (fun a b ha hb => (Rat.add_den_dvd_lcm a b).trans (Nat.lcm_dvd ha hb))
    (one_dvd q) fun k _ => (Rat.mul_den_dvd _ _).trans ?_
  rw [show (inv_height_bound_iff_mul_mem γ k j).den = 1 from Rat.den_intCast _, mul_one]
  exact h.2 i k

end finite_scale_index.Z.PolynomialDifferentials_2
