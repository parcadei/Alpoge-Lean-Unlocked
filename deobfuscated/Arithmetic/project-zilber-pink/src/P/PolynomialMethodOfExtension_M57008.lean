import P.MemRangeIffFixed_M99962
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix
open L (SurjectiveParabolicLieEndomorphism)
section h_arg_11304
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K]
variable [CharZero K]
end h_arg_11304
section h_arg_9803
variable {R : Type} [Ring R]
end h_arg_9803
section h_arg_7393
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)
end h_arg_7393
section h_arg_361
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {v : Val K}
end h_arg_361
section h_arg_5076
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)
end h_arg_5076
section h_arg_13023
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K]
end h_arg_13023
section h_arg_979
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)
end h_arg_979
section h_arg_2367
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)
end h_arg_2367
section h_arg_10581
variable {R : Type} [Ring R]
end h_arg_10581
section h_arg_11811
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)
end h_arg_11811
section h_arg_4953
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)
end h_arg_4953
section h_arg_11334
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)
end h_arg_11334
theorem polynomial_method_of_extension [PolynomialMethods.T.Sc] (h_le_6850 : finite_scale_index.finitary_prime_condition.T.ComplexMatrixHypotheses) (hU : finite_scale_index.finitary_prime_condition.T.polynomial_scale_condition_1) (hE : finite_scale_index.finitary_prime_condition.T.polynomial_methods_intermediate_field_condition) (hG : finite_scale_index.finitary_prime_condition.T.exists_adjoint_weight_projector) : finite_scale_index.finitary_prime_condition.T.polynomial_method_hypothesis := by
  intro c
  obtain ⟨polynomial_index_type_3, hCF⟩ := h_le_6850 c
  obtain ⟨reduction_fiber_set, h_loc_19445⟩ := hU c
  obtain ⟨extend_local_section, hCE⟩ := hE c
  obtain ⟨prime_weight_condition_4, h_le_7729⟩ := hG c
  refine ⟨2 * (extend_local_section + prime_weight_condition_4 + polynomial_index_type_3 + reduction_fiber_set + 4), fun C hC => ⟨0, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hF := hCF n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) _ d.ok.1
  have hU' := h_loc_19445 n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) _ d.ok.1
  have hle_121 := hCE n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) _ d.ok.1
  have hg : prime_weight_level_condition L l β prime_weight_condition_4 c := h_le_7729 n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) _ d.ok.1
  intro k hk
  have hlo_200 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have h_le_5284 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := one_le_prime_pow β
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have h_le_8709 : (0 : ℝ) < (l : ℝ) ^ (C * β) := pow_pos hlo_200 _
  obtain ⟨h_le_3296, h_arg_13718, -, h_arg_1273, h_arg_10178⟩ := exists_small_local_approximation d hk
  obtain ⟨h_loc_213, val_151, hki⟩ := mem_group_and_separating h_le_3296
  obtain ⟨h_loc_251, h_arg_10752⟩ := level_bounds_element_and_inverse h_le_3296
  obtain ⟨⟨h_loc_2998, h_arg_7490⟩, h_cont_126, h_arg_7863⟩ := commutes_with_element_and_inverse h_loc_213
  have hce := commute_and_inv_commute h_arg_13718
  have h_loc_24192 : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have h_le_3285 : w.1 * k.1 = k.1 * w.1 := hce.1 _ (by simp)
  have h_loc_13085 : Ari_100 (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β) d.h := d.norm_sq_mul_pow_le_sum_of_squares.1 d.h (by simp)
  have h_loc_5717 : d.h ∈ LinearMap.range d.e.mulVecLin := (mem_range_iff_fixed d).2 d.ty.1.mem.1
  have hz := d.ty.1.conjugate_matrix_action_bound.1
  have h_loc_1135 : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 h_le_8709)
  have hz2 : IntegralMatrixRealization L c (k⁻¹.1 *ᵥ d.h) := integral_realization_stable_under_action (g := k⁻¹) h_arg_7490 hz
  have h_mem_1523 : k⁻¹.1 *ᵥ d.h ∈ LinearMap.range d.e.mulVecLin := (mem_range_iff_fixed d).2 (by
    rw [mulVec_mulVec, h_loc_24192, ← mulVec_mulVec, d.ty.1.mem.1])
  have h_le_515 : k.1 *ᵥ (k⁻¹.1 *ᵥ d.h) = d.h := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have h_loc_24748 : Ari_100 (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) (k⁻¹.1 *ᵥ d.h - d.h) := by
    have := h_arg_10752.exi_110 h_loc_13085 (abs_nonneg _) analytic_polynomial_condition_of_special_linear
    rw [h_loc_1135, sub_mulVec, one_mulVec] at this; exact this
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have hrs : ((l : ℝ) ^ (a + C * β))⁻¹ ≤ ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β :=
    (inv_anti₀ h_le_8709 (pow_le_pow_right₀ one_le_prime_parameter_1 (by omega))).trans (le_mul_of_one_le_right (by positivity) hb1)
  have qua_113 : ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ (l : ℝ) ^ β :=
    mul_le_of_le_one_left analytic_polynomial_condition_of_special_linear (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_prime_parameter_1))
  have h_loc_8267 : ((l : ℝ) ^ β) ^ polynomial_index_type_3 ≤ (l : ℝ) ^ (C * β) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ one_le_prime_parameter_1 (by rw [mul_comm C β]; exact Nat.mul_le_mul_left β (by omega))
  have h_loc_19016 : ((l : ℝ) ^ β) ^ polynomial_index_type_3 * ((l : ℝ) ^ (a + C * β))⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ (pow_pos hlo_200 _), one_mul]
    exact h_loc_8267.trans_lt (pow_lt_pow_right₀ h_le_5284 (by have := d.ok.2; omega))
  have h_loc_25078 : ∀ i, SquareCornerBounds (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (a + C * β))⁻¹
      (LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) (lo L d.h i) ∧
      Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L d.h i) ≤
        Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) := fun i => by
    refine ⟨fun x hx s hs hxs => ?_, ?_⟩
    · have hkx : k.1 *ᵥ x ∈ lo L d.h i := by
        have := mul_vec_mem_transformed_level h_loc_2998 (Submodule.mem_inf.1 hx).2; rwa [h_le_515] at this
      obtain ⟨y, hy, uniform_points_of_torsion_orbit_sum, h_loc_11337⟩ := exists_arithmetic_approximation (inv_mem h_arg_1273) i _ hkx s hs (by simpa using val_151.exi_110 hxs zero_le_one hs)
      refine ⟨y, hy, uniform_points_of_torsion_orbit_sum, ?_⟩
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec, abs_of_nonneg hr0] at h_loc_11337; exact h_loc_11337
    · have hinj : Function.Injective k⁻¹.1.mulVecLin := fun u v huv => by
        have := congrArg k.1.mulVecLin huv
        simpa [mulVec_mulVec] using this
      have hle : (LinearMap.range d.e.mulVecLin ⊓ lo L d.h i).map k⁻¹.1.mulVecLin ≤
          LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
        refine Submodule.mem_inf.2 ⟨(mem_range_iff_fixed d).2 ?_, mul_vec_mem_transformed_level h_arg_7490 hx2⟩
        simp only [Matrix.mulVecLin_apply]
        rw [mulVec_mulVec, h_loc_24192, ← mulVec_mulVec, (mem_range_iff_fixed d).1 hx1]
      rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)]
      exact Submodule.finrank_mono hle
  obtain ⟨u, u', hu, hu', h_loc_110⟩ := (hF _ d.h (k⁻¹.1 *ᵥ d.h) _ _ hz h_loc_13085 (range_is_lie_subalgebra d) h_loc_5717 hr0 hrs qua_113).1
    (adjoint_faithful_on_projection_range d) hz2 h_mem_1523 h_loc_24748 h_loc_19016 h_loc_25078

  have h_loc_23241 : ((l : ℝ) ^ β) ^ polynomial_index_type_3 * ((l : ℝ) ^ (a + C * β))⁻¹ ≤ (l : ℝ) ^ β := h_loc_19016.le.trans hb1
  have h_le_4765 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ polynomial_index_type_3 * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have h_loc_18927 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ polynomial_index_type_3 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) := by positivity
  have h_lt_383 : ((l : ℝ) ^ β) ^ polynomial_index_type_3 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ (l : ℝ) ^ β := by
    rw [← mul_assoc]; exact mul_le_of_le_one_left analytic_polynomial_condition_of_special_linear (by rw [mul_inv_le_iff₀ h_le_8709, one_mul]; exact h_loc_8267)
  have h_loc_2050 : Ari_100 (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β) (-d.h) := fun i => by simpa using h_loc_13085 i
  have hlo_105 := (hU' _ d.h _ hz h_loc_13085 (range_is_lie_subalgebra d) h_loc_5717 h_le_4765 h_loc_23241).2 u hu
  have h_loc_5493 := (hU' _ (-d.h) _ (integral_realization_neg hz) h_loc_2050 (range_is_lie_subalgebra d) (neg_mem h_loc_5717) h_loc_18927 h_lt_383).2 u' hu'
  have h_loc_19706 := (hU' _ d.h _ hz h_loc_13085 (range_is_lie_subalgebra d) h_loc_5717 h_le_4765 h_loc_23241).2 u⁻¹ hlo_105.2.2.1
  have h_loc_8493 := (hU' _ (-d.h) _ (integral_realization_neg hz) h_loc_2050 (range_is_lie_subalgebra d) (neg_mem h_loc_5717) h_loc_18927 h_lt_383).2 u'⁻¹ h_loc_5493.2.2.1
  have huG : u ∈ G L ℚ_[l] := hle_121.1 hlo_105.1
  have h_mem_2335 : u' ∈ G L ℚ_[l] := hle_121.1 h_loc_5493.1
  have h_le_7478 : k * u * u' ∈ G L ℚ_[l] := mul_mem (mul_mem h_loc_213 huG) h_mem_2335
  have hgh : (k * u * u').1 *ᵥ d.h = d.h := by
    rw [mul_assoc, Units.val_mul, ← mulVec_mulVec, ← h_loc_110, h_le_515]
  have hwk : w * k = k * w := Units.ext (by simpa using h_le_3285)
  have e1 : w * (k * u * u') = k * (w * u) * u' := by
    rw [show w * (k * u * u') = (w * k) * u * u' by group, hwk]; group
  have e2 : k * (w * u) * u' = k * u * (w * u') := by rw [exists_conjugate_range_realization d hle_121.2.1 hu]; group
  have spe_100 : k * u * (w * u') = k * u * u' * w := by rw [exists_conjugate_range_realization d hle_121.2.1 hu']; group
  have h_loc_18451 : w * (k * u * u') = (k * u * u') * w := e1.trans (e2.trans spe_100)
  have h_loc_8476 : ((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    have := prime_power_ratio_le_padic_norm d (reduction_fiber_set + polynomial_index_type_3 + 2) C (by omega)
    rw [div_eq_mul_inv] at this
    exact le_trans (le_of_eq (by ring)) this
  have hε0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by positivity
  have h_loc_23763 : ((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 :=
    (le_mul_of_one_le_right hε0 hb1).trans (h_loc_8476.trans (padic_norm_three_bounds (l := l)).2)
  have congruent_one_pow : ((l : ℝ) ^ β) ^ reduction_fiber_set * (((l : ℝ) ^ β) ^ polynomial_index_type_3 * ((l : ℝ) ^ (a + C * β))⁻¹) ≤
      ((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    calc _ ≤ ((l : ℝ) ^ β) ^ reduction_fiber_set * (((l : ℝ) ^ β) ^ polynomial_index_type_3 * ((l : ℝ) ^ (C * β))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (inv_anti₀ h_le_8709 (pow_le_pow_right₀ one_le_prime_parameter_1 (by omega))) (by positivity)) (by positivity)
      _ ≤ _ := by
          rw [show ((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹ =
            ((l : ℝ) ^ β) ^ reduction_fiber_set * (((l : ℝ) ^ β) ^ polynomial_index_type_3 * ((l : ℝ) ^ (C * β))⁻¹) * (l : ℝ) ^ β by ring]
          exact le_mul_of_one_le_right (by positivity) hb1
  have hε2 : ((l : ℝ) ^ β) ^ reduction_fiber_set * (((l : ℝ) ^ β) ^ polynomial_index_type_3 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β)) =
      ((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
  have h_le_1798 : |((l : ℝ) ^ (C * β))⁻¹| ≤ ((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [h_loc_1135]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb1)
  have hu1 := separating_coordinates_mono_1 hlo_105.2.1 congruent_one_pow
  have h_lt_1125 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'.1 - 1) := by
    have := h_loc_5493.2.1; rw [hε2] at this; exact this
  have h_loc_5511 := separating_coordinates_mono_1 h_loc_251 h_le_1798
  have hku : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u).1 - 1) := by
    rw [Units.val_mul]; simpa using product_error_le_max val_151 hu1 h_loc_5511 hε0 hε0
  have hg1 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u').1 - 1) := by
    rw [Units.val_mul (k * u) u']; simpa using product_error_le_max (unit_bound_of_sub_one_bound hku h_loc_23763) h_lt_1125 hku hε0 hε0
  have hv1 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'⁻¹.1 - 1) := by
    have := h_loc_8493.2.1; rw [hε2] at this; exact this
  have polynomial_span_condition_holds := separating_coordinates_mono_1 h_loc_19706.2.1 congruent_one_pow
  have h_le_6051 := separating_coordinates_mono_1 h_arg_10752 h_le_1798
  have hvu : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((u'⁻¹ * u⁻¹).1 - 1) := by
    rw [Units.val_mul]; simpa using product_error_le_max (unit_bound_of_sub_one_bound hv1 h_loc_23763) polynomial_span_condition_holds hv1 hε0 hε0
  have h_loc_8001 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u')⁻¹.1 - 1) := by
    rw [show (k * u * u')⁻¹ = (u'⁻¹ * u⁻¹) * k⁻¹ by group, Units.val_mul]
    simpa using product_error_le_max (unit_bound_of_sub_one_bound hvu h_loc_23763) h_le_6051 hvu hε0 hε0
  obtain ⟨m₁, hm₁, h_arg_13477⟩ := small_congruence_estimate d h_le_7478 hgh h_loc_18451 hε0 hg1 h_loc_8001 h_loc_8476
  have h_loc_23548 : ((l : ℝ) ^ β) ^ polynomial_index_type_3 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ ((l : ℝ) ^ (C / 2 * β))⁻¹ := by
    have hh : C / 2 + (polynomial_index_type_3 + 1) ≤ C := by omega
    have key : (l : ℝ) ^ (C / 2 * β) * ((l : ℝ) ^ β) ^ (polynomial_index_type_3 + 1) ≤ (l : ℝ) ^ (C * β) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ one_le_prime_parameter_1 (by
        calc C / 2 * β + β * (polynomial_index_type_3 + 1) = (C / 2 + (polynomial_index_type_3 + 1)) * β := by ring
          _ ≤ C * β := Nat.mul_le_mul_right β hh)
    calc _ = ((l : ℝ) ^ β) ^ (polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
      _ ≤ _ := by rw [mul_inv_le_iff₀ h_le_8709, le_inv_mul_iff₀ (pow_pos hlo_200 _)]; exact key
  have h_ne_zero_462 := period_isogeny_radius_mono h_loc_5493.2.2.1 h_loc_23548

  obtain ⟨h_le_4013, -⟩ := mem_group_and_fix_vector d
  have mem_bot_of_is_algebraic := (commutes_with_element_and_inverse h_le_7478).2.1
  have h_le_274 : (1 - d.e₁) * k.1 = k.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, h_cont_126 _ d.cut.1]
  have h_loc_15144 : (1 - d.e₁) * k⁻¹.1 = k⁻¹.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, h_arg_7863 _ d.cut.1]
  have h_loc_22855 := (fixes_complement_idempotent d hu).2
  have h_loc_12803 := fixes_complement_idempotent d hu'
  have h_le_943 : (1 - d.e₁) * (k * u * u').1 = (1 - d.e₁) * k.1 := by
    rw [Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, h_le_274, mul_assoc k.1, h_loc_22855, mul_assoc, h_loc_12803.2]
  obtain ⟨k₂, h_arg_6604, h_arg_1750⟩ : ∃ k₂ : rational_transform_condition_1 n l, k₂.1 = d.e₁ + (1 - d.e₁) * k.1 ∧ k₂⁻¹.1 = d.e₁ + (1 - d.e₁) * k⁻¹.1 :=
    ⟨⟨_, _, idempotent_gluing_mul_inverse (Units.mul_inv k) (h_cont_126 _ d.cut.1) d.cut.2.1, idempotent_gluing_mul_inverse (Units.inv_mul k) (h_arg_7863 _ d.cut.1) d.cut.2.1⟩,
      rfl, rfl⟩
  have h_loc_6575 : m₁⁻¹ * (k * u * u') = k₂ := Units.ext (by
    rw [Units.val_mul, h_arg_13477, h_arg_6604]; exact partial_inverse_mul_decomposition (Units.inv_mul _) (mem_bot_of_is_algebraic _ d.cut.1) h_le_943)
  have h_loc_8172 : k₂ * u' = u' * k₂ := Units.ext (by
    rw [Units.val_mul, Units.val_mul, h_arg_6604]
    exact complementary_blocks_commute ((commutes_with_element_and_inverse h_mem_2335).2.1 _ d.cut.1) h_le_274 h_loc_12803.2 h_loc_12803.1)
  have hX : (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = (t⁻¹ * k₂ * t) * (t⁻¹ * u⁻¹ * t) := by
    have h1 : k = (k * u * u') * u'⁻¹ * u⁻¹ := by group
    calc (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = t⁻¹ * (u' * (m₁⁻¹ * (k * u * u')) * u'⁻¹) * u⁻¹ * t := by
          conv_lhs => rw [h1]
          group
      _ = t⁻¹ * k₂ * u⁻¹ * t := by rw [h_loc_6575, ← h_loc_8172, mul_inv_cancel_right]
      _ = _ := by group
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have exists_compatible_valuation_family_1 := (commute_torus_of_commute_ad d (d.cut.1 d.x)).1
  have h_ne_zero_976 := (unit_and_inverse_fix_complement d).1
  have h_le_4120 : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := ((Commute.one_left _).sub_left exists_compatible_valuation_family_1.symm).eq.trans h_ne_zero_976
  have h_loc_13673 : ∀ κ : transform_compatible n ℚ_[l], (1 - d.e₁) * κ = κ * (1 - d.e₁) →
      (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀.1 * (d.t₀⁻¹ * t).1) =
        (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀⁻¹ * t).1 := fun κ h_loc_13458 => by
    have l1 : d.t₀.1 * (d.e₁ + (1 - d.e₁) * κ) = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [mul_add, ← mul_assoc, exists_compatible_valuation_family_1.eq, h_ne_zero_976]
    have exists_square_decomposition_of_quartic : (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [add_mul, h_loc_13458, mul_assoc, h_le_4120]
    have h_loc_18625 : d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ + (1 - d.e₁) * κ := by
      rw [mul_assoc, exists_square_decomposition_of_quartic, ← l1, ← mul_assoc, Units.inv_mul, one_mul]
    calc _ = (d.t₀⁻¹ * t)⁻¹.1 * (d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1) * (d.t₀⁻¹ * t).1 := by
          simp only [mul_assoc]
      _ = _ := by rw [h_loc_18625]
  have wed_100 : (t⁻¹ * k₂ * t).1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k.1) * (d.t₀⁻¹ * t).1 := by
    rw [Units.val_mul, Units.val_mul, ht, hti, h_arg_6604]; exact h_loc_13673 _ h_le_274
  have h_loc_18471 : (t⁻¹ * k₂ * t)⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k⁻¹.1) * (d.t₀⁻¹ * t).1 := by
    rw [show (t⁻¹ * k₂ * t)⁻¹ = t⁻¹ * k₂⁻¹ * t by group, Units.val_mul, Units.val_mul, ht, hti, h_arg_1750]
    exact h_loc_13673 _ h_loc_15144
  have A1 := conjugate_correction_bound d (C := C) (by omega) h_arg_10178 h_loc_251 wed_100
  have A2 := conjugate_correction_bound d (C := C) (by omega) (κ := k⁻¹) (inv_mem h_arg_10178) h_arg_10752 h_loc_18471
  have h_le_6823 : m₁ ∈ G L ℚ_[l] := (mem_group_and_separating (Subgroup.mem_inf.1 hm₁).1).1
  have h_mem_552 : k₂ ∈ G L ℚ_[l] := h_loc_6575 ▸ mul_mem (inv_mem h_le_6823) h_le_7478
  have hA : t⁻¹ * k₂ * t ∈ d.K' := Subgroup.mem_inf.2
    ⟨show _ ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ‖(3 : ℚ_[l])‖ from
      mem_bounded_family_of_inverse_bounds (mul_mem (mul_mem (inv_mem h_le_4013) h_mem_552) h_le_4013) A1.1 A2.1 (by rw [abs_of_nonneg (norm_nonneg _)] at A1 ⊢; exact A1.2.1)
        (by rw [abs_of_nonneg (norm_nonneg _)] at A2 ⊢; exact A2.2.1),
     arithmetic_family_approximation A1.1 A2.1 A1.2.2 A2.2.2⟩
  have hB : t⁻¹ * u⁻¹ * t ∈ d.K' := by
    obtain ⟨s, -, hs, h_le_7763⟩ := hlo_105.2.2.1
    rw [hs, conjugate_list_product]
    refine d.K'.list_prod_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy, hyr, hex⟩ := h_le_7763 q hq
    exact determinant_equations_parabolic_action d (by omega) hg hle_121.1 hle_121.2.1 hle_121.2.2 (Submodule.mem_inf.1 hy).1 (Submodule.mem_inf.1 hy).2 hyr hex
  refine ⟨m₁, hm₁, u'⁻¹, h_ne_zero_462, ?_⟩
  rw [hX]; exact mul_mem hA hB
end finite_scale_index.finitary_prime_condition
