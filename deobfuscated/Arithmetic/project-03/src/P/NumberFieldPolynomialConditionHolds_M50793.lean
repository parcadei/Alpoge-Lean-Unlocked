import P.FinsumOverFiberEqBaseAddIte_M63732
import P.CombinedDegreeEstimate_M41902
import P.FgAdjoinAndIsTranscendenceBasis_M48609
import P.FgAdjoinAndIsTranscendenceBasis_M44545

noncomputable section
namespace w_arith.polynomial_jet_compatibility
open NumberField Polynomial D

theorem combined_polynomial_bound_spec {c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds : ℕ → ℕ → ℕ → ℕ} (h1 : integral_house_bound c1) (h3 : number_field_fiber_bound curve_point_vanishing_of_fiber_hypotheses)
    (h4 : joint_polynomial_bounds c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds) (h5 : auxiliary_lie_span_condition curve_point_bound_of_auxiliary_bounds) : ternary_bound_condition_1 (D.combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds) := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst h_loc_15676 hJt
  obtain ⟨exists_normalized_moment_derivative, hX1, hXD, eval2_smul_of_is_homogeneous⟩ := h1 a N d F hd G α β lam hD s t hst
  have h_loc_13464 : ((D.combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (0 + Q + 1) : ℕ) : ℝ) * specialization_height G α β lam < AbcStatement_1.ht t := by
    rw [zero_add]
    exact h_loc_15676
  have hle_103 : c1 a N d ≤ D.combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (0 + Q + 1) :=
    le_trans (Nat.le_succ _) (combined_polynomial_bound_dominates c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d 0 Q).2.2.2.1
  have hcR : (c1 a N d : ℝ) * specialization_height G α β lam ≤
      ((D.combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (0 + Q + 1) : ℕ) : ℝ) * specialization_height G α β lam :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hle_103) (by linarith)
  rcases eval2_smul_of_is_homogeneous with h_loc_18716 | ⟨rational_matrix_algebra_extension_condition, α₁, β₁, h_arg_5326, m0, z, hne_107, h_mem_428, combine_polynomial_atlases, h_loc_20484, h_loc_17461, nonvanishing_on_closed_ball_of_frequently, commute_adjoin_of_commute_pow, hlo_150, hz, hlo, height_linear_forms_le, hm0, h_loc_8439,
    hei_103, hxz⟩
  · exfalso
    linarith
  have hΛ : 0 ≤ (c1 a N d : ℝ) * specialization_height G α β lam := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hL : 0 ≤ AbcStatement_1.ht t + c1 a N d * specialization_height G α β lam := by linarith
  obtain ⟨E₃, specialize_rename_eq_aeval, h_arg_5632, h_arg_7680⟩ := h3 a N d F hd rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326 _ hΛ hne_107 h_mem_428 hei_103 combine_polynomial_atlases h_loc_20484 h_loc_17461 nonvanishing_on_closed_ball_of_frequently
  have h_loc_8973 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ AbcStatement_1.ht t + c1 a N d * specialization_height G α β lam := by
    simpa [wt] using hz 0
  have h_loc_9725 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ AbcStatement_1.ht t + c1 a N d * specialization_height G α β lam := by
    simpa [wt] using hz 2
  obtain ⟨E, h_loc_1940, h_arg_3007, h_loc_1640, h_loc_16582⟩ := h5 a N d F hd rational_matrix_algebra_extension_condition m0 z E₃ _ _ hΛ hL specialize_rename_eq_aeval hne_107 combine_polynomial_atlases commute_adjoin_of_commute_pow h_loc_8973 h_loc_9725 hm0 h_loc_8439 hei_103 hxz
    (fun q => (hlo_150 q).2.2)
  obtain ⟨h_loc_7132, -, h_le_1874, one_sub_commutes_ad, h_le_4907, h_le_7537, h_loc_6533, h_loc_878, h_le_2154, h_loc_15008, h_arg_4865⟩ :=
    h4 a N d 0 Q hD.a1 hD.N2 exists_normalized_moment_derivative (specialization_height G α β lam) (AbcStatement_1.ht t) (derivation_finset_prod (Algebra.norm ℤ (z 0))) (derivation_finset_prod E) hX1 h_loc_13464 hlo height_linear_forms_le
      (by linarith)
  have hm1 : (1 : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_left a d
    have := hD.a1
    exact_mod_cast (by omega : 1 ≤ 10 * max a d)
  have h_le_2654 : (J₀ : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) * AbcStatement_1.ht t :=
    le_trans hJt (le_mul_of_one_le_left (le_trans (Nat.cast_nonneg J₀) hJt) hm1)
  generalize ((10 * max a d : ℕ) : ℝ) * AbcStatement_1.ht t = J at *
  generalize (AbcStatement_1.ht t + c1 a N d * specialization_height G α β lam) / J = τ at *
  refine ⟨J, rational_matrix_algebra_extension_condition, m0, z, τ, E, h_le_2654, ?_, h_le_4907, ?_, ?_, h_le_2154, h_loc_15008, h_loc_1940, h_arg_4865, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)) h_le_1874
  · intro l
    constructor
    · calc Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (AbcStatement_1.ht t + c1 a N d * specialization_height G α β lam) := hz l
        _ = _ := by linear_combination (-(wt a l)) * h_le_7537
    · fin_cases l <;> simp [wt] <;> linarith
  · intro i
    refine ⟨(hlo_150 i).1, fun m => ?_, (hlo_150 i).2.2⟩
    exact le_trans (mul_le_mul_of_nonneg_left ((hlo_150 i).2.1 m) (Nat.cast_nonneg Q)) one_sub_commutes_ad
  · intro p _ σ h_loc_18412 hkp
    obtain ⟨h_loc_10291, h_ne_zero_1021, h_ne_zero_299, hx', hm', h_loc_22248⟩ := h_loc_16582 p σ h_loc_18412
    have hp3 : ¬ (p : ℤ) ∣ E₃ := fun h => h_loc_18412 (dvd_trans h h_arg_3007)
    exact ⟨_, _, _, h_loc_10291, h_arg_7680 p σ hp3 hkp, h_ne_zero_1021, h_ne_zero_299, hx', hm', h_loc_22248⟩

theorem number_field_polynomial_condition_holds_5 : number_field_polynomial_condition_45 := fun hs hq =>
  combined_polynomial_bound_spec (integral_house_bound_of_degree (derived_degree_condition hs) hq)
    (combined_degree_bound_valid (recursive_degree_bound_spec_2 arithmetic_polynomial_condition_holds_14 multivariate_polynomial_criterion_holds hs)
      (polynomial_degree_bound_valid field_linear_independence number_field_polynomial_bound_holds_7 arithmetic_polynomial_condition_holds_14 field_independence_property curve_field_criterion_holds))
    (polynomial_bound_of_fiber_reduction _ _ _) (recursive_degree_bound_suffices multivariate_polynomial_criterion_holds hs)

end w_arith.polynomial_jet_compatibility
