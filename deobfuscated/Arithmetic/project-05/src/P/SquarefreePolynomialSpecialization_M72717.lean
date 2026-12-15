import P.LogNormLowerBound_M37230

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial NumberField Module w_arith.translated_modular_norm w_arith.F

namespace exists_auxiliary_arithmetic_data

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem squarefree_polynomial_specialization (hA : binary_form_shear_laws) (hS : squarefree_polynomial_transform) (j : 𝓞 F)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (hG : Squarefree (map (algebraMap (𝓞 F) F) G)) :
    Squarefree (map (algebraMap (𝓞 F) F) (finite_polynomial_system_estimate j G)) := by
  rw [(hA (𝓞 F) j G).2.2.2.1 F (algebraMap (𝓞 F) F)]
  exact hS F _ _ hG

theorem binary_eval_weight_of_ratio (hSc : homogeneous_ratio_invariance) (h_loc_24376 : binary_eval_shear_invariance) (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (hG : G.IsHomogeneous q) (a b num den : 𝓞 F) (j : ℕ) (hb : b ≠ 0)
    (hden : den ≠ 0) (exists_ad_nilpotent_eigenvector_of_row_pairings : (num - j * den) * b = den * a) :
    binary_eval_weight q (finite_polynomial_system_estimate (j : 𝓞 F) G) num den = binary_eval_weight q G a b := by
  have h := h_loc_24376 F q G j (num - j * den) den
  rw [sub_add_cancel] at h
  rw [h]
  exact hSc F q G a b (num - j * den) den hG hb hden exists_ad_nilpotent_eigenvector_of_row_pairings

theorem height_error_nonneg (d q : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    0 ≤ B + q * Real.log (2 * (d + q + 1)) + Real.log (q + 1) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h₁ : 0 ≤ Real.log (2 * ((d : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have h₂ : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  positivity

end exists_auxiliary_arithmetic_data

open exists_auxiliary_arithmetic_data in
theorem auxiliary_arithmetic_data_exists : exists_auxiliary_arithmetic_data := by
  intro h_loc_11712 h_le_7493 hA hS hSc h_loc_24376 h_loc_17169 h_loc_12389 h_loc_667 h_loc_12193 F _ _ q r G B a b hq hr hG hsq hB hcoeff hb com_102
  have hne_106 : G ≠ 0 := by
    rintro rfl
    exact com_102 (by simp [eval_bivariate])
  obtain ⟨num, den, j, exists_ad_nilpotent_eigenvector_of_row_pairings, hden, hy, hlead, h_loc_5654, h_loc_5752, hnum, h_arg_10359, hgcd⟩ :=
    h_loc_11712 F q G B a b hne_106 hG hB hcoeff hb com_102
  have hG' : (finite_polynomial_system_estimate (j : 𝓞 F) G).IsHomogeneous q := (hA (𝓞 F) (j : 𝓞 F) G).1 q hG
  have h_le_1978 := squarefree_polynomial_specialization hA hS (j : 𝓞 F) G hsq
  obtain ⟨h_loc_24364, du, iterated_directional_deriv, hΔ, hdisc, h_le_869⟩ :=
    h_le_7493 F q (finite_polynomial_system_estimate (j : 𝓞 F) G) _ (by omega) hG' h_le_1978 hlead (height_error_nonneg _ q B hB) h_loc_5654
  obtain ⟨ζ, α, s, hs, h_arg_12882, h_arg_11122, h_loc_9143, hα⟩ := h_loc_17169 F r (by omega) _ hy
  obtain ⟨u, n, y₂, hn, h_arg_1349, hsplit, shear_error_le_max, h_loc_4271⟩ := h_loc_667 F r hr _ hy
  obtain ⟨uniform_bound_self_adjoint_integral_matrix, tb, M₀, hM, h_loc_9115, h_arg_7276, h_arg_981⟩ := h_loc_12193 F num den hden
  have h_loc_1568 := h_loc_12389 F q (finite_polynomial_system_estimate (j : 𝓞 F) G) num den hden hy
  rw [binary_eval_weight_of_ratio hSc h_loc_24376 q G hG a b num den j hb hden exists_ad_nilpotent_eigenvector_of_row_pairings] at h_loc_1568
  refine ⟨⟨num, den, j, ζ, α, s, u, n, y₂, uniform_bound_self_adjoint_integral_matrix, tb, M₀, h_loc_24364, du, iterated_directional_deriv⟩, ?_⟩
  exact
    { stalk_maps_of_point_eq := exists_ad_nilpotent_eigenvector_of_row_pairings
      mab_100 := h_arg_12882
      split := hsplit
      exists_integer_of_power_basis_exists_root := h_loc_9115
      scaled_ball_mean_le_integral := hdisc
      det_den_ne_zero := hden
      value_ne_zero_iff_is_unit_at := hy
      parameters_ne_zero := ⟨hs, hn, hM, hΔ⟩
      coeff_top_second_var_ne_zero := hlead
      exists_homogeneous_substitution := hG'
      coeff := h_loc_5654
      finite_set_bound_4 := h_le_869
      height_bound_at_infinite_place := h_loc_5752
      numerator_height_le := hnum
      denominator_height_le := h_arg_10359
      log_norm_span_le := hgcd
      square_corner_bounds_algebra_map := h_arg_11122
      zeta_twist_bound := h_loc_9143
      beta_bound := hα
      log_abs_le_quartic := h_arg_1349
      partial_product_height_le := shear_error_le_max
      log_residue_norm_lower_bound := h_loc_4271
      radical := h_loc_1568
      log_abs_coefficient_le := h_arg_7276
      denominator_degree_bound := h_arg_981 }

end w_arith.ridout_form_condition
