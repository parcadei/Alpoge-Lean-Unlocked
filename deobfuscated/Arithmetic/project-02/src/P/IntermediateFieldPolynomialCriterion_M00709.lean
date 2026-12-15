import P.ContainsSpecialLinear_M70313
import P.CommuteOrBoundedCommonMultiple_M03498

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem intermediate_field_polynomial_criterion_2 : polynomial_extension_property_2 := by
  intro special_linear contains_special_linear_2 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch h_le_1259 h_loc_22099 l P hl hE hfP
  have := hx.closed
  by_contra hn
  push Not at hn
  set H0 := is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K) with h_ne_zero_173
  set inverse_matrix_relations := exi_113 K t + H0 with h_loc_1940
  obtain ⟨w, hwl, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := l) (by rintro rfl; simp at hl)
  have h_loc_20566 : l = K ∙ w := (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hwl) (by rw [finrank_span_singleton hw0, hl])).symm
  obtain ⟨M, hM⟩ := (special_linear L Ω K t x ht hx W G ⊥ w).1 h_le_1259.span (by simpa using hw0)
  have hst := (h_le_1259.step ⊥ w M hM).1
  rw [bot_sup_eq, h_le_1259.bot.1, sub_zero, ← h_loc_20566] at hst
  set a := B P P
  set b := B P inverse_matrix_relations
  set cc := B inverse_matrix_relations inverse_matrix_relations
  set β := B (exi_113 K t) inverse_matrix_relations
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * |b| + |cc|) / a + |β| / B (exi_113 K t) P + 1)
  have ist_101 : 0 ≤ (2 * |b| + |cc|) / a := div_nonneg (by positivity) hn.le
  have ite_101 : 0 ≤ |β| / B (exi_113 K t) P := div_nonneg (abs_nonneg _) hfP.le
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have parabolic_automorphism_of_scale : 2 * |b| + |cc| < m * a := by
    have : (2 * |b| + |cc|) / a < m := by linarith
    rwa [div_lt_iff₀ hn] at this
  have hmf : |β| < m * B (exi_113 K t) P := by
    have : |β| / B (exi_113 K t) P < m := by linarith
    rwa [div_lt_iff₀ hfP] at this
  have hm0 : (0 : ℝ) < m := by linarith
  have parabolic_lie_automorphism_iff_real : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hmN : 0 < m := by exact_mod_cast hm0
  set q : ℚ := 1 / (m : ℚ) with hq
  have hqr : (q : ℝ) = 1 / m := by rw [hq]; push_cast; ring
  have h_loc_3991 : ∀ X, B X (P - q • inverse_matrix_relations) = B X P - q * B X inverse_matrix_relations := fun X => by
    simp only [map_sub, map_smul, Rat.smul_def]
  have h_loc_20901 : ∀ X, B (P - q • inverse_matrix_relations) X = B P X - q * B inverse_matrix_relations X := fun X => by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
  have h_loc_18133 : B (P - q • inverse_matrix_relations) (P - q • inverse_matrix_relations) = a - 2 * q * b + q ^ 2 * cc := by
    rw [h_loc_20901, h_loc_3991, h_loc_3991, hB.symm inverse_matrix_relations P]; ring
  have hfq : B (exi_113 K t) (P - q • inverse_matrix_relations) = B (exi_113 K t) P - q * β := h_loc_3991 _
  have tangent_size_one_of_height_axioms : (q : ℝ) * m = 1 := by rw [hqr]; field_simp
  have tan_101 : (0 : ℝ) < q := by rw [hqr]; positivity
  have shifted_commutator_sandwich_eq_zero : 0 < B (P - q • inverse_matrix_relations) (P - q • inverse_matrix_relations) := by
    rw [h_loc_18133]
    have e1 : -(2 * q * b) ≥ -(2 * q * |b|) := by nlinarith [le_abs_self b]
    have e2 : (q : ℝ) ^ 2 * cc ≥ -(q * |cc|) := by
      have h3 : (q : ℝ) ≤ 1 := by nlinarith
      have h4 : (q : ℝ) ^ 2 * cc ≥ (q : ℝ) ^ 2 * (-|cc|) :=
        mul_le_mul_of_nonneg_left (neg_abs_le cc) (by positivity)
      have h5 : (q : ℝ) ^ 2 * |cc| ≤ q * |cc| :=
        mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg cc)
      linarith
    have spe_100 : (q : ℝ) * (2 * |b| + |cc|) < 1 * a := by
      rw [← tangent_size_one_of_height_axioms]; nlinarith
    nlinarith
  have mul_106 : 0 < B (exi_113 K t) (P - q • inverse_matrix_relations) := by
    rw [hfq]
    have : (q : ℝ) * |β| < 1 * B (exi_113 K t) P := by rw [← tangent_size_one_of_height_axioms]; nlinarith
    nlinarith [le_abs_self β]
  have hP' := contains_special_linear_2 L Ω K t x ht hx B hB _ shifted_commutator_sandwich_eq_zero mul_106
  have h1 : EffectiveForm_1 L Ω (c l - q • inverse_matrix_relations) := by
    have := effective_form_add hE hP'
    rwa [show c l - P + (P - q • inverse_matrix_relations) = c l - q • inverse_matrix_relations by abel] at this
  have h2 : EffectiveForm_1 L Ω ((m : ℚ) • c l - inverse_matrix_relations) := by
    have := effective_form_smul (q := (m : ℚ)) (by positivity) h1
    rwa [smul_sub, smul_smul, hq, mul_one_div_cancel parabolic_lie_automorphism_iff_real, one_smul] at this
  have coefficient_linear_map_3 : ParameterIdentities L Ω ((m : ℚ) • (M - D) - inverse_matrix_relations) ((m : ℚ) • c l - inverse_matrix_relations) := by
    obtain ⟨s0, hs0, h0⟩ := hst.symm
    exact ParameterIdentities.fg_adjoin_and_is_transcendence_basis ⟨s0 ^ m, pow_ne_zero _ hs0, fun V hV => by rw [vanishing_bound_nsmul, vanishing_bound_nsmul, h0 V hV, mul_pow, map_pow]⟩
      ParameterIdentities.rfl
  obtain ⟨s, hs0, h_le_1103⟩ := vanishing_iff_exists_bounded_section.mp (coefficient_linear_map_3.effective_form_of_parameter_identities h2)
  refine h_loc_22099 w hw0 m hmN s hs0 fun V hV => ?_
  obtain ⟨u, hu⟩ := exists_witt_coefficients_of_support_bound D V
  have hu' := general_position_iff.mp hu
  have hu0 := general_position_ne_zero hu
  obtain ⟨g, hg0, hg⟩ := exists_valuation_realizer M V
  obtain ⟨τ, h_le_4907, hτ⟩ := exists_valuation_realizer (exi_113 K t) V
  obtain ⟨ξ, h_ne_zero_246, hξ⟩ := exists_valuation_realizer H0 V
  have h_ne_zero_82 : V.valuation τ ≠ 0 := by simpa using h_le_4907
  have h_loc_14649 : V.valuation ξ ≠ 0 := by simpa using h_ne_zero_246
  have h_loc_4404 : V.valuation g ≠ 0 := by simpa using hg0
  have hvu : V.valuation u ≠ 0 := by simpa using hu0
  have hk : V.valuation (s * (u / g) ^ m) * (V.valuation τ * V.valuation ξ) ≤ 1 := by
    have hs := h_le_1103 V hV
    rw [vanishing_bound_sub, vanishing_bound_nsmul, vanishing_bound_sub, h_loc_1940, vanishing_bound_add, ← hg, ← hu', ← hτ, ← hξ] at hs
    rw [map_mul, map_pow, map_div₀]
    calc V.valuation s * (V.valuation u / V.valuation g) ^ m * (V.valuation τ * V.valuation ξ)
        ≤ (V.valuation g / V.valuation u) ^ m / (V.valuation τ * V.valuation ξ) *
            (V.valuation u / V.valuation g) ^ m * (V.valuation τ * V.valuation ξ) :=
          mul_le_mul_left (mul_le_mul_left hs _) _
      _ = 1 := by
        rw [div_pow, div_pow]
        simp only [div_eq_mul_inv]
        rw [show V.valuation g ^ m * (V.valuation u ^ m)⁻¹ * (V.valuation τ * V.valuation ξ)⁻¹ *
            (V.valuation u ^ m * (V.valuation g ^ m)⁻¹) * (V.valuation τ * V.valuation ξ) =
            (V.valuation g ^ m * (V.valuation g ^ m)⁻¹) * (V.valuation u ^ m * (V.valuation u ^ m)⁻¹) *
            ((V.valuation τ * V.valuation ξ) * (V.valuation τ * V.valuation ξ)⁻¹) by ac_rfl]
        rw [mul_inv_cancel₀ (pow_ne_zero _ h_loc_4404), mul_inv_cancel₀ (pow_ne_zero _ hvu),
          mul_inv_cancel₀ (mul_ne_zero h_ne_zero_82 h_loc_14649), one_mul, one_mul]
  have hτ1 : 1 ≤ V.valuation τ := by rw [hτ, vanishing_bound_eq_valuation]; exact le_max_left _ _
  have h_loc_24378 : V.valuation (algebraMap Ω K t) ≤ V.valuation τ := by rw [hτ, vanishing_bound_eq_valuation]; exact le_max_right _ _
  have h_loc_13027 : 1 ≤ V.valuation ξ := by rw [hξ, h_ne_zero_173, pair_valuation_eq_max]; exact le_max_left _ _
  have h_loc_2015 : V.valuation x ≤ V.valuation ξ := by
    rw [hξ, h_ne_zero_173, pair_valuation_eq_max]
    simpa using le_max_right (1 : V.ValueGroup) (V.valuation x)
  set y := s * (u / g) ^ m
  refine ⟨u / g, u, div_ne_zero hu0 hg0, hu, ?_, ?_, ?_, ?_⟩
  · rw [div_div_cancel₀ hu0, mem_iff_mem_homogeneous_span]
    obtain ⟨z, hz, hz'⟩ := (hM.2 V hV g).mpr hg.le
    rw [Submodule.mem_bot] at hz
    simpa [hz] using hz'
  · rw [← V.valuation_le_one_iff]
    refine le_trans ?_ hk
    exact le_mul_of_one_le_right' (one_le_mul hτ1 h_loc_13027)
  · rw [← V.valuation_le_one_iff, map_mul]
    refine le_trans ?_ hk
    exact mul_le_mul_right (h_loc_24378.trans (le_mul_of_one_le_right' h_loc_13027)) _
  · rw [← V.valuation_le_one_iff, map_mul]
    refine le_trans ?_ hk
    exact mul_le_mul_right (h_loc_2015.trans (le_mul_of_one_le_left' hτ1)) _

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
