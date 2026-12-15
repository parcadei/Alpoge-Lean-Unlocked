import P.ExistsHomogeneousExtension_M82765
import P.OneLeNumberFieldLogBound_M81874
import P.MonicSpecializationBound_M93626
import P.IntegralPowerBasisRelation_M68901

section

noncomputable section

namespace ExplicitBounds_1.ArithmeticCoefficients

open NumberField

private theorem number_field_log_bound_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ w_arith.translated_modular_norm.number_field_log_bound F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold w_arith.translated_modular_norm.number_field_log_bound
  linarith [Real.log_nonneg h]

private theorem cubic_le_pairing_degree (d : ℕ) :
    4 * ((d : ℝ) + 1) ^ 3 ≤ pairing_degree_bound d := by
  unfold pairing_degree_bound
  push_cast
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ d + 1) 3]

private theorem double_succ_le_pairing_degree (d : ℕ) :
    2 * ((d : ℝ) + 1) ≤ pairing_degree_bound d := by
  unfold pairing_degree_bound
  push_cast
  have h : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith [d.cast_nonneg (α := ℝ)])
    (by norm_num)
  linarith

theorem exists_number_field_presentation (F : Type) [Field F] [NumberField F] (d : ℕ)
    (hd : Module.finrank ℚ F = d) :
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
      NumberFieldPresentation F d θ f Δ co := by
  obtain ⟨θ, exists_weighted_homogeneous_monic_relation, hθ⟩ := exists_bounded_nat_for_power_sum_adjoin F d hd
  obtain ⟨f, h_monic_17, hfd, scaled_root_bound, hind, hf⟩ := exists_presentation_polynomial F d θ hd exists_weighted_homogeneous_monic_relation hθ
  obtain ⟨Δ, hΔ, h_loc_9115, h_le_6381, h_loc_18213⟩ :=
    monic_specialization_bound F d θ f hd h_monic_17 hfd scaled_root_bound hind hθ
  choose c hc using h_loc_18213
  have log_height_add_le_of_finrank_le (x y : 𝓞 F) : c (x + y) = c x + c y :=
    hind.fintypeLinearCombination_injective <| by
      simp only [Fintype.linearCombination_apply, Pi.add_apply, add_smul,
        Finset.sum_add_distrib, ← hc, mul_add]
  have hL := number_field_log_bound_nonneg F
  refine ⟨θ, f, Δ, AddMonoidHom.mk' c log_height_add_le_of_finrank_le,
    { finrank_eq := hd
      monic := h_monic_17
      natDegree_eq := hfd
      aeval_eq_zero := scaled_root_bound
      linearIndependent := hind
      exists_resultant_bezout_coeffs := h_loc_9115
      ne_zero := hΔ
      bound_trans := h_le_6381.trans <|
        mul_le_mul_of_nonneg_right (cubic_le_pairing_degree d) hL
      polynomial_witness_eq := hf
      log_height_le_of_place_bound := hθ.trans <|
        mul_le_mul_of_nonneg_right (double_succ_le_pairing_degree d) hL
      mul_eq_sum_support_product := hc
      integral_power_basis_relation := fun x a =>
        integral_power_basis_relation F d θ f Δ hd h_monic_17 hfd scaled_root_bound hind hθ hΔ h_le_6381 x (c x) (hc x) a }⟩

end ExplicitBounds_1.ArithmeticCoefficients
