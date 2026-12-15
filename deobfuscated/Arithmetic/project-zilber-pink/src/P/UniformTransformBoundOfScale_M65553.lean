import P.TwistedTraceFormApply_M78409
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix
section h_arg_11726
variable {K : Type} [Field K] (v : Val K)
end h_arg_11726
section h_arg_5652
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] (v : Val K)
variable {c : ℕ} {b : ℝ}
end h_arg_5652
section h_arg_8432
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K] {T : Submodule K (complex_coordinate_condition n K)} (R : EquivariantProjection L T) (v : Val K)
end h_arg_8432
section h_arg_1269
variable {n n' : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket n'} {K : Type} [Field K] [CharZero K]
end h_arg_1269
section finite_index_family_15
variable {n n' : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (complex_coordinate_condition n K)}
  (R : EquivariantProjection L T) (v : Val K)
end finite_index_family_15
theorem uniform_transform_bound_of_scale [PolynomialMethods.T.Sc] : finite_scale_index.finitary_prime_condition.T.uniform_transform_bound_3 := by
  intro n n'
  refine ⟨2 * n + 2, fun c hc => ⟨6, ?_⟩⟩
  intro L L' K _ _ T T' R R' v b e e' ψ hpd
  obtain ⟨⟨ok, h_loc_15063⟩, ⟨hps, exists_bounded_automorphy_factor_1, -⟩, ⟨hbe, h_loc_18397, hπ, -, hgd, -⟩⟩ := hpd
  have hsl' := exists_bounded_automorphy_factor_1
  obtain ⟨hT, -, -⟩ := hsl'
  have h_loc_10721 := hps
  obtain ⟨eval2_smul_of_is_homogeneous, -, -, -, -⟩ := h_loc_10721
  have h_loc_12147 := eval2_smul_of_is_homogeneous
  obtain ⟨he, -, h_loc_22746, -, -⟩ := h_loc_12147
  obtain ⟨hb, -⟩ := exists_uniform_inverse_valuation_bound v ok
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ b := by linarith
  refine ⟨affine_projection_level_bound R v h_loc_15063 (by omega) hps exists_bounded_automorphy_factor_1 h_loc_18397 hgd,
    affine_projection_level_bound R v ok (by omega) ⟨eval2_smul_of_is_homogeneous, eval2_smul_of_is_homogeneous, he, rfl, fun a => ?_⟩ exists_bounded_automorphy_factor_1 hbe ?_, ?_⟩
  · exact (h_loc_22746 _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])).symm
  · intro j y s hs hy
    show Ari_100 v (b * s) (e *ᵥ (R.π j *ᵥ y))
    rw [← projection_commutes_with_idempotent R he hT j y]
    exact SeparatingLevelCoordinates.exi_110 (hπ j) hy analytic_polynomial_condition_of_special_linear hs
  · intro a ha hz
    exact arithmetic_family_mono_1 v (arithmetic_family_of_integral_realization R v ok hπ ha hz) (by nlinarith [pow_le_pow_right₀ hb (show 2 ≤ 6 by norm_num)])
end finite_scale_index.finitary_prime_condition
