module
public import P.ExtendCoordinates_M37437
public import P.ExistsUniformSiegelBound_M63948

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial NumberField Height Module

private lemma cast_finsupp_weight (g : ℕ) (hg : 2 ≤ g) :
    ((g * matrix_size_bound_3 g - 2 : ℕ) : ℝ) = (g : ℝ) * matrix_size_bound_3 g - 2 := by
  have h2 : 2 ≤ g * matrix_size_bound_3 g := by
    have : 1 ≤ matrix_size_bound_3 g := by unfold matrix_size_bound_3; omega
    nlinarith
  push_cast [h2]
  ring

theorem matrix_condition_of_field_condition (hθ : exists_theta_cone_with_affine_chart) (hS : coordinate_extension_polynomial_condition_1)
    (hA : coordinate_extension_polynomial_condition) (hR : relative_height_eq_of_proportional_embeddings) : number_field_matrix_condition_11 := by
  intro g hg
  obtain ⟨M₀, h_loc_3537, h_mem_1921⟩ := hθ g hg
  refine ⟨M₀, h_loc_3537, fun M hM hdvd ε hε => ?_⟩
  obtain ⟨𝒞, b, h_loc_2794, h_loc_3106⟩ := h_mem_1921 M hM hdvd
  obtain ⟨D, hD⟩ := hA 𝒞 g M h_loc_2794
  have hg0 : 0 < g := by omega
  have hC : ∀ d : ℕ, ∃ C : ℝ,
      𝒞.arithmetic_error_bound g (g * matrix_size_bound_3 g - 2) (D * d) ε fun D _ => g * D + C :=
    fun d => hS 𝒞 g (g * matrix_size_bound_3 g - 2) b hg0 h_loc_3106 (D * d) ε hε
  choose C h_loc_3918 using hC
  refine ⟨fun d => d * C d, ?_⟩
  intro τ hτ L L' _ _ _ _ _ i y w hy hw
  obtain ⟨h_arg_3538, h_arg_2257, value, c, hc, com_102⟩ := h_loc_2794.2
  obtain ⟨-, -, ⟨f₀, hf₀⟩, h_loc_18103⟩ := com_102 τ hτ
  have h_exists_166 : ∃ f, derivation_divergence M τ f ≠ 0 := by
    refine ⟨h_arg_2257 f₀, fun h => hf₀ ?_⟩
    rw [h_loc_18103 f₀, h, mul_zero]
  have hy' : embedded_coordinate_condition (i.comp (algebraMap L L')) (theta_value_at_level M τ) y := by
    obtain ⟨κ, hκ⟩ := hy
    exact ⟨κ, by rw [hκ]; rfl⟩
  obtain ⟨L'', _, _, _, i'', index_equiv_3, frame_equiv, y'', κ, hi'', exists_weighted_homogeneous_monic_relation, hκ, hy0, hrel, hΔ, hW⟩ :=
    hD τ hτ h_exists_166 L (i.comp (algebraMap L L')) y hy'
  obtain ⟨h_arg_3919, h_loc_22227⟩ := hw
  have h_ne_zero_532 : h_arg_3919 ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf⟩ := h_exists_166
    exact hf (by rw [h_loc_22227]; simp)
  set w₁ : 𝒞.Φ → L'' := fun f => aeval (𝒞.extend_coordinates (y ∘ index_equiv_3) y'') (𝒞.W f) with hw₁
  have h_loc_16608 : relative_height L w₁ = relative_height L w := by
    refine hR L L'' L' 𝒞.Φ (Frame g M) i'' i frame_equiv w₁ w (κ * h_arg_3919) hi'' (mul_ne_zero hκ h_ne_zero_532) ?_
    intro f
    rw [hw₁, hW f, h_loc_22227]
    simp [mul_assoc]
  set d := finrank ℚ L with hd
  have h_loc_9470 : (0 : ℝ) < d := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  have h_loc_3154 : finrank ℚ L'' = d * finrank L L'' := (Module.finrank_mul_finrank ℚ L L'').symm
  have h_le_2070 : finrank ℚ L'' ≤ D * d := by
    rw [h_loc_3154, mul_comm D]
    exact Nat.mul_le_mul_left _ exists_weighted_homogeneous_monic_relation
  have exc_101 : y ∘ index_equiv_3 ≠ 0 := by
    intro h
    apply hy0
    funext a
    have := congrFun h (index_equiv_3.symm a)
    simpa using this
  have hB := h_loc_3918 d L L'' h_le_2070 (y ∘ index_equiv_3) y'' hrel hΔ exc_101
  rw [logHeight_comp_equiv] at hB
  beta_reduce at hB
  rw [← hd, ← hw₁] at hB
  have h_loc_22722 : relative_height L w₁ = logHeight w₁ / finrank L L'' := rfl
  have key : (g : ℝ) * relative_height L w₁ =
      d * ((g : ℝ) * logHeight w₁ / finrank ℚ L'') := by
    have h_loc_24583 : (0 : ℝ) < finrank L L'' := by exact_mod_cast Module.finrank_pos
    rw [h_loc_22722, h_loc_3154]
    push_cast
    field_simp
  rw [← h_loc_16608, key]
  change _ ≤ _ + (d : ℝ) * C d
  have hB' := mul_le_mul_of_nonneg_left hB h_loc_9470.le
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (d : ℝ) * ((((g * matrix_size_bound_3 g - 2 : ℕ) : ℝ) + ε) * logHeight y / d +
      ((g : ℝ) * (Real.log |(discr L : ℝ)| / d) + C d)) =
      (((g * matrix_size_bound_3 g - 2 : ℕ) : ℝ) + ε) * logHeight y + g * Real.log |(discr L : ℝ)| +
        d * C d := by
    field_simp
    ring
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, cast_finsupp_weight g hg] at hB'
  linarith

end w_arith.AbelianHeights_1
