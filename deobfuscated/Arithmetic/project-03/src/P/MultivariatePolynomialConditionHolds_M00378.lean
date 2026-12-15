module
public import P.LocalReconstructionWeight_M55670

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial NumberField Height Module

private lemma Cone.jacobian_level_condition.jacobian_level_mono_1 {𝒞 : Cone} {s N : ℕ} (h : 𝒞.jacobian_level_condition s)
    (hsN : s ≤ N) : 𝒞.jacobian_level_condition N := by
  have int_109 : (s : ℤ) ≤ N := by exact_mod_cast hsN
  obtain ⟨exists_finite_bihomogeneous_relations, q, hlo_136, hcard, h_mem_1227, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, h_mem_1469⟩ := h
  refine ⟨exists_finite_bihomogeneous_relations, q, hlo_136, hcard.trans hsN,
    fun G hG => ⟨(h_mem_1227 G hG).1.trans hsN, fun a => ((h_mem_1227 G hG).2 a).trans int_109⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hsN, fun k =>
      ⟨((hq y).2.2.2 k).1.trans hsN, fun a => (((hq y).2.2.2 k).2 a).trans int_109⟩⟩,
    hθ.trans hsN, hη.trans hsN, hΦ.trans hsN, hA.trans hsN, fun y => (hwt y).trans hsN,
    hk.trans hsN, fun f => ⟨(hW f).1.trans hsN, fun a => ((hW f).2 a).trans int_109⟩,
    fun α => ⟨(hΔ α).1.trans hsN, fun a => ((hΔ α).2 a).trans int_109⟩,
    fun α i => ⟨(h_mem_1469 α i).1.trans hsN, fun a => ((h_mem_1469 α i).2 a).trans int_109⟩⟩

private lemma Cone.jacobian_level_condition.first_index_le_jacobian_level {𝒞 : Cone} {s : ℕ} (h : 𝒞.jacobian_level_condition s) : 𝒞.k₁ ≤ s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk, -, -, -⟩ := h
  exact hk

private lemma cast_matrix_size_sub_two (g : ℕ) (hg : 2 ≤ g) :
    ((g * matrix_size_bound_3 g - 2 : ℕ) : ℝ) = (g : ℝ) * matrix_size_bound_3 g - 2 := by
  have h2 : 2 ≤ g * matrix_size_bound_3 g := by
    have : 1 ≤ matrix_size_bound_3 g := by unfold matrix_size_bound_3; omega
    nlinarith
  push_cast [h2]
  ring

private lemma joint_dimension_bounds (G g k : ℕ) (hk : k ≤ G) :
    G ≤ G + g + g * G + 1 ∧ g ≤ G + g + g * G + 1 ∧ g * k - 2 ≤ G + g + g * G + 1 := by
  have : g * k ≤ g * G := Nat.mul_le_mul_left g hk
  refine ⟨by omega, by omega, by omega⟩

theorem multivariate_polynomial_condition_holds_1 : multivariate_polynomial_condition_47 := by
  intro G M₀ F C hθ hS hA hR g hg
  obtain ⟨hpos, h_mem_1921⟩ := hθ g hg
  refine ⟨hpos, fun M hM hdvd n => ?_⟩
  obtain ⟨𝒞, b, hbG, h_loc_2794, hsize, h_loc_3106⟩ := h_mem_1921 M hM hdvd
  have hg0 : 0 < g := by omega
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
    hA 𝒞 g M (G (g + M)) h_loc_2794 hsize τ hτ h_exists_166 L (i.comp (algebraMap L L')) y hy'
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
  have h_le_2070 : finrank ℚ L'' ≤ F (G (g + M)) * d := by
    rw [h_loc_3154, mul_comm (F (G (g + M)))]
    exact Nat.mul_le_mul_left _ exists_weighted_homogeneous_monic_relation
  have exc_101 : y ∘ index_equiv_3 ≠ 0 := by
    intro h
    apply hy0
    funext a
    have := congrFun h (index_equiv_3.symm a)
    simpa using this
  have hk : matrix_size_bound_3 g ≤ G (g + M) := h_loc_2794.1 ▸ hsize.first_index_le_jacobian_level
  obtain ⟨h1, h2, h3⟩ := joint_dimension_bounds (G (g + M)) g (matrix_size_bound_3 g) hk
  have hB := hS 𝒞 g (g * matrix_size_bound_3 g - 2) b (G (g + M) + g + g * G (g + M) + 1)
    (fun _ => G (g + M)) (hsize.jacobian_level_mono_1 h1) hg0 h2 h3 (hbG.trans h1) h_loc_3106
    (F (G (g + M)) * d) n h1 L L'' h_le_2070 (y ∘ index_equiv_3) y'' hrel hΔ exc_101
  rw [logHeight_comp_equiv] at hB
  beta_reduce at hB
  rw [← hd, ← hw₁] at hB
  set K : ℝ := (C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n : ℝ) with hK
  have h_loc_22722 : relative_height L w₁ = logHeight w₁ / finrank L L'' := rfl
  have key : (g : ℝ) * relative_height L w₁ =
      d * ((g : ℝ) * logHeight w₁ / finrank ℚ L'') := by
    have h_loc_24583 : (0 : ℝ) < finrank L L'' := by exact_mod_cast Module.finrank_pos
    rw [h_loc_22722, h_loc_3154]
    push_cast
    field_simp
  rw [← h_loc_16608, key]
  change _ ≤ _ + ((d * C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n : ℕ) : ℝ)
  push_cast
  rw [← hK]
  have hB' := mul_le_mul_of_nonneg_left hB h_loc_9470.le
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (d : ℝ) * ((((g * matrix_size_bound_3 g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y / d +
      ((g : ℝ) * (Real.log |(discr L : ℝ)| / d) + K)) =
      (((g * matrix_size_bound_3 g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y +
        g * Real.log |(discr L : ℝ)| + d * K := by
    field_simp
    ring
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, cast_matrix_size_sub_two g hg] at hB'
  linarith

end w_arith.AbelianHeights_1
