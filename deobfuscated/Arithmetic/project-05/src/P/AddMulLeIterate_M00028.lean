import P.CosetDeterminantAbsoluteValueBound_M63982

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open Module

namespace tangent_height_inequality

theorem lt_card_of_cons_linear_independent {F τ : Type} [Field F] [Fintype τ] {q : ℕ} (z : τ → F) (y : Fin q → τ → F)
    (hind : LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F)) : q < Fintype.card τ := by
  have h := hind.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

theorem add_mul_le_iterate {x c d A q m n : ℝ} (hd : 0 ≤ d) (hA : q / m * A ≤ 8 * (n + 1) ^ 3) :
    x + q / m * (c + d * A) ≤ x + q / m * c + 8 * (n + 1) ^ 3 * d := by
  have : q / m * (c + d * A) = q / m * c + d * (q / m * A) := by ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hA hd]

end tangent_height_inequality

theorem tangent_height_inequality_1 : tangent_height_inequality := by
  intro h_loc_22327 h_loc_12608 h_loc_23776 h_arg_9910 n ι τ F _ _ _ Λ ρ s z q y hcard hm hW hΛ h_arg_14368 htan hind
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h0 := h_loc_22327 F τ Λ z y
    have hd : (0 : ℝ) ≤ 8 * (n + 1) ^ 3 * finrank ℚ F := by positivity
    simp only [Nat.cast_zero, zero_add, zero_mul, zero_div]
    linarith
  · obtain ⟨N₀, hN⟩ := h_loc_12608 F ι τ n Λ ρ s z q y hq hcard hm hW hΛ h_arg_14368 htan hind
    have hlim := h_loc_23776 q s.k s.m N₀ _ _ _ _ s.pos hN
    have module_condition_of_extension : q ≤ n := by have := tangent_height_inequality.lt_card_of_cons_linear_independent z y hind; omega
    have hC := h_arg_9910 n q s.m s.pos module_condition_of_extension hm
    exact hlim.trans (tangent_height_inequality.add_mul_le_iterate (by positivity) hC)

end w_arith.witt_homogeneous_certificate.polynomial_height_condition_1
