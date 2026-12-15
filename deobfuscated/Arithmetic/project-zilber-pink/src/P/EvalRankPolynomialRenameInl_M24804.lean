module

public import P.ThetaFrameLocus_M78757

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

private theorem siegel_imaginary_identity (g : ℕ) : Siegel_1 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨(Matrix.isSymm_one).smul I, ?_⟩
  have h : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h]
  exact Matrix.PosDef.one

private theorem period_frame_coordinates_mem {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) : period_frame_coordinates M τ ∈ theta_frame_locus g M := by
  refine ⟨τ, hτ, 1, ?_⟩
  funext y
  cases y <;> simp [period_frame_coordinates]

private theorem eval_rank_polynomial_rename_inl {g M : ℕ} (T : Finset (Der_100 g M))
    (x : Der_100 g M ⊕ Frame g M → ℂ) :
    eval x (rename Sum.inl (rank_condition_polynomial_1 T)) = eval (fun c => x (Sum.inl c)) (rank_condition_polynomial_1 T) := by
  rw [eval_rename]
  rfl

theorem period_polynomial_condition_2 : polynomial_locus_condition_2 := by
  intro h_loc_5635 h_arg_6247 g
  obtain ⟨M₀, h_loc_3537, hM⟩ := h_loc_5635 g
  refine ⟨4 * M₀, by omega, fun M h_lt_1269 hdvd => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 M₀) hdvd
  have h_loc_1799 : M₀ ∣ M := dvd_trans (dvd_mul_left M₀ 4) hdvd
  obtain ⟨T, hT, h_ne_zero_192⟩ := h_arg_6247 g M h_lt_1269 h4 _ (siegel_imaginary_identity g)
  refine ⟨rename Sum.inl (rank_condition_polynomial_1 T), ⟨_, siegel_imaginary_identity g, ?_⟩, fun x hx hxh => ?_⟩
  · rw [eval_rank_polynomial_rename_inl]
    exact h_ne_zero_192
  · have hz : x ∈ zeroLocus ℂ (frame_relation_ideal g M) := by
      intro p hp
      change eval x p = 0
      exact hx p fun τ hτ => hp _ (period_frame_coordinates_mem (M := M) hτ)
    rw [eval_rank_polynomial_rename_inl] at hxh
    obtain ⟨τ, hτ, s, hs⟩ := hM M h_lt_1269 h_loc_1799 x hz ⟨T, hT, hxh⟩
    exact ⟨τ, hτ, s, hs⟩

end w_arith.AbelianHeights_1
