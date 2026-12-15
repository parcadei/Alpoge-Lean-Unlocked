module
public import P.CoefficientField_M36851

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

private lemma theta_value_genus_zero (M : ℕ) (τ : Matrix (Fin 0) (Fin 0) ℂ) (z : Fin 0 → ℂ)
    (c : Der_100 0 M) : the_102 M τ z c = 1 := by
  simp [the_102, tsum_fintype]

private lemma rank_coefficient_genus_zero (M k : ℕ) (c : Der_100 0 M) :
    rank_condition_coefficient M k c = 1 := by
  simp [rank_condition_coefficient]

theorem chart_polynomial_condition_holds : chart_polynomial_condition := by
  intro M hM φ k _ _ σ _ τ hτ
  refine ⟨τ, 1, hτ, ?_, fun P => ?_⟩
  · funext c
    simp [theta_value_at_level, theta_value_genus_zero, rank_coefficient_genus_zero]
  · simp only [theta_value_genus_zero, rank_coefficient_genus_zero, mul_one, eval_map]
    have h : eval₂ (φ : ℂ →+* ℂ) (fun _ => (1 : ℂ)) P = φ (eval (fun _ => 1) P) := by
      rw [show φ (eval (fun _ => 1) P) = (φ : ℂ →+* ℂ) (eval (fun _ => 1) P) from rfl,
        eval₂_comp]
      simp [Function.comp_def]
    rw [h, map_eq_zero_iff _ φ.injective]

end w_arith.AbelianHeights_1
