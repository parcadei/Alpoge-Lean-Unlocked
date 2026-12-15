import P.Core_M72772

namespace w_arith.AbelianHeights_1

open Complex Matrix

theorem summable_norm_theta_terms_1 {t : ℂ} (ht : 0 < t.im) (a b : ℂ) : Summable fun n : ℤ =>
    ‖exp (Real.pi * I * ((n + a) * (t * (n + a))) + 2 * Real.pi * I * ((n + a) * b))‖ := by
  refine (((summable_jacobiTheta₂_term_iff (a * t + b) t).2 ht).mul_left
    (exp (Real.pi * I * (a * t * a + 2 * a * b)))).norm.congr fun n => ?_
  rw [jacobiTheta₂_term, ← exp_add]
  congr 2
  ring

theorem finite_complex_matrix_condition : theta_value_rank_two_factorization := fun M τ _ hτ => by
  have ht : 0 < (τ 0 0).im := hτ.2.diag_pos (i := 0)
  refine ⟨⟨isSymm_diagonal _, ?_⟩, fun c => ?_⟩
  · rw [double_period_matrix, diagonal_map rfl]
    exact PosDef.diagonal fun _ => ht
  simp only [theta_value_at_level, the_102, ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq,
    ← (piFinTwoEquiv fun _ => ℤ).symm.tsum_eq, dotProduct, mulVec, Fin.sum_univ_one]
  refine Eq.trans (tsum_congr fun n => ?_)
    (tsum_mul_tsum_of_summable_norm (summable_norm_theta_terms_1 ht _ _) (summable_norm_theta_terms_1 ht _ _)).symm
  rw [← exp_add]
  simp [double_period_matrix, rank_two_equiv_prod]
  ring_nf

end w_arith.AbelianHeights_1
