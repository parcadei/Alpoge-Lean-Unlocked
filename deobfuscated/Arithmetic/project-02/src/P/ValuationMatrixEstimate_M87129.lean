import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem valuation_matrix_estimate_1 : matrix_rank_condition := by
  intro T hb h1 h2 h3 h4 L Ω F _ _ _ _ _ _ t₀ hB X b hg A hA hf η hη
  obtain ⟨S, M, E, μ, hM, hE, hμ⟩ := h1 L Ω F t₀ hB X b hg (η / 3) (by positivity)
  obtain ⟨S', M', P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h4 L Ω F t₀ hB hg X b S M hM E μ hE A hA hf
  have μ1 : ∀ n : ℕ, b.1 (μ ^ n) ≤ 1 := fun n => by
    rw [map_pow]
    exact pow_le_one' hE.small.2.le n
  refine ⟨S', M', P, μ ^ 3, p1, pow_ne_zero _ hE.small.1, μ1 3, ?_, p2, fun φ hφ g hg' => ?_⟩
  · rw [map_pow, matrix_bounds_of_pow]
    push_cast
    linarith
  obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := h3 L Ω F t₀ hB hg X b S M hM hE.submodule_valuation_law E hE.mat_110 A hA (μ • φ)
    ((hb L Ω F t₀ hB X b S M hM.pre 2).2.2.1 (valuation_witness_smul hE.small.2.le (mem_valuation_witness ((exists_scaled_chart_comparison ..).mp hφ).1)))
    (projection_eq_of_bracket_eq_zero φ hφ) g hg'
  convert weierstrass_operator_add (valuation_witness_mono (fun _ h => mem_valuation_witness (Set.mem_union_left (prods_1 A (exists_ball_differentiable_scaled_chart X b.1 30)) h))
    (h2 L Ω F t₀ hB hg X b S M hM E μ hE f f1 f2))
    (valuation_witness_smul (μ1 2) (valuation_witness_mono (fun _ h => mem_valuation_witness (Set.mem_union_right _ h)) map_ring_bifiltration_exp_mul_exp)) using 1
  simp only [Algebra.smul_def, map_pow]
  ring

end w_arith.ValuedFieldExtensions_5.Loc
