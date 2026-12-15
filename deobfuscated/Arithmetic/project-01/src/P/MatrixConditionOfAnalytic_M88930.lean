import P.ExistsBoundedDegreeMap_M97223
import P.FinrankAdjoinLeCardOfGaloisLabels_M10814
set_option autoImplicit false

open MvPolynomial

namespace SmoothHypersurfaces_1

theorem matrix_condition_of_analytic : vector_family_size_laws_and_bound → valuation_growth_condition_10 := by
  intro gb n d r p c θ e l hm
  obtain ⟨a, K, hK, h⟩ := lie_trace_nondegeneracy.scaled_ball_mean_le_integral (e.φ l)
  refine ⟨a * p, p.factorial * (√(2 / c) * K) ^ (2 * p), fun F ξ R hF hξ hR hb => ?_⟩
  have hp : 0 < K * R ^ a := by positivity
  have k := lie_trace_nondegeneracy.addition_formula_derivatives (p := p) (d := d) (fun v : Fin p → EuclideanSpace ℂ (Fin r × Fin r) => vector_family_size v)
    (fun v M => (gb p _ v).2.2.1 M) (fun v B => (gb p _ v).2.2.2 B) (θ F) (bounded_family_indices n d) (fun α hα => lie_trace_nondegeneracy.finrank_adjoin_le_card_of_galois_labels α hα)
    (val F (e.φ l)) (√(2 / c) * (K * R ^ a)) (by positivity) (fun η hη h1 => ?_) ξ hξ
  · refine k.trans (le_of_eq ?_)
    congr 1
    rw [← mul_assoc (√(2 / c)), mul_pow _ (R ^ a), ← pow_mul, mul_assoc (p.factorial : ℝ)]
    congr 3
    ring
  · by_cases hw : val F (e.φ l) = 0
    · rw [hw, norm_zero, zero_mul]; positivity
    · have hu : 0 < ‖val F (e.φ l)‖ := norm_pos_iff.2 hw
      have hs := hm.norm_sub_le_of_small_ball (fun s => F + s • η) η 0 0 (‖val F (e.φ l)‖ / (K * R ^ a))
        (fun α s _ => (lie_trace_nondegeneracy.exists_branched_fibers_and_pullback F η α s).differentiableAt.differentiableWithinAt)
        (fun s hs => ⟨lie_trace_nondegeneracy.hom hF hη s, fun k _ φ x _ hx => ?_⟩) (Metric.mem_ball_self (div_pos hu hp))
        (fun α => lie_trace_nondegeneracy.exists_branched_fibers_and_pullback F η α 0)
      · rw [zero_smul, add_zero] at hs
        exact lie_trace_nondegeneracy.exists_exponential_counting_parameters hm.pos hu hp hs
      · have h0 : val (F + s • η) (e.φ l) ≠ 0 := by
          have := h (fun α => F.coeff α) (fun α => η.coeff α) R hR hb h1 s (mem_ball_zero_iff.1 hs)
          rw [← lie_trace_nondegeneracy.exists_nonzero_coeff_expansion] at this
          exact this
        exact lie_trace_nondegeneracy.jacobian_common_zero (F + s • η) _ h0 _ (e.cert ℂ _ (lie_trace_nondegeneracy.hom hF hη s) l) k φ x hx

end SmoothHypersurfaces_1
