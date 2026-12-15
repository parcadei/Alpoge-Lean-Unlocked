import P.AdmissibleScale_M54950

noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem prime_residue_statement : finite_measure_bounds_of_admissible_scale := by
  intro K n s _ _ w p
  have ok := w.ok
  have ht : (10 : ℝ) ^ 6 ≤ w_arith.Pri_100.hom_200 s := (w_arith.Pri_100.le_threshold_of_le_million le_rfl).trans ok.1
  have core_of_structural_hypotheses : w_arith.Pri_100.hom_200 s ≤ s.lam := by
    simpa using ok.pow_le_lambda (a := 1) (by have := w.exponent; omega)
  have h_le_2706 : s.lam ≤ s.J := by simpa using ok.lambda_pow_le_scale (a := 1) (by have := K.exponent_lower_bound; omega)
  have blo_104 : 2 ≤ s.J := by linarith
  have h_loc_20167 : 2 * s.J ≤ s.J ^ 10 := by
    have : s.J ≤ s.J ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hp : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) := p.2.1
  have h0 : 0 < w_arith.Pri_100.hom_200 s := by linarith
  refine ⟨⟨?_, by rw [w_arith.Pri_100.weight_pairing_of_twisted_conjugacy]; positivity, ?_, by linarith, by linarith⟩, rfl, ht,
    (w_arith.Pri_100.le_family_threshold (n : ℝ)).trans ok.1, ok.pow_le_lambda w.exponent⟩
  · exact_mod_cast (show (7 : ℝ) ≤ ((p.1 : ℕ) : ℝ) by linarith)
  · rw [w_arith.Pri_100.weight_pairing_of_twisted_conjugacy, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith

end w_arith.E.PrimeResidueEstimates
