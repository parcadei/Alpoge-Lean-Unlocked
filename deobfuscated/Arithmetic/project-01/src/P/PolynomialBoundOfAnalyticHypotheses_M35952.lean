import P.IsIntegralOfPrimeLocalTests_M62199
import P.PolynomialExpressionBoundMapOfMonomial_M51961
set_option autoImplicit false

namespace ProjectiveVarieties_1.centralizes_rational_vector
open SmoothLocalCharts

theorem polynomial_bound_of_analytic_hypotheses : AnalyticHypotheses → polynomial_bound_condition_3 := by
  intro L n Z
  have m := fun x : Z.M => mem_chart_source (E n) x
  have eval_annihilator_eq_zero_iff : ∀ (c : AnalyticLocalSection n Z.M) x, x ∈ c.source → toP c (c x) = fderiv ℝ (chartAt (E n) x ∘ c.symm) (c x) := fun c x h => by
    rw [toP, c.left_inv h]; rfl
  have h_loc_7324 : ∀ (c : AnalyticLocalSection n Z.M) x, x ∈ c.source → section_linearization c (c x) = fderiv ℝ (c ∘ (chartAt (E n) x).symm) (chartAt (E n) x x) := fun c x h => by
    rw [section_linearization, c.left_inv h]; rfl
  have tg : ∀ (c : AnalyticLocalSection n Z.M) y, y ∈ c.target → ∃ x, x ∈ c.source ∧ c x = y := fun c y h => ⟨c.symm y, c.map_target h, c.right_inv h⟩
  have cont_diff_at_smul_fderiv_apply : ∀ c : AnalyticLocalSection n Z.M, is_regular_section c → ∀ x₀ x, x ∈ c.source → x ∈ (chartAt (E n) x₀).source → R c (chartAt (E n) x₀) x := fun c h x₀ x p q => h x₀ x ⟨p, q⟩
  have nn : ∀ A : E n →L[ℝ] E n, is_admissible_operator A → 0 ≤ A.det := fun A h => by
    obtain ⟨k, ⟨G⟩⟩ := L.extend_with_witnesses n
    exact (sq_nonneg _).trans ((L.G2 n _ G).2.2.2.2.2 A h).2.1.ge
  refine ⟨fun c h => ⟨fun x₀ x p => ?_, fun y q => ?_⟩, fun x => ⟨(eval_annihilator_eq_zero_iff _ x (m x)).trans (fderiv_chart_comp_symm (m x)), (h_loc_7324 _ x (m x)).trans (fderiv_chart_comp_symm (m x))⟩, fun c h y q => ?_,
    fun c c' h h' x p => ?_, fun c h x₀ x p => ?_, fun c h x₀ x p => ?_⟩
  · have h1 := cont_diff_at_transition (a := c) (b := chartAt (E n) x₀) (L.exists_preimage_of_mem_degree_zero (E n) (E n)) (fun x p q => (h x₀ x ⟨p, q⟩).1) p.1 p.2
    have h2 := cont_diff_at_transition (a := chartAt (E n) x₀) (b := c) (L.exists_preimage_of_mem_degree_zero (E n) (E n)) (fun x p q => (h x₀ x ⟨q, p⟩).2) p.2 p.1
    exact ⟨h1, h2, lt_of_le_of_ne (nn _ (polynomial_expression_bound_map_of_monomials (h x₀ x p).1)) (right_ne_zero_of_mul_eq_one (tendsto_of_flat_valuation_transfer (exi_104 p.1 p.2 h1 h2))).symm⟩
  · obtain ⟨x, p, rfl⟩ := tg c y q
    rw [eval_annihilator_eq_zero_iff c x p, h_loc_7324 c x p]
    exact ⟨polynomial_expression_bound_map_of_monomials (h x x ⟨p, m x⟩).1, polynomial_expression_bound_map_of_monomials (h x x ⟨p, m x⟩).2⟩
  · obtain ⟨x, p, rfl⟩ := tg c y q
    have r := cont_diff_at_smul_fderiv_apply c h x x p (m x)
    rw [eval_annihilator_eq_zero_iff c x p, h_loc_7324 c x p]
    exact ⟨exi_104 (m x) p r.2.1 r.1, exi_104 p (m x) r.1 r.2.1, r.2.2⟩
  · have r := cont_diff_at_smul_fderiv_apply c h x x p.1 (m x)
    have r' := cont_diff_at_smul_fderiv_apply c' h' x x p.2 (m x)
    have s := r.trans (r'.symm p.2 (m x)) p.1 (m x) p.2
    rw [eval_annihilator_eq_zero_iff c x p.1, eval_annihilator_eq_zero_iff c' x p.2, h_loc_7324 c x p.1, h_loc_7324 c' x p.2]
    refine ⟨s.1, s.2.2, (smooth_transition_chain_rule _ p.1 p.2 s.1 r'.1).2, (smooth_transition_chain_rule c' (m x) p.1 r.2.1 s.1).2, exi_104 p.1 p.2 s.1 s.2.1, fun k k' => ?_⟩
    have d := (abs_val_form_le c' p.1 (m x) (k x x ⟨p.1, m x⟩).1 (k' x x ⟨p.2, m x⟩).2).1
    exact ⟨d, polynomial_expression_bound_map_of_monomials d⟩
  · obtain ⟨c', h', q, r1, r2⟩ := h x p.1
    have r : R c' c x := ⟨r1, sym q p.1 r1 r2.ne', r2⟩
    exact (r.symm q p.1).trans (cont_diff_at_smul_fderiv_apply c' h' x₀ x q p.2) p.1 q p.2
  · obtain ⟨c', h', q, r1, r2⟩ := h x p.1
    exact ⟨(abs_val_form_le _ p.1 q r2 (h' x₀ x ⟨q, p.2⟩).1).1, (abs_val_form_le c p.2 q (h' x₀ x ⟨q, p.2⟩).2 r1).1⟩

end ProjectiveVarieties_1.centralizes_rational_vector
