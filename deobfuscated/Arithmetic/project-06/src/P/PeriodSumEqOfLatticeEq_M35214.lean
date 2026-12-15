module
public import P.PeriodPairOfScale_M97211

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane

theorem period_sum_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) (n : ℕ) :
    L.G n = L'.G n := by
  rw [PeriodPair.G, PeriodPair.G, h]

private theorem first_period_ne_zero_1 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

private theorem second_period_ne_zero_1 (L : PeriodPair) : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

private theorem period_ratio_im_ne_zero_2 (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro has_fderiv_at_im_of_has_deriv_at
  set z := L.ω₂ / L.ω₁ with hz
  have h1 := first_period_ne_zero_1 L
  have hzr : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [has_fderiv_at_im_of_has_deriv_at]
  have h2 : L.ω₂ = (z.re : ℂ) * L.ω₁ := by
    rw [← hzr, hz, div_mul_cancel₀ _ h1]
  have h3 : z.re • L.ω₁ + (-1 : ℝ) • L.ω₂ = 0 := by
    rw [h2, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have := (LinearIndependent.pair_iff.1 L.indep) _ _ h3
  norm_num at this

theorem exists_scaled_lattice (L : PeriodPair) :
    ∃ (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0), L.lattice = (period_pair_of_scale τ μ hμ).lattice := by
  have h1 := first_period_ne_zero_1 L
  have h2 := second_period_ne_zero_1 L
  rcases lt_or_gt_of_ne (period_ratio_im_ne_zero_2 L) with has_fderiv_at_im_of_has_deriv_at | has_fderiv_at_im_of_has_deriv_at
  · have h_cont_127 : 0 < (L.ω₁ / L.ω₂).im := by
      rw [← inv_div, Complex.inv_im, neg_div]
      exact neg_pos.2 (div_neg_of_neg_of_pos has_fderiv_at_im_of_has_deriv_at (Complex.normSq_pos.2 (div_ne_zero h2 h1)))
    refine ⟨UpperHalfPlane.mk (L.ω₁ / L.ω₂) h_cont_127, L.ω₂, h2, ?_⟩
    simp only [PeriodPair.lattice, period_pair_of_scale, mul_div_cancel₀ _ h2,
      Set.pair_comm L.ω₁ L.ω₂]
  · refine ⟨UpperHalfPlane.mk (L.ω₂ / L.ω₁) has_fderiv_at_im_of_has_deriv_at, L.ω₁, h1, ?_⟩
    simp only [PeriodPair.lattice, period_pair_of_scale, mul_div_cancel₀ _ h1]

end Corollaries_1
