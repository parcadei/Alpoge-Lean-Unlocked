module
public import P.FractionalLinearDifference_M62941

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open Complex ComplexConjugate IntegralPolynomialModules

private theorem quadratic_locus_subset_line_or_circle {c p q e : ℝ} (h : c ≠ 0 ∨ p ≠ 0 ∨ q ≠ 0 ∨ e ≠ 0) :
    (∃ a' b' c' : ℝ, (a' ≠ 0 ∨ b' ≠ 0) ∧
      {u : ℂ | c * normSq u + p * u.re + q * u.im + e = 0} ⊆ complex_region_1 a' b' c') ∨
    (∃ (u₀ : ℂ) (r : ℝ), 0 < r ∧
      {u : ℂ | c * normSq u + p * u.re + q * u.im + e = 0} ⊆ Metric.sphere u₀ r) ∨
    {u : ℂ | c * normSq u + p * u.re + q * u.im + e = 0}.Subsingleton := by
  by_cases hc : c = 0
  · subst hc
    by_cases hpq : p = 0 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := hpq
      have he : e ≠ 0 := by simpa using h
      refine Or.inr <| Or.inr fun u hu => ?_
      simp [he] at hu
    · refine Or.inl ⟨p, q, -e, not_and_or.1 hpq, fun u hu => ?_⟩
      simp only [Set.mem_ofPred_eq, complex_region_1] at hu ⊢
      linarith
  · set u₀ : ℂ := ⟨-p / (2 * c), -q / (2 * c)⟩
    set R : ℝ := (p ^ 2 + q ^ 2) / (4 * c ^ 2) - e / c
    have key (u : ℂ) (hu : c * normSq u + p * u.re + q * u.im + e = 0) : normSq (u - u₀) = R := by
      have : normSq (u - u₀) - R = (c * normSq u + p * u.re + q * u.im + e) / c := by
        simp only [normSq_apply, sub_re, sub_im, u₀, R]
        field_simp
        ring
      rwa [hu, zero_div, sub_eq_zero] at this
    rcases lt_trichotomy R 0 with hR | hR | hR
    · refine Or.inr <| Or.inr fun u hu => ?_
      exact absurd (key u hu) (by linarith [normSq_nonneg (u - u₀)])
    · refine Or.inr <| Or.inr fun u hu v wed_100 => ?_
      have h_mem_1062 := key u hu
      have hv₀ := key v wed_100
      rw [hR, normSq_eq_zero, sub_eq_zero] at h_mem_1062 hv₀
      rw [h_mem_1062, hv₀]
    · refine Or.inr <| Or.inl ⟨u₀, √R, Real.sqrt_pos.2 hR, fun u hu => ?_⟩
      rw [Metric.mem_sphere, dist_eq, norm_def, key u hu]

private theorem exists_generalized_circle {c p q e : ℝ} (h : c ≠ 0 ∨ p ≠ 0 ∨ q ≠ 0 ∨ e ≠ 0)
    {u₀ u₁ : ℂ} (eva_108 : u₀ ≠ u₁) (h₀ : c * normSq u₀ + p * u₀.re + q * u₀.im + e = 0)
    (h₁ : c * normSq u₁ + p * u₁.re + q * u₁.im + e = 0) :
    ∃ Γ, complex_lattice_condition Γ ∧
      {u : ℂ | c * normSq u + p * u.re + q * u.im + e = 0} ⊆ Γ := by
  rcases quadratic_locus_subset_line_or_circle h with ⟨a', b', c', hab, hL⟩ | ⟨v, r, hr, hC⟩ | hP
  · exact ⟨_, Or.inl ⟨a', b', c', hab, rfl⟩, hL⟩
  · exact ⟨_, Or.inr ⟨v, r, hr, rfl⟩, hC⟩
  · exact absurd (hP h₀ h₁) eva_108

theorem complex_ring_condition : fractional_linear_conjugate_zeros_in_lattice := by
  intro α β γ δ u₀ u₁ eva_108 huv h₀ h₁
  have twisted_real_part_cosine_bound (u : ℂ) (hu : fractional_linear_difference α β γ δ u (conj u) = 0) :
      α.re * normSq u + (β.re + γ.re) * u.re + (γ.im - β.im) * u.im + δ.re = 0 := by
    rw [fractional_linear_difference, mul_conj] at hu
    have := congrArg re hu
    simp only [add_re, mul_re, ofReal_re, ofReal_im, conj_re, conj_im, zero_re] at this
    linear_combination this
  have has_fderiv_at_im_of_has_deriv_at (u : ℂ) (hu : fractional_linear_difference α β γ δ u (conj u) = 0) :
      α.im * normSq u + (β.im + γ.im) * u.re + (β.re - γ.re) * u.im + δ.im = 0 := by
    rw [fractional_linear_difference, mul_conj] at hu
    have := congrArg im hu
    simp only [add_im, mul_im, ofReal_re, ofReal_im, conj_re, conj_im, zero_im] at this
    linear_combination this
  by_cases hr : α.re ≠ 0 ∨ β.re + γ.re ≠ 0 ∨ γ.im - β.im ≠ 0 ∨ δ.re ≠ 0
  · obtain ⟨Γ, hΓ, hsub⟩ := exists_generalized_circle hr huv (twisted_real_part_cosine_bound _ h₀) (twisted_real_part_cosine_bound _ h₁)
    exact ⟨Γ, hΓ, fun u hu ↦ hsub (twisted_real_part_cosine_bound u hu)⟩
  · have hi : α.im ≠ 0 ∨ β.im + γ.im ≠ 0 ∨ β.re - γ.re ≠ 0 ∨ δ.im ≠ 0 := by
      by_contra! h0
      simp only [not_or, not_not] at hr
      rcases eva_108 with h | h | h | h <;>
        exact h (Complex.ext (by simp only [zero_re]; linarith) (by simp only [zero_im]; linarith))
    obtain ⟨Γ, hΓ, hsub⟩ := exists_generalized_circle hi huv (has_fderiv_at_im_of_has_deriv_at _ h₀) (has_fderiv_at_im_of_has_deriv_at _ h₁)
    exact ⟨Γ, hΓ, fun u hu ↦ hsub (has_fderiv_at_im_of_has_deriv_at u hu)⟩

end Corollaries_1.NumberFieldPolynomials_4
