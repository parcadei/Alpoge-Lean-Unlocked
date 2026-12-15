module
public import P.KroneckerReductionHypotheses_M40439

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma second_period_ne_zero_1 (L : PeriodPair) : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

theorem period_pair_separation_of_no_hom {W₁ W₂ : WeierstrassCurve ℂ}
    (h : ∀ L₁ L₂ : PeriodPair, is_period_pair W₁ L₁ → is_period_pair W₂ L₂ → ∀ α : ℂ,
      (∀ ω ∈ L₁.lattice, α * ω ∈ L₂.lattice) → α = 0)
    (Λ₁ Λ₂ : PeriodPair) (h₁ : is_period_pair W₁ Λ₁) (h₂ : is_period_pair W₂ Λ₂) (τ₁ τ₂ : ℍ)
    (hτ₁ : (τ₁ : ℂ) = Λ₁.ω₁ / Λ₁.ω₂) (hτ₂ : (τ₂ : ℂ) = Λ₂.ω₁ / Λ₂.ω₂)
    (X : Matrix (Fin 2) (Fin 2) ℤ) : ¬ PrescribedLocalFactors X τ₁ τ₂ := by
  rintro ⟨dif_105, hX⟩
  have hw₁ := second_period_ne_zero_1 Λ₁
  have hw₂ := second_period_ne_zero_1 Λ₂
  have hμ : (X 0 0 : ℂ) - X 1 0 * τ₂ ≠ 0 := by
    intro h0
    have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, zero_mul,
      add_zero, zero_sub, Complex.zero_im, neg_eq_zero, mul_eq_zero, Int.cast_eq_zero] at has_fderiv_at_im_of_has_deriv_at
    have hc : X 1 0 = 0 := has_fderiv_at_im_of_has_deriv_at.resolve_right (UpperHalfPlane.im_pos τ₂).ne'
    have ha : X 0 0 = 0 := by
      simpa [hc] using h0
    rw [Matrix.det_fin_two, ha, hc] at dif_105
    simp at dif_105
  refine div_ne_zero (mul_ne_zero hμ hw₂) hw₁
    (h Λ₁ Λ₂ h₁ h₂ (((X 0 0 : ℂ) - X 1 0 * τ₂) * Λ₂.ω₂ / Λ₁.ω₂) ?_)
  intro ω hω
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
  refine PeriodPair.mem_lattice.mpr ⟨m * X 1 1 - n * X 1 0, n * X 0 0 - m * X 0 1, ?_⟩
  have e₁ : Λ₁.ω₁ = τ₁ * Λ₁.ω₂ := by rw [hτ₁]; field_simp
  have e₂ : Λ₂.ω₁ = τ₂ * Λ₂.ω₂ := by rw [hτ₂]; field_simp
  have key : ((X 0 0 : ℂ) - X 1 0 * τ₂) * Λ₂.ω₂ / Λ₁.ω₂ * (m * (τ₁ * Λ₁.ω₂) + n * Λ₁.ω₂) =
      ((X 0 0 : ℂ) - X 1 0 * τ₂) * Λ₂.ω₂ * (m * τ₁ + n) := by
    field_simp
  rw [e₁, e₂, key]
  push_cast
  linear_combination (-(m : ℂ) * Λ₂.ω₂) * hX

end Corollaries_1
