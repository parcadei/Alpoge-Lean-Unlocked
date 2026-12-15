module
public import P.WeierstrassLevelStructure_M66912

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma second_period_ne_zero_2 (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  simpa using Λ.indep.ne_zero 1

private lemma period_linear_form_ne_zero {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ}
    (hX : PrescribedLocalFactors X τ₁ τ₂) : (X 0 0 : ℂ) - X 1 0 * τ₂ ≠ 0 := by
  intro h0
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h0
  have twisted_real_part_cosine_bound := congrArg Complex.re h0
  simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, Complex.zero_im, Complex.zero_re, UpperHalfPlane.coe_im,
    UpperHalfPlane.coe_re] at has_fderiv_at_im_of_has_deriv_at twisted_real_part_cosine_bound
  have hc : (X 1 0 : ℝ) = 0 := by
    have : (X 1 0 : ℝ) * τ₂.im = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right τ₂.im_pos.ne'
  have ha : (X 0 0 : ℝ) = 0 := by rw [hc] at twisted_real_part_cosine_bound; linarith
  have hc' : X 1 0 = 0 := by exact_mod_cast hc
  have ha' : X 0 0 = 0 := by exact_mod_cast ha
  have dif_105 := hX.1
  rw [Matrix.det_fin_two, hc', ha'] at dif_105
  simp at dif_105
theorem period_pair_comparison_1 {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) (σ₀ : F →+* ℂ)
    (h : weierstrass_curve_equivalence W₁ W₂) (Λ₁ Λ₂ : PeriodPair) (h₁ : is_period_pair (W₁.map σ₀) Λ₁)
    (h₂ : is_period_pair (W₂.map σ₀) Λ₂) (τ₁ τ₂ : ℍ) (hτ₁ : (τ₁ : ℂ) = Λ₁.ω₁ / Λ₁.ω₂)
    (hτ₂ : (τ₂ : ℂ) = Λ₂.ω₁ / Λ₂.ω₂) (X : Matrix (Fin 2) (Fin 2) ℤ) : ¬ PrescribedLocalFactors X τ₁ τ₂ := by
  intro hX
  have hω₁ : Λ₁.ω₂ ≠ 0 := second_period_ne_zero_2 Λ₁
  have hω₂ : Λ₂.ω₂ ≠ 0 := second_period_ne_zero_2 Λ₂
  have hμ := period_linear_form_ne_zero hX
  obtain ⟨-, hc⟩ := hX
  have e₁ : Λ₁.ω₁ = τ₁ * Λ₁.ω₂ := by rw [hτ₁, div_mul_cancel₀ _ hω₁]
  have e₂ : Λ₂.ω₁ = τ₂ * Λ₂.ω₂ := by rw [hτ₂, div_mul_cancel₀ _ hω₂]
  refine div_ne_zero (mul_ne_zero hμ hω₂) hω₁ (h σ₀ Λ₁ Λ₂ h₁ h₂ _ fun ω hω => ?_)
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
  refine PeriodPair.mem_lattice.mpr ⟨m * X 1 1 - n * X 1 0, n * X 0 0 - m * X 0 1, ?_⟩
  have key : ((X 0 0 : ℂ) - X 1 0 * τ₂) * Λ₂.ω₂ / Λ₁.ω₂ * (m * Λ₁.ω₁ + n * Λ₁.ω₂) =
      ((X 0 0 : ℂ) - X 1 0 * τ₂) * Λ₂.ω₂ * (m * τ₁ + n) := by
    rw [e₁]
    field_simp
  rw [key, e₂]
  push_cast
  linear_combination (-(Λ₂.ω₂ * m)) * hc

theorem modular_kernel_expansion {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (τ₁ τ₂ : ℍ)
    (h : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, ¬ PrescribedLocalFactors X τ₁ τ₂) : R ψ τ₁ τ₂ ≠ 0 := by
  exact hR.ne_zero ψ τ₁ τ₂ hψ fun X hX _ => absurd hX (h X)

end Corollaries_1
