import P.WittFiltrationFinsetProd_M18473
noncomputable section
namespace w_arith.EffectiveForm_1
open scoped Classical

namespace FiniteSumEstimates
variable {P : Type} [Pol_100 P] {V : P → Type}

theorem rational_adjoint_span_congr {f g : ∀ π, supported_on (V π) → ℝ} (h : Mat_100 V f) (e : ∀ π τ, g π τ = f π τ) : Mat_100 V g := by
  have : g = f := funext fun π => funext fun τ => e π τ
  subst this
  exact h

theorem weighted_order_ideal_sum {α β : Type} (x : α ⊕ β) (h : ¬∃ a, x = .inl a) : ∃ b, x = .inr b := by
  cases x with
  | inl a => exact absurd ⟨a, rfl⟩ h
  | inr b => exact ⟨b, rfl⟩

theorem rational_adjoint_span_of_div {f a b : ∀ π, supported_on (V π) → ℝ} (h₁ : FiniteScaleParameters V a) (h₂ : FiniteScaleParameters V b) (hb : ∀ π τ, b π τ ≠ 0)
    (e : ∀ π τ, f π τ = a π τ / b π τ) : Mat_100 V f := by
  obtain ⟨I, S, hS, complex_linear_part_basis⟩ := h₁
  obtain ⟨J, T, hT, antilinear_part_eq⟩ := h₂
  refine ⟨I, J, S, T, hS, hT, fun π τ => ⟨fun h0 => hb π τ ?_, by rw [e, complex_linear_part_basis, antilinear_part_eq]⟩⟩
  rw [antilinear_part_eq, h0]
  simp

theorem ultrascale_estimate {f : ∀ π, supported_on (V π) → ℝ} (h : Mat_100 V f) : ∃ a b : ∀ π, supported_on (V π) → ℝ, FiniteScaleParameters V a ∧ FiniteScaleParameters V b ∧
    (∀ π τ, 0 < b π τ) ∧ ∀ π τ, f π τ = a π τ / b π τ := by
  obtain ⟨I, J, S, T, hS, hT, e⟩ := h
  refine ⟨fun π τ => ⨆ i, τ.v (S π τ i), fun π τ => ⨆ j, τ.v (T π τ j), ⟨I, S, hS, fun _ _ => rfl⟩,
    ⟨J, T, hT, fun _ _ => rfl⟩, fun π τ => ?_, fun π τ => (e π τ).2⟩
  have := hT.1.1 π
  exact row_sup_pos_of_det_ne_zero τ.v _ (e π τ).1

theorem rational_adjoint_span_nonneg {f : ∀ π, supported_on (V π) → ℝ} (h : Mat_100 V f) (π) (τ) : 0 ≤ f π τ := by
  obtain ⟨a, b, h₁, -, hb, e⟩ := ultrascale_estimate h
  rw [e]
  exact div_nonneg (h₁.nonneg_of_invariant_approximation π τ) (hb π τ).le

theorem rational_adjoint_span_comp (ha : PolynomialPullbackAxioms) {P' : Type} [Pol_100 P'] {ρ : P' → P} {f : ∀ π, supported_on (V π) → ℝ} (h : Mat_100 V f)
    (t : SublatticeShiftAndTailConditions ρ) : Mat_100 (fun π => V (ρ π)) fun π => f (ρ π) := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := ultrascale_estimate h
  exact rational_adjoint_span_of_div (FiniteScaleParameters.pull ha h₁ t) (FiniteScaleParameters.pull ha h₂ t) (fun π τ => (hb _ τ).ne') fun π τ => e _ τ

theorem rational_adjoint_span_mul (ha : PolynomialPullbackAxioms) {f g : ∀ π, supported_on (V π) → ℝ} (hf : Mat_100 V f) (hg : Mat_100 V g) :
    Mat_100 V fun π τ => f π τ * g π τ := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := ultrascale_estimate hf
  obtain ⟨c, d, h₃, h₄, hd, e'⟩ := ultrascale_estimate hg
  refine rational_adjoint_span_of_div (FiniteScaleParameters.mul ha h₁ h₃) (FiniteScaleParameters.mul ha h₂ h₄) (fun π τ => (mul_pos (hb π τ) (hd π τ)).ne') fun π τ => ?_
  rw [e, e', div_mul_div_comm]

theorem rational_adjoint_span_inv (ha : PolynomialPullbackAxioms) {f : ∀ π, supported_on (V π) → ℝ} (hf : Mat_100 V f) : Mat_100 V fun π τ => (f π τ)⁻¹ := by
  obtain ⟨I, J, S, T, hS, hT, e⟩ := hf
  have hA : FiniteScaleParameters V fun π τ => ⨆ i, τ.v (S π τ i) := ⟨I, S, hS, fun _ _ => rfl⟩
  have hB : FiniteScaleParameters V fun π τ => ⨆ j, τ.v (T π τ j) := ⟨J, T, hT, fun _ _ => rfl⟩
  refine rational_adjoint_span_of_div (FiniteScaleParameters.mul ha hB (FiniteScaleParameters.hypersurface_bound_of_jacobian ha (ha.ite hS ha.zero ha.one)))
    (FiniteScaleParameters.max ha hA (FiniteScaleParameters.hypersurface_bound_of_jacobian ha (ha.ite hS ha.one ha.zero))) (fun π τ => ?_) fun π τ => ?_
  · have := hS.1.1 π
    by_cases h0 : S π τ = 0
    · rw [if_pos h0, τ.v.map_one]
      exact (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
    · rw [if_neg h0, τ.v.map_zero]
      exact (lt_of_lt_of_le (row_sup_pos_of_det_ne_zero τ.v _ h0) (le_max_left _ _)).ne'
  · have := hS.1.1 π
    have := hT.1.1 π
    rw [(e π τ).2]
    by_cases h0 : S π τ = 0
    · simp [h0]
    · rw [if_neg h0, if_neg h0, τ.v.map_one, τ.v.map_zero, mul_one,
        max_eq_left (Real.iSup_nonneg fun _ => τ.v.nonneg _), inv_div]

theorem rational_adjoint_span_max (ha : PolynomialPullbackAxioms) {f g : ∀ π, supported_on (V π) → ℝ} (hf : Mat_100 V f) (hg : Mat_100 V g) :
    Mat_100 V fun π τ => max (f π τ) (g π τ) := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := ultrascale_estimate hf
  obtain ⟨c, d, h₃, h₄, hd, e'⟩ := ultrascale_estimate hg
  refine rational_adjoint_span_of_div (FiniteScaleParameters.max ha (FiniteScaleParameters.mul ha h₁ h₄) (FiniteScaleParameters.mul ha h₃ h₂)) (FiniteScaleParameters.mul ha h₂ h₄)
    (fun π τ => (mul_pos (hb π τ) (hd π τ)).ne') fun π τ => ?_
  rw [e, e', ← max_div_div_right (mul_pos (hb π τ) (hd π τ)).le, mul_div_mul_right _ _ (hd π τ).ne',
    mul_comm (b π τ) (d π τ), mul_div_mul_right _ _ (hb π τ).ne']

theorem rational_adjoint_span_prod (ha : PolynomialPullbackAxioms) {I : P → Type} {F : ∀ π, supported_on (V π) → I π → ℝ} (hI : subgroup_growth_condition I)
    (hF : Mat_100 (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) (s : ∀ π, Finset (I π)) :
    Mat_100 V fun π τ => ∏ i ∈ s π, F π τ i := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := ultrascale_estimate hF
  refine rational_adjoint_span_of_div (FiniteScaleParameters.witt_filtration_finset_prod ha (F := fun π τ i => a ⟨π, i⟩ τ) hI h₁ s)
    (FiniteScaleParameters.witt_filtration_finset_prod ha (F := fun π τ i => b ⟨π, i⟩ τ) hI h₂ s)
    (fun π τ => (Finset.prod_pos fun i _ => hb ⟨π, i⟩ τ).ne') fun π τ => ?_
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => e ⟨π, i⟩ τ

end FiniteSumEstimates
end w_arith.EffectiveForm_1
