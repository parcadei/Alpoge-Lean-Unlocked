import P.DifferentiableGermTransfer_M68059
import P.PairedIntegralsCongr_M85402

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.MeasureChange
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {n : ℕ}

theorem real_jacobian_det_eq_complex_norm_sq (A : Space_1 n →L[ℂ] Space_1 n) :
    ENNReal.ofReal |(A.restrictScalars ℝ).det| = ‖A.det‖ₑ ^ 2 := by
  have h : (A.restrictScalars ℝ).det = ‖A.det‖ ^ 2 := by
    have h₁ := LinearMap.det_restrictScalars (R := ℝ) (f := (A : Space_1 n →ₗ[ℂ] Space_1 n))
    rw [Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq] at h₁
    exact h₁
  rw [h, abs_of_nonneg (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem complex_change_of_variables {T : Space_1 n → Space_1 n} {O : Set (Space_1 n)} (hO : IsOpen O) (hT : DifferentiableOn ℂ T O)
    (hi : InjOn T O) (G : Space_1 n → ℝ≥0∞) :
    MeasurableSet (T '' O) ∧ ∫⁻ η in T '' O, G η = ∫⁻ ξ in O, ‖(fderiv ℂ T ξ).det‖ₑ ^ 2 * G (T ξ) := by
  have hd : ∀ ξ ∈ O, HasFDerivWithinAt T ((fderiv ℂ T ξ).restrictScalars ℝ) O ξ := fun ξ hξ =>
    ((hT.differentiableAt (hO.mem_nhds hξ)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  refine ⟨measurable_image_of_fderivWithin hO.measurableSet hd hi, ?_⟩
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hO.measurableSet hd hi]
  simp only [real_jacobian_det_eq_complex_norm_sq]

theorem chart_section_integral_formula {X : Type} [TopologicalSpace X] {U V : BoundaryClosedFlags X n} {J : X → ℂ} (h : U.has_unit_multiplier V J)
    {O : Set (Space_1 n)} {σ : Space_1 n → X} (hσ : U.evaluation_chart_condition O σ) (hV : MapsTo σ O V.Ω) (hi : InjOn (V.p ∘ σ) O)
    {G : X → ℝ≥0∞} (hG : ∀ x ∉ σ '' O, G x = 0) : V.paired_integrals_eq_diagonal G = U.paired_integrals_eq_diagonal fun x => ‖J x‖ₑ ^ 2 * G x := by
  have hc : (mat_100 U V).evaluation_chart_condition O σ := ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨hV hξ, (hσ.2.2 ξ hξ).2⟩⟩
  have hT : DifferentiableOn ℂ (V.p ∘ σ) O := differentiableOn_pi.2 fun i => differentiable_chart_component h i O σ hc
  obtain ⟨hm, he⟩ := complex_change_of_variables hσ.1 hT hi fun η => G (σ (Function.invFunOn (V.p ∘ σ) O η))
  have hinv := hi.leftInvOn_invFunOn
  rw [lintegral_eq_section_lintegral (U := V) (σ := fun η => σ (Function.invFunOn (V.p ∘ σ) O η)) hm, he,
    lintegral_eq_section_lintegral hσ.1.measurableSet hσ.2.2]
  · refine setLIntegral_congr_fun hσ.1.measurableSet fun ξ hξ => ?_
    rw [hinv hξ, h.2.2.2.2.2.2 O σ hσ ξ hξ (hV hξ)]
  · intro x _ hx
    rw [hG x hx, mul_zero]
  · rintro _ ⟨ξ, hξ, rfl⟩
    rw [hinv hξ]
    exact ⟨hV hξ, rfl⟩
  · intro x _ hx
    refine hG x ?_
    rintro ⟨ξ, hξ, rfl⟩
    exact hx ⟨_, ⟨ξ, hξ, rfl⟩, by simp only; rw [hinv hξ]⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.MeasureChange
