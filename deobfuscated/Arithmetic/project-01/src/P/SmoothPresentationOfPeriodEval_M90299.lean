module
public import P.ProjectiveDifferentialForm_M39175
import P.SmoothHomogeneousPresentation_M58529
import P.MatrixFunctionBoundHolds_M63911
import P.AnalyticNumberFieldProperty_M50897
import P.AnalyticFinitenessPrinciple_M79849

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory Filter IntermediateFieldDifferential

private theorem smooth_presentation_of_period_eval {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
    {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F} (hτ : Siegel_1 τ)
    (hρ : period_evaluation_compatible L i τ M F ρ) : SmoothHomogeneousPresentation i τ ρ where
  cone := hρ
  differentiable c := differentiableOn_univ.mp (matrix_function_bound_holds g M τ hτ c).differentiableOn
  outside_exceptional_set Q hQ :=
    analytic_number_field_property matrix_function_bound_holds analytic_finiteness_principle g M τ hτ L i Q hQ

section

variable {g M : ℕ} {hM : 0 < M} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
  {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F}

private theorem eval_theta_coordinate_eq_ratio (hS : SmoothHomogeneousPresentation i τ ρ) (c : Der_100 g M) :
    ∀ᶠ z in complex_vector_filter g, evaluation_field_function i τ (evaluation_coordinate hM ρ c) z =
      the_102 M τ z c / the_102 M τ z (standard_derivation_conditions hM) := by
  by_cases h0 : ρ (X (standard_derivation_conditions hM)) = 0
  · have hlo_156 : ρ (1 : MvPolynomial (Der_100 g M) L) ≠ 0 := by simp
    have hr : ((evaluation_coordinate hM ρ c : evaluation_field hM ρ) : F) = ρ            0 / ρ 1 := by
      change ρ (X c) / ρ (X (standard_derivation_conditions hM)) = _
      rw [h0, div_zero, map_zero, zero_div]
    filter_upwards [evaluation_div hS hlo_156 hr] with z hz
    have hθ : the_102 M τ z (standard_derivation_conditions hM) = 0 := by
      simpa [complex_polynomial_evaluation, twisted_theta_evaluation] using complex_eval_zero_of_relation hS.cone               h0 z
    change complex_coordinate_function i τ ρ _ z = _
    rw [hz.2, hθ]
    simp [complex_polynomial_evaluation, twisted_theta_evaluation]
  · have hr : ((evaluation_coordinate hM ρ c : evaluation_field hM ρ) : F) =
        ρ (X c) / ρ (X (standard_derivation_conditions hM)) := rfl
    filter_upwards [evaluation_div hS h0 hr] with z hz
    change complex_coordinate_function i τ ρ _ z = _
    rw [hz.2]
    simp [complex_polynomial_evaluation, twisted_theta_evaluation]

private theorem evaluation_field_function_aeval (hS : SmoothHomogeneousPresentation i τ ρ) {ι : Type}
    (k : ι → evaluation_field hM ρ) (P : MvPolynomial ι L) :
    ∀ᶠ z in complex_vector_filter g,
      evaluation_field_function i τ (aeval k P) z = eval₂ i (fun j => evaluation_field_function i τ (k j) z) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [evaluation_extends_embedding (hM := hM) hS a] with z hz
    rw [aeval_C, hz, eval₂_C]
  | add p q hp hq =>
    filter_upwards [hp, hq, evaluation_field_function_add hS (aeval k p) (aeval k q)] with z h1 h2 h3
    rw [map_add, h3, h1, h2, eval₂_add]
  | mul_X p j hp =>
    filter_upwards [hp, evaluation_field_mul hS (aeval k p) (k j)] with z h1 h2
    rw [map_mul, aeval_X, h2, h1, eval₂_mul, eval₂_X]

end

public theorem twisted_period_evaluation_aeval : arithmetic_polynomial_system_condition_1 := by
  intro g M hM L _ _ i τ F _ _ ρ hτ hρ
  have hS := smooth_presentation_of_period_eval hτ hρ
  exact ⟨fun c => ae_of_eventually (eval_theta_coordinate_eq_ratio hS c),
    fun ι _ P k => ae_of_eventually (evaluation_field_function_aeval hS k P)⟩

end w_arith.AbelianHeights_1
