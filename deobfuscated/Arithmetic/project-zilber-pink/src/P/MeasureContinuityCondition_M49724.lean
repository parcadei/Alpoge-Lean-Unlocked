import Mathlib
import P.ExistsFixedTripotentOfIdempotent_M34023

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2.C

open MvPolynomial
open differentiable_map_condition_3 (total_degree_aeval_le_sq)

noncomputable section

def measure_continuity_condition_5 : Prop :=
  ∀ (n : ℕ) (com_109 : IntermediateField ℚ ℂ), (∀ z : ℂ, IsAlgebraic com_109 z → z ∈ com_109) → ∀ ξ : Fin n → ℂ,
    (Ideal.map (MvPolynomial.map (algebraMap com_109 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) com_109 →ₐ[com_109] ℂ))).IsPrime ∧
    AnalyticFieldExtensions_1.polynomial_ideal_complexity (Ideal.map (MvPolynomial.map (algebraMap com_109 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) com_109 →ₐ[com_109] ℂ))) = total_degree_aeval_le_sq com_109 ξ

end

end AnalyticFieldExtensions_2.C
