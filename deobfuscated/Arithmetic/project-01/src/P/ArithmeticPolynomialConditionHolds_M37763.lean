import P.WeightFiltrationSubmoduleInclusion_M42997

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace weight_filtration_submodule_inclusion

variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem coefficient_bound_mono_1 {T T' : Finset ι} (h : T ⊆ T') (l : ι) : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T l ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T' l := by
  unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
theorem weight_filtration_submodule_mono_weights {dep : ι → ℕ} {y : WittCoordinateLift p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    weight_filtration_submodule dep K y ω θ ≤ weight_filtration_submodule dep K y ω' θ :=
  fun _ hQ => mem_weight_submodule_iff.2 fun a ha => lt_of_lt_of_le (mem_weight_submodule_iff.1 hQ a ha) (adjoint_bound_mono h a)

theorem weight_filtration_eq [Fintype ι] {dep : ι → ℕ} {y y' : WittCoordinateLift p ι K} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) :
    weight_filtration_submodule dep K y (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ = weight_filtration_submodule dep K y' (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ := by
  refine weight_filtration_congr_1 fun l hl => MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun i hi => h l ?_ i hi
  by_contra h'
  exact hl (by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, h'])

end weight_filtration_submodule_inclusion

open weight_filtration_submodule_inclusion in
theorem arithmetic_polynomial_condition_holds_10 : weight_filtration_submodule_inclusion := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [weight_filtration_eq h]
  exact weight_filtration_submodule_mono_weights (coefficient_bound_mono_1 hT)

end w_arith.AllDegreesForm_1.DifferentialHypotheses
