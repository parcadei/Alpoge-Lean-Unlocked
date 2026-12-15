import P.IntegerWittFiltrationLeOfCongr_M35376
import P.MemIffSupportWeightLe_M28137

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

omit [Fintype ι] in
theorem coefficient_bound_mono_1 {T T' : Finset ι} (h : T ⊆ T') (l : ι) : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T l ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T' l := by
  unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [Fintype ι] [DecidableEq ι] in
theorem weight_filtration_submodule_mono_weights {dep : ι → ℕ} {y : WittCoordinateLift p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    weight_filtration_submodule dep K y ω θ ≤ weight_filtration_submodule dep K y ω' θ :=
  fun _ hQ => mem_weight_submodule_iff.2 fun a ha => lt_of_lt_of_le (mem_weight_submodule_iff.1 hQ a ha) (adjoint_bound_mono h a)

theorem witt_filtration_eq_of_mod_eq [CharP K p] {dep : ι → ℕ} {y y' : ι → ℤ} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) :
    weight_filtration_submodule dep K (integer_witt_lift p K y) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ = weight_filtration_submodule dep K (integer_witt_lift p K y') (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ := by
  refine weight_filtration_congr_1 fun l hl => witt_lift_truncate_congr ?_
  have hT : l ∈ T := by
    by_contra h'
    exact hl (by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, h'])
  exact h l hT
end

theorem polynomial_elimination_condition_holds_1 : integer_witt_filtration_le_of_congr := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [witt_filtration_eq_of_mod_eq h]
  exact weight_filtration_submodule_mono_weights (coefficient_bound_mono_1 hT)

end w_arith.ConstantTuple_1
