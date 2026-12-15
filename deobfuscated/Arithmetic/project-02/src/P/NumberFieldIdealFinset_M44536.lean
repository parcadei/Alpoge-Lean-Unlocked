import P.ModelLiftingPrinciples_M28157
import P.UniformPolynomialBoundMono_M52352
import P.LogHeightIntLeLog_M64409
import P.MordellGrowthConditionHolds_M12030

open NumberField Module
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1
open V.EffectiveForm_1

theorem computable_number_field_bound_5 : sharp_mordell_bound_7 := by
  have good : Num_100 (mordell_bound_1 22) := by
    rw [mordell_bound_succ 21, mordell_bound_succ 20]
    exact Cone.prime_power_window_iterated_jump.jump_1.jump_1
  rw [sharp_mordell_bound_7, mordell_bound_succ 22]
  exact ⟨effective_form_bombieri_lang_height _ mordell_growth_condition_holds.1, fun _ _ three le =>
    PolynomialHeights_1.polynomial_bound_of_jump PolynomialHeights_1.polynomial_and_valuation_bounds.2.2.1 good mordell_growth_condition_holds.2 three le⟩

theorem number_field_polynomial_estimate_17 : number_field_polynomial_condition_25 := PolynomialHeights_1.number_field_polynomial_condition_of_bounds computable_number_field_bound_5.2

theorem effective_polynomial_mordell_bound (s δ : ℕ) (three : 3 ≤ δ) (le : δ ≤ s) :
    uniform_polynomial_estimate_3 δ (1 / (s + 1)) (Real.exp (mordell_bound_1 23 s)) :=
  polynomial_estimate_of_exponential_bound three (by omega) (by positivity) (computable_number_field_bound_5.2 s δ three le)

theorem number_field_ideal_finset : iterated_derivative_bounds_outside_finite_set := PolynomialHeights_1.polynomial_and_valuation_bounds.2.2.2.2

theorem height_le_bad_place_weight (s g : ℕ) (pos : 0 < g) (le : g ≤ s) (F : Type) [Field F] [NumberField F] (hF : finrank ℚ F ≤ s)
    (A : Subalgebra F F⸨X⸩) (hA : laurent_genus_condition g A) : HeightLe_1 g A ((1 + 1 / (s + 1)) *
      (finite_place_set_weight {w : FinitePlace F | ¬ GoodReduction_1 g A w.1} + Real.log |(discr F : ℝ)|) + mordell_bound_1 22 s) := by
  have fin := number_field_ideal_finset F g A pos hA
  have h := mordell_growth_condition_holds.2 s g pos le F hF A fin.toFinset hA fun w hw =>
    not_not.1 fun reduction_of_canonical_height_hypotheses => hw (fin.mem_toFinset.2 reduction_of_canonical_height_hypotheses)
  rwa [fin.coe_toFinset] at h

end w_arith.PolynomialLinearAlgebra_1
