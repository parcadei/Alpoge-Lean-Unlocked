import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace measure_integrability_1

open MeasureTheory Set Filter Topology
open Hyperbolic_1 (Space_1)
open scoped ContDiff

theorem local_sq_error_cutoff_estimate (arithmetic_analytic_parametrization_base_change : AnalyticLevelHypotheses) (tendsto_coeff_sum_smul : integrable_derivation_defect_integral_nonpos) {n : ℕ} {Y : Type} [MeasurableSpace Y]
    [TopologicalSpace Y] (C : AuxiliaryPolynomialBounds Y n) (φ : Y → ℝ) (t : Space_1 n → ℝ) (α : Y → Space_1 n)
    (b : Y → ℂ) (O : Set (Space_1 n)) (hC : C.Num_100) (hφ : C.Smooth_1 φ) (hO : IsOpen O)
    (h_loc_24491 : Convex ℝ O) (h_mem_1786 : O ⊆ C.base) (ht : preserves_valuation_coloring O t) (hα : MemLp α 2 C.μ)
    (hb : MemLp b 2 C.μ) (nonvanishing_on_closed_ball_of_frequently : C.Closed_1 α)
    (height_ratio_le : C.complex_coordinate_condition_2 (fun x => Real.exp (-φ x) • α x) b) :
    Integrable (fun x => local_derivation_defect t (φ ∘ C.sec x) (C.p x) (α x) (b x)) C.μ ∧
      ∫ x, local_derivation_defect t (φ ∘ C.sec x) (C.p x) (α x) (b x) ∂C.μ ≤ 0 := by
  have := hC.borel
  have hG := arithmetic_analytic_parametrization_base_change.germ n Y C hC
  have hM := arithmetic_analytic_parametrization_base_change.mass n Y C hC
  set G : Y → ℝ := fun x => local_derivation_defect t (φ ∘ C.sec x) (C.p x) (α x) (b x) with h_loc_7129
  obtain ⟨d, σ, hsplit⟩ := hC.split O hO h_loc_24491 h_mem_1786
  have h_exists_69 : ∀ j, Integrable G (C.μ.restrict (σ j '' O)) ∧
      ∫ x in σ j '' O, G x ∂C.μ ≤ 0 := by
    intro j
    have hS : C.evaluation_chart_condition O (σ j) := hsplit.1 j
    have heq : EqOn (fun ξ => local_derivation_defect t (φ ∘ σ j) ξ (α (σ j ξ)) (b (σ j ξ)))
        (fun ξ => G (σ j ξ)) O := by
      intro ξ hξ
      simp only [h_loc_7129]
      rw [hS.2.2.2 ξ hξ]
      exact ((arithmetic_analytic_parametrization_base_change.second.real_function_family_condition n t t _ _ ξ _ _).1 EventuallyEq.rfl
        (((hG.analytic_family_specialization_1 O (σ j) hS).2 ξ hξ).fun_comp φ)).symm
    have h_loc_13001 : ContDiffOn ℝ ∞ (φ ∘ σ j) O := (hG.smooth ℝ φ hφ).2 O (σ j) hS
    have h_loc_1049 : MemLp (α ∘ σ j) 2 (volume.restrict O) :=
      ((hM.analytic_family_specialization_1 (Space_1 n) O (σ j) α hS).2 2).1 (hα.restrict _)
    have h_le_3715 : MemLp (b ∘ σ j) 2 (volume.restrict O) :=
      ((hM.analytic_family_specialization_1 ℂ O (σ j) b hS).2 2).1 (hb.restrict _)
    obtain ⟨hint, hle⟩ := tendsto_coeff_sum_smul n O (φ ∘ σ j) t (α ∘ σ j) (b ∘ σ j) hO h_loc_13001 ht h_loc_1049 h_le_3715
      (nonvanishing_on_closed_ball_of_frequently O (σ j) hS) (height_ratio_le O (σ j) hS)
    have hint' : IntegrableOn (fun ξ => G (σ j ξ)) O := hint.congr_fun heq hO.measurableSet
    refine ⟨?_, ?_⟩
    · rw [← memLp_one_iff_integrable, (hM.analytic_family_specialization_1 ℝ O (σ j) G hS).2 1, memLp_one_iff_integrable]
      exact hint'
    · rw [(hM.analytic_family_specialization_1 ℝ O (σ j) G hS).1, ← setIntegral_congr_fun hO.measurableSet heq]
      exact hle
  have house_zero_2 : ∀ x, x ∉ C.p ⁻¹' O → G x = 0 := fun x hx =>
    (arithmetic_analytic_parametrization_base_change.second.real_function_family_condition n t t _ (φ ∘ C.sec x) (C.p x) (α x) (b x)).2
      (fun h => hx (ht.2.2.1 h))
  have h_loc_8297 := hM.split O d σ hO hsplit
  have h_integrable_10 : IntegrableOn G (C.p ⁻¹' O) C.μ := by
    rw [IntegrableOn, h_loc_8297, integrable_finsetSum_measure]
    exact fun j _ => (h_exists_69 j).1
  have hsupp : Function.support G ⊆ C.p ⁻¹' O := fun x hx => by
    by_contra h
    exact hx (house_zero_2 x h)
  refine ⟨(integrableOn_iff_integrable_of_support_subset hsupp).1 h_integrable_10, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero house_zero_2, h_loc_8297,
    integral_finsetSum_measure fun j _ => (h_exists_69 j).1]
  exact Finset.sum_nonpos fun j _ => (h_exists_69 j).2

end measure_integrability_1

theorem measure_integrability_1 : core_approximation := by
  intro arithmetic_analytic_parametrization_base_change part tendsto_coeff_sum_smul n Y _ _ C φ τ α b hC hφ hτ hα hb nonvanishing_on_closed_ball_of_frequently height_ratio_le
  obtain ⟨k, O, t, hO, rfl⟩ := part n C.base τ hC.isOpen hτ
  have hp := fun i => w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis.measure_integrability_1.local_sq_error_cutoff_estimate arithmetic_analytic_parametrization_base_change tendsto_coeff_sum_smul C φ (t i) α b (O i) hC
    hφ (hO i).1 (hO i).2.1 (hO i).2.2.1 (hO i).2.2.2 hα hb nonvanishing_on_closed_ball_of_frequently height_ratio_le
  have hsum : (fun x => local_derivation_defect (∑ i, t i) (φ ∘ C.sec x) (C.p x) (α x) (b x)) =
      fun x => ∑ i, local_derivation_defect (t i) (φ ∘ C.sec x) (C.p x) (α x) (b x) := by
    funext x
    exact arithmetic_analytic_parametrization_base_change.second.local_derivation_defect_sum n k t _ _ _ _ fun i =>
      ((hO i).2.2.2.1.contDiffAt).of_le (by simp)
  rw [hsum]
  refine ⟨MeasureTheory.integrable_finsetSum _ fun i _ => (hp i).1, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ fun i _ => (hp i).1]
  exact Finset.sum_nonpos fun i _ => (hp i).2

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
