import P.TangentMinorCrossIdentity_M26909
import P.ContDiffAtComplexLinearApply_M22425
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace ContinuousDerivatives_1
variable {n : ℕ}

theorem extended_imaginary_part_bound (A : E n →L[ℝ] E n) {g : transform_compatible n} (h : g.PosSemidef) : (pull A g).PosSemidef := by
  have e : (exists_section_derivative_matrix A)ᵀ = ((exists_section_derivative_matrix A).map (starRingEnd ℂ))ᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [pull, e]
  exact h.conjTranspose_mul_mul_same _

theorem pos_def_add_pos_smul {g g' : transform_compatible n} (h : g.PosSemidef) (h' : g'.PosDef) {ε : ℝ} (hε : 0 < ε) : (g + (ε : ℂ) • g').PosDef :=
  Matrix.PosDef.posSemidef_add h (h'.smul (by exact_mod_cast hε))

theorem polynomial_expression_bound_map_of_monomials {φ ψ : E n → ℂ} {y : E n} (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ y) (a : ℂ) (k : Fin n) :
    exists_simple_lie_algebra_realization k (fun z => φ z + a * ψ z) y = exists_simple_lie_algebra_realization k φ y + a * exists_simple_lie_algebra_realization k ψ y ∧
      dependent_pair_germ_bound k (fun z => φ z + a * ψ z) y = dependent_pair_germ_bound k φ y + a * dependent_pair_germ_bound k ψ y := by
  have e : fderiv ℝ (fun z => φ z + a * ψ z) y = fderiv ℝ φ y + a • fderiv ℝ ψ y :=
    (hφ.hasFDerivAt.add (hψ.hasFDerivAt.const_mul a)).fderiv
  simp only [exists_simple_lie_algebra_realization, dependent_pair_germ_bound, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  constructor <;> ring

theorem local_coordinates_add_smul {g g' : E n → transform_compatible n} {θ θ' : E n → Fin n → ℂ} {y : E n} (p : local_matrix_coordinate_condition g θ y) (p' : local_matrix_coordinate_condition g' θ' y) (a : ℂ) :
    local_matrix_coordinate_condition (fun z => g z + a • g' z) (fun z => θ z + a • θ' z) y := by
  filter_upwards [p, p'] with z q q'
  have d := fun j k => polynomial_expression_bound_map_of_monomials (((contDiffAt_pi.1 q.1) j).differentiableAt (by simp))
    (((contDiffAt_pi.1 q'.1) j).differentiableAt (by simp)) a k
  refine ⟨q.1.add (q'.1.const_smul a), fun j k => ⟨(d j k).1.trans ?_, (d j k).2.trans (Eq.trans ?_ (d k j).2.symm)⟩⟩
  · rw [(q.2 j k).1, (q'.2 j k).1]
    rfl
  · rw [(q.2 j k).2, (q'.2 j k).2]

theorem relation_extension_of_agreement {g g' : E n → transform_compatible n} {θ : E n → Fin n → ℂ} {y : E n} (p : local_matrix_coordinate_condition g θ y) (e : g =ᶠ[𝓝 y] g') :
    local_matrix_coordinate_condition g' θ y := by
  filter_upwards [p, e] with z q h
  rw [← h]
  exact q

theorem continuous_at_of_local_coordinates (L : AnalyticHypotheses) {g : E n → transform_compatible n} {θ : E n → Fin n → ℂ} {y : E n} (p : local_matrix_coordinate_condition g θ y) : ContinuousAt g y := by
  obtain ⟨m, ⟨G⟩⟩ := L.extend_with_witnesses n
  exact continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (((L.E8 n _ G).1 g θ y p).self_of_nhds.1 j k).continuousAt

variable {Z X : CompactChartedSpace n} {ψ : Z.M → X.M} {F : Z.M → ℂ} {c : AnalyticLocalSection n Z.M} {c' : AnalyticLocalSection n X.M} {z : Z.M}

theorem rep (C : DifferentialHypotheses) (hψ : DifferentialPointConfiguration ψ F) (h : Pair ψ c c' z) :
    pull (fderiv ℝ (exists_column_choice_for_det_product ψ c c') (c z)) (local_section_transform_3 X.g c' (exists_column_choice_for_det_product ψ c c' (c z))) =
      local_section_transform_3 (fun z => pull (map_prod_det ψ z) (X.g (ψ z))) c (c z) := by
  rw [nondegenerate_matrix_conditions.place_subalgebra_1 h.2.2.1, local_section_transform_3, local_section_transform_3, c.left_inv h.2.2.1, c'.left_inv h.2.2.2,
    ← (((C.period_function_space n).1 _ (nondegenerate_matrix_conditions.chart_operator_admissible C h.2.1 h.2.2.2)).2.2.2.2.2 _).1, ← (((C.period_function_space n).1 _ (nondegenerate_matrix_conditions.admissible_map_prod_det C hψ z)).2.2.2.2.2 _).1,
    nondegenerate_matrix_conditions.addition_formula_derivatives C hψ h]

theorem wedge_derivative_formula (C : DifferentialHypotheses) (P : local_matrix_coordinates_pullback) (hψ : DifferentialPointConfiguration ψ F) (hc : differentiable_chart_transitions c) (hz : z ∈ c.source) :
    ∃ θ, local_matrix_coordinate_condition (local_section_transform_3 (fun z => pull (map_prod_det ψ z) (X.g (ψ z))) c) θ (c z) := by
  obtain ⟨c', θ, h1, h2, h3⟩ := X.wedge_derivative_formula (ψ z)
  have h : Pair ψ c c' z := ⟨hc, h1, hz, h2⟩
  rw [← nondegenerate_matrix_conditions.place_subalgebra_1 (c := c) hz] at h3
  exact ⟨_, relation_extension_of_agreement (P n _ θ _ _ (nondegenerate_matrix_conditions.integral_of_derivation_valuation_bounds C hψ h) h3) (nondegenerate_matrix_conditions.eventually_eq_of_chart_comp hz ((nondegenerate_matrix_conditions.aeval_pi_1 hψ.1 h).mono fun _ q => rep C hψ q))⟩

end ContinuousDerivatives_1

theorem continuity_of_differential : DifferentialHypotheses → continuous_measure_hypothesis_1 → local_matrix_coordinates_pullback → continuous_real_det_ratio → analytic_comparison_condition := fun C _ P D n Z X ψ F hψ => by
  refine ⟨fun ε hε => ⟨fun z => ContinuousDerivatives_1.pos_def_add_pos_smul (ContinuousDerivatives_1.extended_imaginary_part_bound _ (X.pos _).posSemidef) (Z.pos z) hε, fun z => ?_⟩,
    D n Z (fun z => pull (map_prod_det ψ z) (X.g (ψ z))) fun z => ?_⟩
  · obtain ⟨c, θ, h1, h2, h3⟩ := Z.wedge_derivative_formula z
    obtain ⟨θ', h4⟩ := ContinuousDerivatives_1.wedge_derivative_formula C P hψ h1 h2
    exact ⟨c, _, h1, h2, ContinuousDerivatives_1.relation_extension_of_agreement (ContinuousDerivatives_1.local_coordinates_add_smul h4 h3 ε) (Eventually.of_forall fun y => (ContinuousMatrixMaps_2.submodule_limit_model_add _ _ _ c y).symm)⟩
  · obtain ⟨θ, h⟩ := ContinuousDerivatives_1.wedge_derivative_formula C P hψ (Z.integral_of_derivation_valuation_bounds z) (mem_chart_source _ z)
    exact ⟨_, Z.integral_of_derivation_valuation_bounds z, mem_chart_source _ z, ContinuousDerivatives_1.continuous_at_of_local_coordinates C.toAnalyticHypotheses h⟩

end ProjectiveVarieties_1.centralizes_rational_vector
