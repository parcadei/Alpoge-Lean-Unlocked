import P.ExistsAbsoluteValueExtension_M78941

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.ContinuousMeasureMaps_2
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {Y Z : BoundaryClosedFlags X n} {J f : X → ℂ} {φ : X → ℝ}

theorem DenseFlagRestriction.integral_derivation_coordinates (sh : extend_family_off_zero_locus) (rem : meromorphic_extension_condition_2) (h : DenseFlagRestriction Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Z.derivation_coordinate_valuation φ) : ∃ g ∈ Y.derivation_coordinate_valuation φ, EqOn g f Z.Ω := by
  obtain ⟨hf₁, -, C, hC⟩ := hf
  obtain ⟨G, hG, hG₀, hGf⟩ := h.exists_differentiable_germ_extension sh rem hf₁ hφ hC
  refine ⟨G, ⟨hG, hG₀, C, fun x hx => ?_⟩, hGf⟩
  have c₁ : ContinuousOn (fun y => ‖G y‖ ^ 2) Y.Ω := ((sh n X Y h.left).2.2.2.2.2.1 G hG).norm.pow 2
  have c₂ : ContinuousOn (fun y => C * Real.exp (φ y)) Y.Ω := continuousOn_const.mul hφ.rexp
  exact ContinuousWithinAt.closure_le (h.dense hx) ((c₁ x hx).mono h.prime_power_window_of_initial_subset) ((c₂ x hx).mono h.prime_power_window_of_initial_subset)
    fun y hy => by rw [hGf hy]; exact hC y hy

theorem DenseFlagRestriction.coordinate_space_dimension_eq (sh : extend_family_off_zero_locus) (map_tensor_action_1 : meromorphic_differential_condition_1) (rem : meromorphic_extension_condition_2) (h : DenseFlagRestriction Y Z J)
    (hφ : ContinuousOn φ Y.Ω) : dim (Z.derivation_coordinate_valuation φ) = dim (Y.derivation_coordinate_valuation φ) := by
  have on : ∀ g : X → ℂ, EqOn g (g * Z.Ω.indicator 1) Z.Ω := fun g x hx => by simp [hx]
  have off : ∀ g : X → ℂ, ∀ x ∉ Z.Ω, (g * Z.Ω.indicator 1 : X → ℂ) x = 0 := fun g x hx => by simp [hx]
  refine span_closed_function_comparison (Z.Ω.indicator 1) ((map_tensor_action_1 n X Y h.left).2.2.1 φ) (Subset.antisymm ?_ fun f hf => ?_) ?_
  · rintro _ ⟨g, ⟨hg, -, C, hC⟩, rfl⟩
    exact ⟨differentiable_point_germ_congr_2 (h.integral_of_derivation_valuation_bounds hg) (on g), off g, C, fun x hx => by simpa [hx] using hC x (h.prime_power_window_of_initial_subset hx)⟩
  · obtain ⟨g, hg, e⟩ := h.integral_derivation_coordinates sh rem hφ hf
    refine ⟨g, hg, funext fun x => ?_⟩
    by_cases hx : x ∈ Z.Ω
    · exact (on g hx).symm.trans (e hx)
    · exact (off g x hx).trans (hf.2.1 x hx).symm
  · exact fun g hg e => h.integral_frame_root_estimate sh hg.1 hg.2.1 fun x hx => (on g hx).trans (congrFun e x)

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.ContinuousMeasureMaps_2
