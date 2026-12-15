import P.MeromorphicDomainMono_M42399
import P.LogWeightNonnegOfBoundedSum_M27591

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.PolynomialMeasure_8
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} {C : BoundaryClosedFlags X 1} {φ ψ : X → ℝ} {δ δ' : ℝ}

theorem log_potential_error_bound (hΔ : C.Δ ≠ 0) : C.boundary_control φ δ ↔ ∃ (a : ℂ →₀ ℝ) (c : ℝ) (T : Set ℂ), T.Finite ∧ ∀ z ∉ T,
    |∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (fun _ => z), φ x - (a.sum fun β r => r * Real.log (‖z - β‖ ^ 2)) -
      δ * Real.log (1 + ‖z‖ ^ 2)| ≤ c := by
  constructor
  · rintro ⟨a, c, h⟩
    refine ⟨a, c, _, (directional_order_condition.finite_univariate_zero_set hΔ).union a.support.finite_toSet, fun z hz => ?_⟩
    have h' := h (fun _ => z) (fun h₀ => hz (Or.inl h₀)) fun h₀ => hz (Or.inr h₀)
    rwa [directional_order_condition.radical_certificate_eq_norm_sq] at h'
  · rintro ⟨a, c, T, hT, h⟩
    obtain ⟨c', hc'⟩ := (hT.image fun z => |∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (fun _ => z), φ x -
      (a.sum fun β r => r * Real.log (‖z - β‖ ^ 2)) - δ * Real.log (1 + ‖z‖ ^ 2)|).bddAbove
    refine ⟨a, max c c', fun s _ _ => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ z : ℂ, s = fun _ => z := ⟨s 0, (directional_order_condition.constant_fin_one_eq_self s).symm⟩
    rw [directional_order_condition.radical_certificate_eq_norm_sq]
    by_cases hz : z ∈ T
    · exact le_max_of_le_right (hc' (mem_image_of_mem _ hz))
    · exact le_max_of_le_left (h z hz)

theorem le_of_fiber_sum_bound (hΔ : C.Δ ≠ 0) (hφ : C.boundary_control φ δ) (hψ : C.boundary_control ψ δ') {T : Set ℂ} (hT : T.Finite)
    {c : ℝ} (h : ∀ z ∉ T, ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (fun _ => z), φ x ≤ ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (fun _ => z), ψ x + c) : δ ≤ δ' := by
  obtain ⟨a, c₁, T₁, hT₁, h₁⟩ := (log_potential_error_bound hΔ).1 hφ
  obtain ⟨a', c₂, T₂, hT₂, h₂⟩ := (log_potential_error_bound hΔ).1 hψ
  refine sub_nonpos.1 (log_growth_exponent_nonpos (a - a') (δ - δ') (c₁ + c₂ + c) ((hT.union hT₁).union hT₂) fun z hz => ?_)
  simp only [mem_union, not_or] at hz
  rw [Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _]
  linarith [h z hz.1.1, (abs_le.1 (h₁ z hz.1.2)).1, (abs_le.1 (h₂ z hz.2)).2]

theorem curve_cover_derivation_estimate (hΔ : C.Δ ≠ 0) (h : C.boundary_control φ δ) : C.residue_degree_eq_finrank_of_surjective φ = δ := by
  have h_loc_4613 : {δ' | C.boundary_control φ δ'} = {δ} := eq_singleton_iff_unique_mem.2 ⟨h, fun δ' h' => le_antisymm
    (le_of_fiber_sum_bound hΔ h' h finite_empty (c := 0) fun _ _ => (add_zero _).ge)
    (le_of_fiber_sum_bound hΔ h h' finite_empty (c := 0) fun _ _ => (add_zero _).ge)⟩
  rw [BoundaryClosedFlags.residue_degree_eq_finrank_of_surjective, h_loc_4613, csSup_singleton]

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.PolynomialMeasure_8
