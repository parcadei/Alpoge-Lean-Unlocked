import Mathlib
import P.AdjointGeneratingTriple_M64212

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

private lemma mul_from_rows_zero_one {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    M * fromRows (0 : Matrix n n ℂ) (1 : Matrix n n ℂ) = fromRows M.toBlocks₁₂ M.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [fromBlocks_mul_fromRows]
  simp

private lemma directional_derivative_sym_zero {g : ℕ} {d : Type} [Fintype d] {σ : (d → ℂ) → invariant_forms_submodule g} {w z : d → ℂ}
    (hσ : AnalyticAt ℂ σ w) (hz : fderiv ℂ σ w z = 0) :
    matrix_directional_derivative ℂ (fun y => sym (σ y)) w z = 0 := by
  have hcomp : ∀ p : right_index_finset g, fderiv ℂ (fun y => σ y p) w z = 0 := by
    intro p
    have hp := (hasFDerivAt_pi'.1 hσ.differentiableAt.hasFDerivAt) p
    rw [hp.fderiv]
    simp [hz]
  ext i j
  by_cases h : i ≤ j
  · simpa [matrix_directional_derivative, sym, h] using hcomp ⟨(i, j), h⟩
  · simpa [matrix_directional_derivative, sym, h] using hcomp ⟨(j, i), le_of_not_ge h⟩

theorem analytic_map_continuous_1 : local_analyticity_condition := by
  intro hU g d _ exists_congruent_lift_of_small_coordinates σ w z hgm hσ hB dif_105 hz
  set G := exists_congruent_lift_of_small_coordinates w with hG
  set S := sym (σ w) with hS
  set bounded_relation_complexity_comp := matrix_directional_derivative ℂ exists_congruent_lift_of_small_coordinates w z with h_le_3399
  have hB0 : G.toBlocks₁₂ = S * G.toBlocks₂₂ := hB.self_of_nhds
  have h_loc_19152 : matrix_analytic_on ℂ (fun y => sym (σ y)) {w} := by
    intro i j x hx
    rw [Set.mem_singleton_iff.1 hx]
    have hp : ∀ p : right_index_finset g, AnalyticAt ℂ (fun y => σ y p) w := analyticAt_pi_iff.1 hσ
    by_cases h : i ≤ j
    · simpa [sym, h] using hp ⟨(i, j), h⟩
    · simpa [sym, h] using hp ⟨(j, i), le_of_not_ge h⟩
  have h_loc_17581 : matrix_analytic_on ℂ (fun y => (exists_congruent_lift_of_small_coordinates y).toBlocks₂₂) {w} := fun i j => hgm (Sum.inr i) (Sum.inr j)
  have height_bound_prod := ((hU ℂ (d → ℂ) {w}).1 (Fin g) (Fin g) (Fin g) _ _ h_loc_19152 h_loc_17581).2 w rfl z
  have h_loc_15222 : bounded_relation_complexity_comp.toBlocks₁₂ = S * bounded_relation_complexity_comp.toBlocks₂₂ := by
    have h_loc_24305 : matrix_directional_derivative ℂ (fun y => (exists_congruent_lift_of_small_coordinates y).toBlocks₁₂) w z =
        matrix_directional_derivative ℂ (fun y => sym (σ y) * (exists_congruent_lift_of_small_coordinates y).toBlocks₂₂) w z := by
      ext i j
      simp only [matrix_directional_derivative, of_apply]
      rw [Filter.EventuallyEq.fderiv_eq (hB.mono fun y hy => congrFun (congrFun hy i) j)]
    rw [height_bound_prod, directional_derivative_sym_zero hσ hz, Matrix.zero_mul, zero_add] at h_loc_24305
    have h12 : bounded_relation_complexity_comp.toBlocks₁₂ = matrix_directional_derivative ℂ (fun y => (exists_congruent_lift_of_small_coordinates y).toBlocks₁₂) w z := by ext i j; rfl
    have h_loc_5346 : bounded_relation_complexity_comp.toBlocks₂₂ = matrix_directional_derivative ℂ (fun y => (exists_congruent_lift_of_small_coordinates y).toBlocks₂₂) w z := by ext i j; rfl
    rw [h12, h_loc_5346, h_loc_24305]
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.2 dif_105
  have hcol : G⁻¹ * fromRows S (1 : WittCoordinateLift g) * G.toBlocks₂₂ = fromRows (0 : WittCoordinateLift g) (1 : WittCoordinateLift g) := by
    have height_bihomogeneous_le : fromRows S (1 : WittCoordinateLift g) * G.toBlocks₂₂ = G * fromRows (0 : WittCoordinateLift g) (1 : WittCoordinateLift g) := by
      rw [mul_from_rows_zero_one, fromRows_mul, one_mul, hB0]
    rw [Matrix.mul_assoc, height_bihomogeneous_le, ← Matrix.mul_assoc, nonsing_inv_mul _ hunit, Matrix.one_mul]
  have hleft : (fromCols (0 : WittCoordinateLift g) (1 : WittCoordinateLift g) * G⁻¹ * fromRows S (1 : WittCoordinateLift g)) * G.toBlocks₂₂ = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹, hcol, fromCols_mul_fromRows]
    simp
  have hright : G.toBlocks₂₂ * (fromCols (0 : WittCoordinateLift g) (1 : WittCoordinateLift g) * G⁻¹ * fromRows S (1 : WittCoordinateLift g)) = 1 :=
    mul_eq_one_comm.1 hleft
  have h_loc_5765 : ev S (bounded_relation_complexity_comp * G⁻¹) * G.toBlocks₂₂ = 0 := by
    simp only [ev]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹, hcol,
      mul_from_rows_zero_one, fromCols_mul_fromRows, h_loc_15222]
    simp
  calc ev S (bounded_relation_complexity_comp * G⁻¹) = ev S (bounded_relation_complexity_comp * G⁻¹) * (G.toBlocks₂₂ *
        (fromCols (0 : WittCoordinateLift g) (1 : WittCoordinateLift g) * G⁻¹ * fromRows S (1 : WittCoordinateLift g))) := by rw [hright, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, h_loc_5765, Matrix.zero_mul]

end SiegelGeometry.holds_for_admissible_forms
