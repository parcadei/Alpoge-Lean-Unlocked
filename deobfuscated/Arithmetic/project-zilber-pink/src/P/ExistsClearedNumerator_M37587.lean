import Mathlib
import P.ProjCompSmulAdd_M24072

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

variable {g : ℕ}

private def exists_cleared_numerator (γ : upper_half_plane_relation g ℤ) (τ : WittCoordinateLift g) : WittCoordinateLift g :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂

private lemma sym_of_symmetric (τ : WittCoordinateLift g) (hτ : τ.IsSymm) : sym (scalar_tower_polynomial_comparison τ) = τ := by
  ext i j
  by_cases h : i ≤ j
  · simp [sym, scalar_tower_polynomial_comparison, h]
  · simp only [sym, scalar_tower_polynomial_comparison, of_apply]
    rw [dite_eq_right_of_eq_false (eq_false h)]
    exact (hτ.apply j i).symm

private lemma comparison_sym (v : invariant_forms_submodule g) : scalar_tower_polynomial_comparison (sym v) = v := by
  funext p
  simp [sym, scalar_tower_polynomial_comparison, p.2]

private lemma sym_is_symmetric_1 (v : invariant_forms_submodule g) : (sym v).IsSymm := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [sym, h.le, not_le.mpr h]
  · rfl
  · simp [sym, h.le, not_le.mpr h]

private lemma siegel_action_numerator_denominator (γ : GermExpressionBound g) (τ : WittCoordinateLift g) :
    integral_matrix_over_ring ℂ γ * fromRows τ (1 : WittCoordinateLift g) = fromRows (exists_cleared_numerator γ.1 τ) (den γ.1 τ) := by
  unfold integral_matrix_over_ring
  conv_lhs => rw [← fromBlocks_toBlocks (γ.1.map (Int.cast : ℤ → ℂ))]
  rw [fromBlocks_mul_fromRows]
  simp [den, exists_cleared_numerator]

private lemma complex_matrix_preserves_symplectic_form (γ : GermExpressionBound g) :
    (integral_matrix_over_ring ℂ γ)ᵀ * Matrix.J (Fin g) ℂ * integral_matrix_over_ring ℂ γ = Matrix.J (Fin g) ℂ := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_J] at h
  simpa [integral_matrix_over_ring] using h

private lemma transpose_from_rows_mul_symplectic (X N : WittCoordinateLift g) :
    (fromRows X N)ᵀ * Matrix.J (Fin g) ℂ * fromRows X N = Nᵀ * X - Xᵀ * N := by
  rw [transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [sub_eq_add_neg, add_comm]

private lemma den_transpose_mul_num (γ : GermExpressionBound g) (τ : WittCoordinateLift g) (hτ : τ.IsSymm) :
    (den γ.1 τ)ᵀ * exists_cleared_numerator γ.1 τ = (exists_cleared_numerator γ.1 τ)ᵀ * den γ.1 τ := by
  have e1 := transpose_from_rows_mul_symplectic (exists_cleared_numerator γ.1 τ) (den γ.1 τ)
  rw [← siegel_action_numerator_denominator, transpose_mul] at e1
  set P := fromRows τ (1 : WittCoordinateLift g)
  set G := integral_matrix_over_ring ℂ γ
  rw [← Matrix.mul_assoc (Pᵀ * Gᵀ * Matrix.J (Fin g) ℂ) G P, Matrix.mul_assoc Pᵀ Gᵀ,
    Matrix.mul_assoc Pᵀ (Gᵀ * Matrix.J (Fin g) ℂ) G, complex_matrix_preserves_symplectic_form, transpose_from_rows_mul_symplectic, hτ.eq] at e1
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, sub_self] at e1
  exact (sub_eq_zero.mp e1.symm)

private lemma is_symm_arithmetic_action (γ : GermExpressionBound g) (τ : WittCoordinateLift g) (hτ : τ.IsSymm) (hN : (den γ.1 τ).det ≠ 0) :
    (arithmeticAction_1 γ.1 τ).IsSymm := by
  have hu : IsUnit (den γ.1 τ).det := isUnit_iff_ne_zero.mpr hN
  have key := den_transpose_mul_num γ τ hτ
  change (exists_cleared_numerator γ.1 τ * (den γ.1 τ)⁻¹)ᵀ = exists_cleared_numerator γ.1 τ * (den γ.1 τ)⁻¹
  calc (exists_cleared_numerator γ.1 τ * (den γ.1 τ)⁻¹)ᵀ
      = ((den γ.1 τ)⁻¹)ᵀ * ((exists_cleared_numerator γ.1 τ)ᵀ * den γ.1 τ) * (den γ.1 τ)⁻¹ := by
        rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = (den γ.1 τ * (den γ.1 τ)⁻¹)ᵀ * exists_cleared_numerator γ.1 τ * (den γ.1 τ)⁻¹ := by
        rw [← key, transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = exists_cleared_numerator γ.1 τ * (den γ.1 τ)⁻¹ := by
        rw [mul_nonsing_inv _ hu, transpose_one, Matrix.one_mul]

private lemma symplectic_mul_period_matrix (γ : GermExpressionBound g) (τ : WittCoordinateLift g) (hN : (den γ.1 τ).det ≠ 0) :
    integral_matrix_over_ring ℂ γ * fromRows τ (1 : WittCoordinateLift g) = fromRows (arithmeticAction_1 γ.1 τ) (1 : WittCoordinateLift g) * den γ.1 τ := by
  rw [siegel_action_numerator_denominator, fromRows_mul, Matrix.one_mul]
  change _ = fromRows (exists_cleared_numerator γ.1 τ * (den γ.1 τ)⁻¹ * den γ.1 τ) _
  rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hN), Matrix.mul_one]

private lemma integral_matrix_mul (γ' γ : GermExpressionBound g) : integral_matrix_over_ring ℂ (γ' * γ) = integral_matrix_over_ring ℂ γ' * integral_matrix_over_ring ℂ γ :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private lemma action_block_composition (γ' γ : GermExpressionBound g) (τ : WittCoordinateLift g) (hN : (den γ.1 τ).det ≠ 0) :
    integral_matrix_over_ring ℂ (γ' * γ) * fromRows τ (1 : WittCoordinateLift g) =
      fromRows (exists_cleared_numerator γ'.1 (arithmeticAction_1 γ.1 τ) * den γ.1 τ) (den γ'.1 (arithmeticAction_1 γ.1 τ) * den γ.1 τ) := by
  rw [integral_matrix_mul, Matrix.mul_assoc, symplectic_mul_period_matrix γ τ hN, ← Matrix.mul_assoc,
    siegel_action_numerator_denominator, fromRows_mul]

private lemma matrix_analytic_on_sym (s : Set (invariant_forms_submodule g)) : matrix_analytic_on ℂ (fun w : invariant_forms_submodule g => sym w) s := by
  intro i j w _
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dite_eq_left_of_eq_true (eq_true h)]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : right_index_finset g => ℂ) ⟨(i, j), h⟩).analyticAt w
  · simp only [sym, of_apply, dite_eq_right_of_eq_false (eq_false h)]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : right_index_finset g => ℂ) ⟨(j, i), le_of_not_ge h⟩).analyticAt w

private lemma analytic_on_affine_symmetric_matrix (hU : dedekind_valuation_condition_1) (M K : WittCoordinateLift g) (s : Set (invariant_forms_submodule g)) :
    matrix_analytic_on ℂ (fun w : invariant_forms_submodule g => M * sym w + K) s := by
  have hM : matrix_analytic_on ℂ (fun _ : invariant_forms_submodule g => M) s := fun i j w _ => analyticAt_const
  have hp := ((hU ℂ (invariant_forms_submodule g) s).1 (Fin g) (Fin g) (Fin g) _ _ hM (matrix_analytic_on_sym s)).1
  intro i j w hw
  exact (hp i j w hw).add analyticAt_const

private lemma analytic_at_coordinate_action (hU : dedekind_valuation_condition_1) (γ : GermExpressionBound g) (v : invariant_forms_submodule g) (hN : (den γ.1 (sym v)).det ≠ 0) :
    AnalyticAt ℂ (act_on_analytic_coordinates γ) v := by
  have hX := analytic_on_affine_symmetric_matrix hU ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁)
    ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) {v}
  have hD := analytic_on_affine_symmetric_matrix hU ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁)
    ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₂) {v}
  have hI := ((hU ℂ (invariant_forms_submodule g) {v}).2.2 (Fin g) _ hD).2.2 (fun w hw => by
    rw [Set.mem_singleton_iff.mp hw]; exact hN)
  have hP := ((hU ℂ (invariant_forms_submodule g) {v}).1 (Fin g) (Fin g) (Fin g) _ _ hX hI).1
  exact analyticAt_pi_iff.mpr fun p => hP p.1.1 p.1.2 v rfl

theorem analytic_differentiation_holds : analytic_continuity_of_dedekind_valuation := by
  intro hU g v
  refine ⟨?_, fun γ hN => ?_⟩
  · have h1 : arithmeticAction_1 (1 : GermExpressionBound g).1 (sym v) = sym v := by
      have e : ((1 : GermExpressionBound g).1).map (Int.cast : ℤ → ℂ) = fromBlocks 1 0 0 1 := by
        rw [fromBlocks_one]
        exact Matrix.map_one _ Int.cast_zero Int.cast_one
      simp only [arithmeticAction_1, den]
      rw [e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂]
      simp
    simp only [act_on_analytic_coordinates, h1, comparison_sym]
  have hsym : sym (act_on_analytic_coordinates γ v) = arithmeticAction_1 γ.1 (sym v) :=
    sym_of_symmetric _ (is_symm_arithmetic_action γ _ (sym_is_symmetric_1 v) hN)
  refine ⟨analytic_at_coordinate_action hU γ v hN, hsym, ?_, fun γ' => ?_⟩
  · rw [hsym]
    exact symplectic_mul_period_matrix γ (sym v) hN
  · have e := action_block_composition γ' γ (sym v) hN
    rw [siegel_action_numerator_denominator] at e
    obtain ⟨e1, e2⟩ := fromRows_inj e
    refine ⟨by rw [hsym]; exact e2, ?_⟩
    show scalar_tower_polynomial_comparison _ = scalar_tower_polynomial_comparison (arithmeticAction_1 γ'.1 (sym (act_on_analytic_coordinates γ v)))
    rw [hsym]
    congr 1
    change exists_cleared_numerator (γ' * γ).1 (sym v) * (den (γ' * γ).1 (sym v))⁻¹ =
      exists_cleared_numerator γ'.1 (arithmeticAction_1 γ.1 (sym v)) * (den γ'.1 (arithmeticAction_1 γ.1 (sym v)))⁻¹
    rw [e1, e2, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (den γ.1 (sym v)),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN), Matrix.one_mul]

end SiegelGeometry.holds_for_admissible_forms
