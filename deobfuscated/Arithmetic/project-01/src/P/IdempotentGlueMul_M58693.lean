import P.DistLeOfRareResidueError_M96084
import P.FiniteTypeOfOpenFiberPoint_M20817
import P.ComplexSymplecticMatrixConditionHolds_M32865
import P.PolynomialDegreeConditionHolds_M83496
import P.ConjTransposeIntCast_M48087
import P.ExistsUniformNormImaginaryBounds_M12866

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.N
open w_arith.AbelianHeights_1 Matrix Complex

variable {g : ℕ}

theorem idempotent_glue_mul {ν : Matrix (Fin g) (Fin g) ℝ} (d : Fin g → ℝ) (h1 : ∀ i, ν i i = 1) (h2 : ∀ i j, j < i → ν i j = 0)
    {i : Fin g} (hi : (i : ℕ) = 0) : (νᵀ * diagonal d * ν) i i = d i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [h1]
  · intro k _ hk
    rw [h2 k i (Fin.lt_def.2 (by have := Fin.val_ne_of_ne hk; omega)), mul_zero]
  · simp

theorem exists_subset_shift_of_norm_le (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) : ∃ γ ∈ symplecticGroup (Fin g) ℤ,
    ∀ τ : WittCoordinateLift g, siegel_transform γ τ = τ + B.map (Int.cast : ℤ → ℂ) := by
  refine ⟨fromBlocks 1 B 0 1, ?_, fun τ => ?_⟩
  · rw [SymplecticGroup.mem_iff, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, hB.eq]
    simp
  · simp [siegel_transform, siegel_matrix_transform, period_matrix_action]

theorem exists_reduced_representative (τ : WittCoordinateLift g) (hτ : τ ∈ exi_130 g) : ∃ γ : GermExpressionBound g, admissible_witt_coordinate (arithmeticAction_1 γ.1 τ) := by
  have hA := matrix_group_condition_holds g
  obtain ⟨γ₀, m₀, hmax⟩ := complex_matrix_property_1 g τ hτ
  have s₀ := (hA γ₀ m₀ τ hτ).2.1
  obtain ⟨U, hU, ν, d, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound, h_loc_22924, h_loc_21479⟩ := FiniteMatrixOperators.DisjointConjugateSupports.exists_reduced_triangular_decomposition_1 g _ s₀.2
  obtain ⟨γ₁, m₁, e₁⟩ := FiniteMatrixOperators.DisjointConjugateSupports.admissible_residue_holds g U hU
  have m₁' := mul_mem m₁ m₀
  have s₁ := (hA _ m₁' τ hτ).2.1
  obtain ⟨γ₂, m₂, e₂⟩ := exists_subset_shift_of_norm_le (Matrix.of fun i j => -round (siegel_transform (γ₁ * γ₀) τ i j).re)
    (Matrix.IsSymm.ext fun i j => by simp only [Matrix.of_apply, s₁.1.apply i j])
  have m₂' := mul_mem m₂ m₁'
  have s₂ := (hA _ m₂' τ hτ).2.1
  have f₂ := ((hA _ m₁' τ hτ).2.2 γ₂ m₂).trans (e₂ _)
  have i₂ : (siegel_transform (γ₂ * (γ₁ * γ₀)) τ).map im = FiniteMatrixOperators.DisjointConjugateSupports.congr U ((siegel_transform γ₀ τ).map im) := by
    have f₁ : siegel_transform (γ₁ * γ₀) τ = _ := ((hA _ m₀ τ hτ).2.2 γ₁ m₁).trans (e₁ _)
    ext i j
    rw [f₂, Matrix.map_apply, Matrix.add_apply, add_im, Matrix.map_apply, intCast_im, add_zero, f₁]
    simp [FiniteMatrixOperators.DisjointConjugateSupports.congr, Matrix.mul_apply, im_sum]
  have r₂ : ∀ i j, |(siegel_transform (γ₂ * (γ₁ * γ₀)) τ i j).re| ≤ 1 / 2 := fun i j => by
    rw [f₂, Matrix.add_apply, add_re, Matrix.map_apply, intCast_re, Matrix.of_apply, Int.cast_neg, ← sub_eq_add_neg]
    exact abs_sub_round _
  refine ⟨⟨_, m₂'⟩, s₂, r₂, ν, d, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound, h_loc_22924, fun i hi => ?_, i₂.trans h_loc_21479⟩
  obtain ⟨g, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by have := i.2; omega⟩
  obtain rfl : i = 0 := Fin.ext hi
  obtain ⟨γ₃, m₃, e₃⟩ := FiniteMatrixOperators.DisjointConjugateSupports.complex_symplectic_matrix_condition_holds g
  have h1 := siegel_transform_im_det m₃ s₂
  rw [show (siegel_transform_2 γ₃ (siegel_transform (γ₂ * (γ₁ * γ₀)) τ)).det = _ from (e₃ _).1] at h1
  have h2 := hmax _ (mul_mem m₃ m₂')
  rw [(hA _ m₂' τ hτ).2.2 γ₃ m₃] at h2
  have h3 : ((siegel_transform (γ₂ * (γ₁ * γ₀)) τ).map im).det = ((siegel_transform γ₀ τ).map im).det := by
    have hd : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) := (Int.cast_det U).symm
    have hu : (U.det : ℝ) * U.det = 1 := by exact_mod_cast Int.isUnit_mul_self hU
    rw [i₂, FiniteMatrixOperators.DisjointConjugateSupports.congr, det_mul, det_mul, det_transpose, hd, mul_right_comm, hu, one_mul]
  have h4 := s₂.2.det_pos
  have h5 : d 0 = (siegel_transform (γ₂ * (γ₁ * γ₀)) τ 0 0).im :=
    (idempotent_glue_mul d derivation_coordinate_eq_sum deriv_eq_sub_base_value rfl).symm.trans (congrFun (congrFun (i₂.trans h_loc_21479) 0) 0).symm
  have abv_100 := abs_le.1 (r₂ 0 0)
  have h7 := coordinate_ratio_bound 0
  rw [← h3] at h2
  change ((symplectic_block_factor γ₃ _).map im).det ≤ _ at h2
  rw [Complex.sq_norm, normSq_apply, ← h5] at h1
  generalize (siegel_transform (γ₂ * (γ₁ * γ₀)) τ 0 0).re = x at h1 abv_100
  have h_loc_9582 : 1 ≤ x * x + d 0 * d 0 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right h2 (add_nonneg (mul_self_nonneg x) (mul_self_nonneg (d 0)))
    nlinarith
  nlinarith

theorem reduced_of_matrix_condition {τ : WittCoordinateLift g} (h : admissible_witt_coordinate τ) : Med_100 (1 / dist_le_of_rare_residue_error g) τ := by
  obtain ⟨hs, hr, ν, d, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound, h_loc_22924, eventually_eq_of_equal_invariants, h_loc_21479⟩ := h
  obtain ⟨evr_100, blm_100, def_100⟩ := w_arith.AnalyticHypotheses.real_period_matrix_condition.reduced_matrix_comparison ⟨ν, d, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound, h_loc_22924, h_loc_21479⟩
  have e : 1 / (dist_le_of_rare_residue_error g : ℝ) = 1 / (w_arith.AnalyticHypotheses.matrix_size_bound_1 g : ℝ) / 2 := by
    rw [show dist_le_of_rare_residue_error g = 2 * w_arith.AnalyticHypotheses.matrix_size_bound_1 g from rfl]; push_cast; ring
  have hp : (0 : ℝ) ≤ 1 / (w_arith.AnalyticHypotheses.matrix_size_bound_1 g : ℝ) := by positivity
  rw [e]
  generalize 1 / (w_arith.AnalyticHypotheses.matrix_size_bound_1 g : ℝ) = c at evr_100 blm_100 def_100 hp
  simp only [Matrix.map_apply] at evr_100 blm_100 def_100
  refine ⟨hs, fun i => ?_, fun i j => ?_, fun m => ?_, hr⟩
  · have h0 : (τ ⟨0, i.pos⟩ ⟨0, i.pos⟩).im = d ⟨0, i.pos⟩ :=
      (congrFun (congrFun h_loc_21479 _) _).trans (idempotent_glue_mul d derivation_coordinate_eq_sum deriv_eq_sub_base_value rfl)
    have := blm_100 ⟨0, i.pos⟩ i (Nat.zero_le _)
    nlinarith [eventually_eq_of_equal_invariants ⟨0, i.pos⟩ rfl]
  · nlinarith [def_100 i j, mul_nonneg hp (abs_nonneg (τ i j).im)]
  · have h0 : 0 ≤ ∑ i, (τ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hs.2.diag_pos (i := i)).le (sq_nonneg _)
    nlinarith [evr_100 m, mul_nonneg hp h0]

theorem number_field_polynomial_condition_holds_15 : reduced_period_matrix_criterion := fun _ => ⟨exists_reduced_representative, fun _ => reduced_of_matrix_condition⟩

end SiegelGeometry.N
