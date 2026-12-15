module
public import P.EliminationOfContinuousPolynomials_M21670

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

private lemma symplectic_block_transpose_eq {g : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) ∧
      (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) ∧
      (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) -
        (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) = 1 ∧
      (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) -
        (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) = 1 := by
  have h := congrArg (Matrix.map · (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.1 hγ)
  simp only [Matrix.map_mul, transpose_map, Matrix.map_J] at h
  rw [← fromBlocks_toBlocks (γ.map (Int.castRingHom ℂ)), Matrix.J, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply] at h
  obtain ⟨h_loc_5274, h12, h21, h_loc_5346⟩ := fromBlocks_inj.1 h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero] at h_loc_5274 h12 h21 h_loc_5346
  have h_loc_8636 : (γ.map (Int.castRingHom ℂ)).toBlocks₁₁ = γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) := rfl
  have h_loc_20796 : (γ.map (Int.castRingHom ℂ)).toBlocks₁₂ = γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) := rfl
  have frame_difference_ne_zero : (γ.map (Int.castRingHom ℂ)).toBlocks₂₁ = γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) := rfl
  have h_loc_20452 : (γ.map (Int.castRingHom ℂ)).toBlocks₂₂ = γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := rfl
  simp only [h_loc_8636, h_loc_20796, frame_difference_ne_zero, h_loc_20452] at h_loc_5274 h12 h21 h_loc_5346
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sub_eq_zero, ← neg_eq_zero, ← h_loc_5274]
    noncomm_ring
  · rw [← sub_eq_zero, ← neg_eq_zero, ← h_loc_5346]
    noncomm_ring
  · have h_loc_17291 := congrArg Neg.neg h12
    rw [neg_neg] at h_loc_17291
    rw [← h_loc_17291]
    noncomm_ring
  · rw [← h21]
    noncomm_ring

private lemma symplectic_block_difference_2 {g : ℕ} {A B C D : Matrix (Fin g) (Fin g) ℂ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (hDA : Dᵀ * A - Bᵀ * C = 1) (W Z : Matrix (Fin g) (Fin g) ℂ) :
    (A * W + B)ᵀ * (C * Z + D) - (C * W + D)ᵀ * (A * Z + B) = Wᵀ - Z := by
  simp only [transpose_add, transpose_mul]
  calc _ = Wᵀ * (Aᵀ * C - Cᵀ * A) * Z + Wᵀ * (Aᵀ * D - Cᵀ * B) - (Dᵀ * A - Bᵀ * C) * Z +
        (Bᵀ * D - Dᵀ * B) := by noncomm_ring
    _ = Wᵀ - Z := by rw [hAC, hBD, hAD, hDA]; noncomm_ring

private lemma sub_conj_eq_two_i_smul_im {g : ℕ} (Y : Matrix (Fin g) (Fin g) ℂ) :
    Y - Y.map (starRingEnd ℂ) = (2 * I) • (Y.map Complex.im).map Complex.ofRealHom := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofRealHom_eq_coe, Complex.sub_conj]
  push_cast
  ring

private lemma conjugate_symplectic_denominator {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (period_matrix_action γ τ).map (starRingEnd ℂ) =
      γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ.map (starRingEnd ℂ) +
        γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [period_matrix_action, Matrix.mul_apply, map_sum]

private lemma conjugate_symplectic_numerator {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (siegel_matrix_transform γ τ).map (starRingEnd ℂ) =
      γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * τ.map (starRingEnd ℂ) +
        γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [siegel_matrix_transform, Matrix.mul_apply, map_sum]

theorem complex_matrix_condition_5 : det_im_siegel_transform := by
  intro g γ hγ τ hτ
  obtain ⟨hAC, hBD, hAD, hDA⟩ := symplectic_block_transpose_eq hγ
  by_cases dif_105 : (period_matrix_action γ τ).det = 0
  · rcases isEmpty_or_nonempty (Fin g) with hg | hg
    · rw [det_isEmpty] at dif_105
      exact absurd dif_105 one_ne_zero
    · have hinv : (period_matrix_action γ τ)⁻¹ = 0 :=
        nonsing_inv_apply_not_isUnit _ (by rw [isUnit_iff_ne_zero, not_not]; exact dif_105)
      rw [siegel_transform, hinv, Matrix.mul_zero, dif_105]
      simp
  · have hu : IsUnit (period_matrix_action γ τ).det := isUnit_iff_ne_zero.2 dif_105
    have h_mem_2368 : τᵀ = τ := hτ.1
    have h_loc_15592 : (τ.map (starRingEnd ℂ))ᵀ = τ.map (starRingEnd ℂ) := by
      rw [← transpose_map, h_mem_2368]
    have h1 := symplectic_block_difference_2 hAC hBD hAD hDA (τ.map (starRingEnd ℂ)) τ
    have h2 := symplectic_block_difference_2 hAC hBD hAD hDA (τ.map (starRingEnd ℂ))
      (τ.map (starRingEnd ℂ))
    rw [h_loc_15592, sub_self, sub_eq_zero, ← conjugate_symplectic_numerator, ← conjugate_symplectic_denominator] at h2
    rw [h_loc_15592, ← conjugate_symplectic_numerator, ← period_matrix_action, ← siegel_matrix_transform,
      ← conjugate_symplectic_denominator] at h1
    have h_le_7760 : ((period_matrix_action γ τ).map (starRingEnd ℂ)).det =
        starRingEnd ℂ (period_matrix_action γ τ).det :=
      (RingHom.map_det (starRingEnd ℂ) _).symm
    have valuation_polynomial_data : IsUnit ((period_matrix_action γ τ).map (starRingEnd ℂ)).det := by
      rw [h_le_7760, isUnit_iff_ne_zero, map_ne_zero]
      exact dif_105
    have h_loc_13758 : siegel_transform γ τ * period_matrix_action γ τ = siegel_matrix_transform γ τ :=
      nonsing_inv_mul_cancel_right _ _ hu
    have h_le_6741 : (siegel_transform γ τ).map (starRingEnd ℂ) =
        (siegel_matrix_transform γ τ).map (starRingEnd ℂ) *
          ((period_matrix_action γ τ).map (starRingEnd ℂ))⁻¹ := by
      rw [← h_loc_13758, Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ valuation_polynomial_data]
    have key : ((period_matrix_action γ τ).map (starRingEnd ℂ))ᵀ *
        (siegel_transform γ τ - (siegel_transform γ τ).map (starRingEnd ℂ)) *
          period_matrix_action γ τ = τ - τ.map (starRingEnd ℂ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ (siegel_transform γ τ), h_loc_13758, h_le_6741,
        ← Matrix.mul_assoc, ← h2, mul_nonsing_inv_cancel_right _ _ valuation_polynomial_data, ← neg_sub, h1, neg_sub]
    have hd := congrArg Matrix.det key
    have h_loc_17422 : ∀ Y : Matrix (Fin g) (Fin g) ℝ,
        (Y.map Complex.ofRealHom).det = ((Y.det : ℝ) : ℂ) := fun Y => (RingHom.map_det _ Y).symm
    rw [det_mul, det_mul, det_transpose, sub_conj_eq_two_i_smul_im, sub_conj_eq_two_i_smul_im, det_smul, det_smul, h_le_7760,
      h_loc_17422, h_loc_17422] at hd
    have h_ne_zero_373 : (2 * I) ^ Fintype.card (Fin g) ≠ 0 := pow_ne_zero _ (by simp)
    have h3 : ((‖(period_matrix_action γ τ).det‖ ^ 2 *
        ((siegel_transform γ τ).map Complex.im).det : ℝ) : ℂ) = ((τ.map Complex.im).det : ℝ) := by
      apply mul_left_cancel₀ h_ne_zero_373
      rw [← hd]
      push_cast
      rw [← Complex.mul_conj']
      ring
    have hn : ‖(period_matrix_action γ τ).det‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 dif_105)
    rw [eq_div_iff hn, ← Complex.ofReal_injective h3]
    ring
