module
public import P.SymplecticLevelCondition_M20477

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private abbrev complex_of_int_matrix (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  U.map (Int.cast : ℤ → ℂ)

private lemma complex_int_matrix_mul_inverse (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    complex_of_int_matrix U * complex_of_int_matrix U⁻¹ = 1 := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (mul_nonsing_inv U hU)
  simp only [Matrix.map_mul] at h
  simpa using h

private def unimodular_lattice_equiv_1 (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    (Fin g → ℤ) ≃ (Fin g → ℤ) where
  toFun n := Uᵀ *ᵥ n
  invFun n := U⁻¹ᵀ *ᵥ n
  left_inv n := by
    simp only [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv U hU, transpose_one, one_mulVec]
  right_inv n := by
    simp only [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul U hU, transpose_one, one_mulVec]

private lemma complex_int_vector_transpose_mul_vec (U : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    complex_of_integer_vector (Uᵀ *ᵥ n) = (complex_of_int_matrix U)ᵀ *ᵥ complex_of_integer_vector n := by
  ext j
  have h := RingHom.map_mulVec (Int.castRingHom ℂ) Uᵀ n j
  exact h

private lemma theta_phase_congr (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    theta_phase_2 (complex_of_int_matrix U * τ * (complex_of_int_matrix U)ᵀ) 0 0 (complex_of_int_matrix U *ᵥ z) =
      theta_phase_2 τ 0 0 z := by
  have key : ∀ v w : Fin g → ℂ,
      v ⬝ᵥ complex_of_int_matrix U *ᵥ w = ((complex_of_int_matrix U)ᵀ *ᵥ v) ⬝ᵥ w := by
    intro v w
    rw [dotProduct_mulVec, mulVec_transpose]
  unfold theta_phase_2
  simp only [add_zero]
  rw [← (unimodular_lattice_equiv_1 U hU).tsum_eq (fun m : Fin g → ℤ =>
    exp (Real.pi * I * (complex_of_integer_vector m ⬝ᵥ τ *ᵥ complex_of_integer_vector m) +
      2 * Real.pi * I * (complex_of_integer_vector m ⬝ᵥ z)))]
  congr 1
  ext n
  simp only [unimodular_lattice_equiv_1, Equiv.coe_fn_mk, complex_int_vector_transpose_mul_vec]
  rw [← mulVec_mulVec, ← mulVec_mulVec, key, key]

theorem complex_matrix_criterion_2 : exists_siegel_factor_sq_eq_det_mul_det := by
  intro g U hU _
  have hinv := complex_int_matrix_mul_inverse U hU
  have is_unit_of_matrix_base_change : (fromBlocks U 0 0 U⁻¹ᵀ).map (Int.cast : ℤ → ℂ) =
      fromBlocks (complex_of_int_matrix U) 0 0 (complex_of_int_matrix U⁻¹)ᵀ := by
    rw [fromBlocks_map]
    simp [complex_of_int_matrix, Matrix.transpose_map]
  have hdenom : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      siegel_action_denominator (fromBlocks U 0 0 U⁻¹ᵀ) τ = (complex_of_int_matrix U⁻¹)ᵀ := by
    intro τ
    simp [siegel_action_denominator, is_unit_of_matrix_base_change]
  have h_loc_5070 : ((complex_of_int_matrix U⁻¹)ᵀ)⁻¹ = (complex_of_int_matrix U)ᵀ := by
    apply inv_eq_right_inv
    rw [← transpose_mul, hinv, transpose_one]
  refine ⟨(I : ℂ) • 1, ⟨?_, ?_⟩, 1, ?_, ?_⟩
  · simp [Matrix.IsSymm]
  · have : ((I : ℂ) • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [this]
    exact PosDef.one
  · intro z
    have h_loc_6671 : siegel_action (fromBlocks U 0 0 U⁻¹ᵀ) ((I : ℂ) • 1) =
        complex_of_int_matrix U * ((I : ℂ) • 1) * (complex_of_int_matrix U)ᵀ := by
      simp only [siegel_action, is_unit_of_matrix_base_change, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
        add_zero]
      rw [hdenom, h_loc_5070]
    rw [h_loc_6671, hdenom, h_loc_5070, transpose_transpose, is_unit_of_matrix_base_change, toBlocks_fromBlocks₂₁,
      theta_phase_congr U hU]
    simp
  · rw [hdenom, det_transpose, one_pow]
    have h := congrArg Matrix.det hinv
    rw [det_mul, det_one] at h
    simpa [complex_of_int_matrix, Int.cast_det] using h.symm

end w_arith.AbelianHeights_1

