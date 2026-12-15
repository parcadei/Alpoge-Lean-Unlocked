module
public import P.PeriodFrameCoordinates_M57805

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MeasureTheory

private theorem exists_orthogonal_diagonalization {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∃ O : Matrix n n ℝ, O * Oᵀ = 1 ∧ Oᵀ * O = 1 ∧ A = O * diagonal hA.eigenvalues * Oᵀ := by
  refine ⟨hA.eigenvectorUnitary, ?_, ?_, ?_⟩
  · have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  · have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  · conv_lhs => rw [hA.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]

private theorem det_ne_zero_of_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {O : Matrix n n ℝ} (hO : O * Oᵀ = 1) : O.det ≠ 0 := by
  intro h
  have := congrArg det hO
  rw [det_mul, h, zero_mul, det_one] at this
  exact zero_ne_one this

private theorem exists_simultaneous_diagonalization {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : Xᵀ = X) (hY : Y.PosDef) :
    ∃ (P : Matrix n n ℝ) (μ : n → ℝ), P.det ≠ 0 ∧ Pᵀ * diagonal μ * P = X ∧ Pᵀ * P = Y := by
  obtain ⟨U, dedekind_valuation, -, h_loc_304⟩ := exists_orthogonal_diagonalization hY.1
  have hd := hY.eigenvalues_pos
  set A : Matrix n n ℝ := diagonal (fun j => √(hY.1.eigenvalues j)) * Uᵀ with h_arg_14139
  have h_le_7119 : Aᵀ * A = Y := by
    rw [h_loc_304, h_arg_14139, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal,
      ← Matrix.mul_assoc]
    congr 3
    funext j
    exact Real.mul_self_sqrt (hd j).le
  have h_ne_zero_323 : A.det ≠ 0 := by
    rw [h_arg_14139, det_mul, det_diagonal, det_transpose]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
      (det_ne_zero_of_orthogonal dedekind_valuation)
    exact (Real.sqrt_pos.mpr (hd j)).ne'
  have hBA : A⁻¹ * A = 1 := nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h_ne_zero_323)
  set M : Matrix n n ℝ := (A⁻¹)ᵀ * X * A⁻¹ with h_arg_5284
  have hM : M.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, h_arg_5284, transpose_mul, transpose_mul,
      transpose_transpose, hX, Matrix.mul_assoc]
  obtain ⟨V, hV1, -, h_loc_23753⟩ := exists_orthogonal_diagonalization hM
  refine ⟨Vᵀ * A, hM.eigenvalues, ?_, ?_, ?_⟩
  · rw [det_mul, det_transpose]
    exact mul_ne_zero (det_ne_zero_of_orthogonal hV1) h_ne_zero_323
  · have h_loc_14065 : Aᵀ * (A⁻¹)ᵀ = 1 := by rw [← transpose_mul, hBA, transpose_one]
    calc (Vᵀ * A)ᵀ * diagonal hM.eigenvalues * (Vᵀ * A)
        = Aᵀ * (V * diagonal hM.eigenvalues * Vᵀ) * A := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = Aᵀ * (A⁻¹)ᵀ * X * (A⁻¹ * A)     := by
          rw [← h_loc_23753, h_arg_5284]; simp only [Matrix.mul_assoc]
      _ = X := by rw [h_loc_14065, hBA, Matrix.one_mul, Matrix.mul_one]
  · calc (Vᵀ * A)ᵀ * (Vᵀ * A) = Aᵀ * (V * Vᵀ) * A := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = Y := by rw [hV1, Matrix.mul_one, h_le_7119]

private theorem exists_siegel_diagonalization {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) :
    ∃ (P : Matrix (Fin g) (Fin g) ℝ) (μ : Fin g → ℝ), P.det ≠ 0 ∧
      τ = (P.map ofRealHom)ᵀ * diagonal (fun j => (μ j : ℂ) + I) * P.map ofRealHom := by
  have hX : (τ.map re)ᵀ = τ.map re := by rw [← transpose_map, hτ.1.eq]
  obtain ⟨P, μ, hP, h_loc_19477, h_loc_19448⟩ := exists_simultaneous_diagonalization hX hτ.2
  refine ⟨P, μ, hP, ?_⟩
  have hD : diagonal (fun j => (μ j : ℂ) + I) = (diagonal μ).map ofRealHom + I • 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [diagonal_apply_ne _ h, one_apply_ne h]
  have is_unit_of_matrix_base_change : ∀ A B : Matrix (Fin g) (Fin g) ℝ,
      (A.map ofRealHom) * (B.map ofRealHom) = (A * B).map ofRealHom := fun A B =>
    (Matrix.map_mul).symm
  rw [hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    ← transpose_map, is_unit_of_matrix_base_change, is_unit_of_matrix_base_change, is_unit_of_matrix_base_change, h_loc_19477, h_loc_19448]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, map_apply, ofRealHom_eq_coe, smul_eq_mul]
  rw [mul_comm, re_add_im]

private theorem quadratic_form_congruence {n : Type*} [Fintype n]
    (A D : Matrix n n ℂ) (v : n → ℂ) :
    v ⬝ᵥ (Aᵀ * D * A) *ᵥ v = (A *ᵥ v) ⬝ᵥ D *ᵥ (A *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem integral_comp_mul_vec {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.det ≠ 0) {G : (n → ℝ) → ℂ} (hG : Continuous G) :
    ∫ x, G (P *ᵥ x) = (|P.det|⁻¹ : ℝ) • ∫ y, G y := by
  have is_unit_of_matrix_base_change := Real.map_matrix_volume_pi_eq_smul_volume_pi hP
  have hcont : Continuous (toLin' P) := LinearMap.continuous_of_finiteDimensional _
  calc ∫ x, G (P *ᵥ x) = ∫ y, G y ∂(Measure.map (toLin' P) volume) := by
        rw [integral_map hcont.aemeasurable hG.aestronglyMeasurable]
        rfl
    _ = _ := by
        rw [is_unit_of_matrix_base_change, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

theorem real_matrix_measure_condition : polynomial_elimination_condition_22 := by
  intro g τ hτ
  obtain ⟨P, μ, hP, rfl⟩ := exists_siegel_diagonalization hτ
  set projections_preserve_neg_eigenspace := P.map ofRealHom with hPc
  set w : Fin g → ℂ := fun j => -(I * ((μ j : ℂ) + I)) with hw
  set b : Fin g → ℂ := fun j => (Real.pi : ℂ) * w j with hb
  have h_le_5281 : ∀ j, (μ j : ℂ) + I ≠ 0 := fun j h => by
    simpa using congrArg Complex.im h
  have hw0 : ∀ j, w j ≠ 0 := fun j => neg_ne_zero.mpr (mul_ne_zero I_ne_zero (h_le_5281 j))
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h_lt_521 : ∀ j, 0 < (b j).re := fun j => by
    simp [hb, hw, mul_add, Real.pi_pos]
  have h_loc_7640 : projections_preserve_neg_eigenspace.det = (P.det : ℂ) := (RingHom.map_det ofRealHom P).symm
  have h_loc_24654 : ∀ z : ℂ, (z ^ (1 / 2 : ℂ)) ^ 2 = z := fun z => by
    rw [← cpow_nat_mul]; norm_num
  refine ⟨((|P.det| : ℝ) : ℂ) * ∏ j, ((Real.pi / b j) ^ (1 / 2 : ℂ))⁻¹, ?_, ?_⟩
  · have hneg : -(I • (projections_preserve_neg_eigenspaceᵀ * diagonal (fun j => (μ j : ℂ) + I) * projections_preserve_neg_eigenspace)) =
        projections_preserve_neg_eigenspaceᵀ * diagonal w * projections_preserve_neg_eigenspace := by
      have h_loc_24226 : diagonal w = -(I • diagonal (fun j => (μ j : ℂ) + I)) := by
        ext i j
        by_cases h : i = j
        · subst h; simp [hw]
        · simp [diagonal_apply_ne _ h]
      rw [h_loc_24226, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hneg, det_mul, det_mul, det_transpose, det_diagonal, h_loc_7640, mul_pow, ← Finset.prod_pow]
    simp only [inv_pow, h_loc_24654, hb, div_mul_cancel_left₀ hpi, inv_inv]
    rw [← ofReal_pow, sq_abs, ofReal_pow]
    ring
  · intro ξ
    set h_loc_21387 : Fin g → ℂ := fun j => (ξ j : ℂ) with h_loc_14106
    set η := (projections_preserve_neg_eigenspaceᵀ)⁻¹ *ᵥ h_loc_21387 with hη
    set c : Fin g → ℂ := fun j => -(2 * Real.pi * I * η j) with hc
    have h_loc_3299 : IsUnit projections_preserve_neg_eigenspaceᵀ.det := by
      rw [det_transpose, h_loc_7640]
      exact isUnit_iff_ne_zero.mpr (ofReal_ne_zero.mpr hP)
    have hy : ∀ x : Fin g → ℝ,
        (fun j => ((P *ᵥ x) j : ℂ)) = projections_preserve_neg_eigenspace *ᵥ (fun j => (x j : ℂ)) := fun x => by
      funext j
      exact RingHom.map_mulVec ofRealHom P x j
    have coefficient_linear_map_3 : ∀ x : Fin g → ℝ,
        (fun j => (x j : ℂ)) ⬝ᵥ h_loc_21387 = (fun j => ((P *ᵥ x) j : ℂ)) ⬝ᵥ η := fun x => by
      rw [hy, hη, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul,
        mul_nonsing_inv _ h_loc_3299, vecMul_one]
    have h_loc_13741 : ∀ x : Fin g → ℝ, (fun j => (x j : ℂ)) ⬝ᵥ
        (projections_preserve_neg_eigenspaceᵀ * diagonal (fun j => (μ j : ℂ) + I) * projections_preserve_neg_eigenspace) *ᵥ (fun j => (x j : ℂ)) =
          ∑ j, ((μ j : ℂ) + I) * ((P *ᵥ x) j : ℂ) ^ 2 := fun x => by
      rw [quadratic_form_congruence, ← hy]
      simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]
    set G : (Fin g → ℝ) → ℂ := fun v => cexp (-∑ j, b j * (v j : ℂ) ^ 2 + ∑ j, c j * v j)
      with hG
    have hco_100 : Continuous G := by fun_prop
    have hint : ∀ x : Fin g → ℝ,
        cexp (Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ
          (projections_preserve_neg_eigenspaceᵀ * diagonal (fun j => (μ j : ℂ) + I) * projections_preserve_neg_eigenspace) *ᵥ fun j => (x j : ℂ)) -
          2 * Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ h_loc_21387)) = G (P *ᵥ x) := fun x => by
      rw [h_loc_13741 x, coefficient_linear_map_3 x, hG]
      congr 1
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hb, hw, hc]
      ring
    simp_rw [hint]
    rw [integral_comp_mul_vec hP hco_100, hG, GaussianFourier.integral_cexp_neg_sum_mul_add h_lt_521 c]
    have h_le_6396 : (diagonal fun j => (μ j : ℂ) + I)⁻¹ = diagonal fun j => ((μ j : ℂ) + I)⁻¹ := by
      refine inv_eq_left_inv ?_
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext j
      exact inv_mul_cancel₀ (h_le_5281 j)
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : h_loc_21387 ⬝ᵥ (projections_preserve_neg_eigenspaceᵀ * diagonal (fun j => (μ j : ℂ) + I) * projections_preserve_neg_eigenspace)⁻¹ *ᵥ h_loc_21387 =
        ∑ j, ((μ j : ℂ) + I)⁻¹ * η j ^ 2 := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, h_le_6396, ← Matrix.mul_assoc,
        show projections_preserve_neg_eigenspace⁻¹ = ((projections_preserve_neg_eigenspaceᵀ)⁻¹)ᵀ by rw [← transpose_nonsing_inv, transpose_transpose],
        quadratic_form_congruence, ← hη]
      simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]
    have h_loc_5629 : ∀ j, c j ^ 2 / (4 * b j) = -(Real.pi * I * (((μ j : ℂ) + I)⁻¹ * η j ^ 2)) := by
      intro j
      simp only [hb, hw, hc]
      field_simp
      ring
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_congr rfl fun j _ => h_loc_5629 j,
      Complex.exp_sum, Finset.prod_mul_distrib, mul_inv, Finset.prod_inv_distrib, inv_inv,
      Complex.real_smul, ofReal_inv, mul_assoc]

end w_arith.AbelianHeights_1
