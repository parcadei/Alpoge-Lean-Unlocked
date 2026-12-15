module
public import P.SiegelTransformActionLaws_M48005

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex ComplexConjugate

variable {g : ℕ}

private lemma symplectic_block_identities_2 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁ - γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁ = 0 ∧
    γ.toBlocks₂₁ᵀ * γ.toBlocks₁₂ - γ.toBlocks₁₁ᵀ * γ.toBlocks₂₂ = -1 ∧
    γ.toBlocks₂₂ᵀ * γ.toBlocks₁₁ - γ.toBlocks₁₂ᵀ * γ.toBlocks₂₁ = 1 ∧
    γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂ - γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂ = 0 := by
  have h := SymplecticGroup.mem_iff'.mp hγ
  rw [← fromBlocks_toBlocks γ, fromBlocks_transpose, J, fromBlocks_multiply,
    fromBlocks_multiply] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.mp h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    Matrix.neg_mul] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]; simpa using h1
  · rw [sub_eq_add_neg]; simpa using h2
  · rw [sub_eq_add_neg]; simpa using h3
  · rw [sub_eq_add_neg]; simpa using h4

private abbrev complex_of_int_matrix_1 (P : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  P.map (Int.cast : ℤ → ℂ)

private lemma complex_of_int_matrix_mul (P Q : Matrix (Fin g) (Fin g) ℤ) :
    complex_of_int_matrix_1 (P * Q) = complex_of_int_matrix_1 P * complex_of_int_matrix_1 Q := by
  ext i j; simp [Matrix.mul_apply]

private lemma complex_matrix_transpose_mul_sub {P Q R S Z : Matrix (Fin g) (Fin g) ℤ}
    (h : Pᵀ * Q - Rᵀ * S = Z) : (complex_of_int_matrix_1 P)ᵀ * complex_of_int_matrix_1 Q - (complex_of_int_matrix_1 R)ᵀ * complex_of_int_matrix_1 S = complex_of_int_matrix_1 Z := by
  subst h; ext i j; simp [Matrix.mul_apply]

private lemma conj_transpose_complex_int_matrix (P : Matrix (Fin g) (Fin g) ℤ) :
    (complex_of_int_matrix_1 P)ᴴ = (complex_of_int_matrix_1 P)ᵀ := by
  ext i j; simp [conjTranspose_apply]

private lemma sub_conj_transpose_of_symmetric {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    X - Xᴴ = (2 * I) • (X.map Complex.im).map (Complex.ofReal) := by
  ext i j
  simp only [Matrix.sub_apply, conjTranspose_apply, hX.apply, Matrix.smul_apply, map_apply,
    smul_eq_mul]
  rw [Complex.star_def, Complex.sub_conj]
  push_cast; ring

private lemma siegel_imaginary_transform {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : IsUnit (period_matrix_action γ τ).det) (hW : (siegel_transform γ τ).IsSymm) :
    ((siegel_transform γ τ).map Complex.im).det *
      Complex.normSq (period_matrix_action γ τ).det = (τ.map Complex.im).det := by
  obtain ⟨r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := symplectic_block_identities_2 hγ
  have c1 := complex_matrix_transpose_mul_sub r1
  have c2 := complex_matrix_transpose_mul_sub r2
  have curve_point_vanishing_of_fiber_hypotheses := complex_matrix_transpose_mul_sub add_le_mul_add_div
  have integer_ring_criterion_of_saturation := complex_matrix_transpose_mul_sub mul_pow_add_sq_le
  set M := period_matrix_action γ τ with h_arg_5284
  set N := siegel_matrix_transform γ τ with h_loc_22791
  set W := siegel_transform γ τ with h_loc_14994
  have analytic_condition_9 : W * M = N := by
    rw [h_loc_14994, siegel_transform, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM, Matrix.mul_one]
  have hMN : Mᴴ * N - Nᴴ * M = τ - τᴴ := by
    have e1 : Mᴴ = τᴴ * (complex_of_int_matrix_1 γ.toBlocks₂₁)ᵀ + (complex_of_int_matrix_1 γ.toBlocks₂₂)ᵀ := by
      rw [h_arg_5284, period_matrix_action, conjTranspose_add, conjTranspose_mul,
        conj_transpose_complex_int_matrix, conj_transpose_complex_int_matrix]
    have e2 : Nᴴ = τᴴ * (complex_of_int_matrix_1 γ.toBlocks₁₁)ᵀ + (complex_of_int_matrix_1 γ.toBlocks₁₂)ᵀ := by
      rw [h_loc_22791, siegel_matrix_transform, conjTranspose_add, conjTranspose_mul,
        conj_transpose_complex_int_matrix, conj_transpose_complex_int_matrix]
    have spe_100 : Mᴴ * N - Nᴴ * M =
        τᴴ * ((complex_of_int_matrix_1 γ.toBlocks₂₁)ᵀ * complex_of_int_matrix_1 γ.toBlocks₁₁ -
          (complex_of_int_matrix_1 γ.toBlocks₁₁)ᵀ * complex_of_int_matrix_1 γ.toBlocks₂₁) * τ +
        τᴴ * ((complex_of_int_matrix_1 γ.toBlocks₂₁)ᵀ * complex_of_int_matrix_1 γ.toBlocks₁₂ -
          (complex_of_int_matrix_1 γ.toBlocks₁₁)ᵀ * complex_of_int_matrix_1 γ.toBlocks₂₂) +
        ((complex_of_int_matrix_1 γ.toBlocks₂₂)ᵀ * complex_of_int_matrix_1 γ.toBlocks₁₁ -
          (complex_of_int_matrix_1 γ.toBlocks₁₂)ᵀ * complex_of_int_matrix_1 γ.toBlocks₂₁) * τ +
        ((complex_of_int_matrix_1 γ.toBlocks₂₂)ᵀ * complex_of_int_matrix_1 γ.toBlocks₁₂ -
          (complex_of_int_matrix_1 γ.toBlocks₁₂)ᵀ * complex_of_int_matrix_1 γ.toBlocks₂₂) := by
      rw [e1, e2, h_arg_5284, h_loc_22791, period_matrix_action, siegel_matrix_transform]
      noncomm_ring
    rw [spe_100, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation]
    have z : complex_of_int_matrix_1 (0 : Matrix (Fin g) (Fin g) ℤ) = 0 := by ext; simp
    have o : complex_of_int_matrix_1 (1 : Matrix (Fin g) (Fin g) ℤ) = 1 := by ext i j; simp [one_apply]
    have n : complex_of_int_matrix_1 (-1 : Matrix (Fin g) (Fin g) ℤ) = -1 := by ext i j; simp [one_apply]
    rw [z, o, n]
    noncomm_ring
  have key : Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M =
      (τ.map Complex.im).map Complex.ofReal := by
    have h_ne_zero_373 : (2 * I : ℂ) ≠ 0 := by simp
    have : (2 * I) • (Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M) =
        (2 * I) • ((τ.map Complex.im).map Complex.ofReal) := by
      calc (2 * I) • (Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M)
          = Mᴴ * ((2 * I) • (W.map Complex.im).map Complex.ofReal) * M := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = Mᴴ * (W - Wᴴ) * M := by rw [sub_conj_transpose_of_symmetric hW]
        _ = Mᴴ * N - Nᴴ * M := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Mᴴ W, analytic_condition_9,
              ← conjTranspose_mul, analytic_condition_9]
        _ = τ - τᴴ := hMN
        _ = (2 * I) • ((τ.map Complex.im).map Complex.ofReal) := sub_conj_transpose_of_symmetric hτ
    exact smul_right_injective _ h_ne_zero_373 this
  have dif_105 := congrArg Matrix.det key
  rw [det_mul, det_mul, det_conjTranspose] at dif_105
  have h_loc_1158 : ((W.map Complex.im).map Complex.ofReal).det = ((W.map Complex.im).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  have h_loc_2373 : ((τ.map Complex.im).map Complex.ofReal).det = ((τ.map Complex.im).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  rw [h_loc_1158, h_loc_2373] at dif_105
  apply Complex.ofReal_injective
  push_cast
  rw [← dif_105, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

private def integral_sum_block_matrix (U V S : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ (S * V) 0 V

private lemma affine_matrix_symplectic {U V S : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (hS : Sᵀ = S) : integral_sum_block_matrix U V S ∈ symplecticGroup (Fin g) ℤ := by
  rw [SymplecticGroup.mem_iff, integral_sum_block_matrix, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  have h1 : (V * U)ᵀ = 1 := by rw [hVU, transpose_one]
  rw [transpose_mul] at h1
  congr 1
  · simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
      Matrix.neg_mul, transpose_mul, hS]
    rw [transpose_transpose, Matrix.mul_assoc, hVU, Matrix.mul_one, ← Matrix.mul_assoc, h1,
      Matrix.one_mul]
    simp
  · simp [h1]
  · simp [hVU]
  · simp

private lemma siegel_affine_action {U V S : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    siegel_transform (integral_sum_block_matrix U V S) τ = complex_of_int_matrix_1 Uᵀ * τ * complex_of_int_matrix_1 U + complex_of_int_matrix_1 S := by
  have hUV : U * V = 1 := mul_eq_one_comm.mp hVU
  have hinv : (complex_of_int_matrix_1 V)⁻¹ = complex_of_int_matrix_1 U := by
    apply Matrix.inv_eq_left_inv
    rw [← complex_of_int_matrix_mul, hUV]; ext i j; simp [one_apply]
  have hVU' : complex_of_int_matrix_1 V * complex_of_int_matrix_1 U = 1 := by
    rw [← complex_of_int_matrix_mul, hVU]; ext i j; simp [one_apply]
  have h0 : complex_of_int_matrix_1 (0 : Matrix (Fin g) (Fin g) ℤ) = 0 := by ext; simp
  simp only [siegel_transform, siegel_matrix_transform, period_matrix_action, integral_sum_block_matrix,
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  change (complex_of_int_matrix_1 Uᵀ * τ + complex_of_int_matrix_1 (S * V)) * (complex_of_int_matrix_1 0 * τ + complex_of_int_matrix_1 V)⁻¹ = _
  rw [h0, Matrix.zero_mul, zero_add, hinv, Matrix.add_mul, complex_of_int_matrix_mul, Matrix.mul_assoc (complex_of_int_matrix_1 S),
    hVU', Matrix.mul_one]

private def coordinate_diagonal_matrix (k : Fin g) (a b : ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  diagonal fun i => if i = k then a else b

private def coordinate_block_swap (k : Fin g) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks (coordinate_diagonal_matrix k 0 1) (coordinate_diagonal_matrix k (-1) 0) (coordinate_diagonal_matrix k 1 0) (coordinate_diagonal_matrix k 0 1)

private lemma inversion_matrix_symplectic (k : Fin g) :
    coordinate_block_swap k ∈ symplecticGroup (Fin g) ℤ := by
  rw [SymplecticGroup.mem_iff, coordinate_block_swap, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [coordinate_diagonal_matrix, diagonal_transpose, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg,
    zero_add, add_zero, Matrix.neg_mul, diagonal_mul_diagonal]
  congr 1 <;> ext i j <;> simp [diagonal_apply, one_apply] <;> split_ifs <;> simp_all

private lemma period_inversion_det (k : Fin g) (hk : k.val = 0)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (period_matrix_action (coordinate_block_swap k) τ).det = τ k k := by
  have entry : ∀ i j, period_matrix_action (coordinate_block_swap k) τ i j =
      (if i = k then τ i j else 0) + (if i = j ∧ i ≠ k then 1 else 0) := by
    intro i j
    simp only [period_matrix_action, coordinate_block_swap, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, coordinate_diagonal_matrix]
    by_cases hik : i = k <;> by_cases hij : i = j <;>
      simp [diagonal_apply, Matrix.add_apply, Matrix.diagonal_mul, hik, hij]
  rw [det_of_isUpperTriangular]
  · rw [Finset.prod_eq_single k]
    · simp [entry]
    · intro i _ hik; simp [entry, hik]
    · simp
  · intro i j hji
    rw [entry]
    have hik : i ≠ k := by
      rintro rfl
      simp only [id] at hji
      rw [Fin.lt_def, hk] at hji
      omega
    have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hji
    simp [hik, hij]

private lemma imaginary_congruence_formula (P : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (complex_of_int_matrix_1 Pᵀ * τ * complex_of_int_matrix_1 P).map Complex.im =
      (P.map (Int.cast : ℤ → ℝ))ᵀ * τ.map Complex.im * P.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]

private lemma first_diagonal_reduction (h_arg_4449 : siegel_transform_action_laws) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ)
    (hmax : ∀ γ ∈ symplecticGroup (Fin g) ℤ,
      ((siegel_transform γ τ).map Complex.im).det ≤ (τ.map Complex.im).det)
    (k : Fin g) (hk : k.val = 0) (twisted_real_part_cosine_bound : |(τ k k).re| ≤ 1 / 2) : 1 / 2 ≤ (τ k k).im := by
  have hσ := inversion_matrix_symplectic k
  obtain ⟨hunit, h_loc_7532, -⟩ := h_arg_4449 g _ hσ τ hτ
  have local_valuation_transfer_of_variable_family := siegel_imaginary_transform hσ hτ.1 hunit h_loc_7532.1
  rw [period_inversion_det k hk] at local_valuation_transfer_of_variable_family
  have h1 := hmax _ hσ
  have hp1 : 0 < ((siegel_transform (coordinate_block_swap k) τ).map Complex.im).det :=
    h_loc_7532.2.det_pos
  have hns : 1 ≤ Complex.normSq (τ k k) := by
    by_contra h
    push Not at h
    nlinarith [mul_lt_mul_of_pos_left h hp1]
  have hpos : 0 < (τ k k).im := hτ.2.diag_pos (i := k)
  rw [Complex.normSq_apply] at hns
  have h_loc_14828 : (τ k k).re * (τ k k).re ≤ 1 / 4 := by
    have := abs_le.mp twisted_real_part_cosine_bound
    nlinarith
  nlinarith

theorem polynomial_degree_condition_holds_9 : polynomial_reduction_of_degree_and_repr := by
  intro h_arg_4449 h_arg_7087 hMax g
  obtain ⟨scaled_observable_family, hcM, hM⟩ := h_arg_7087 g
  refine ⟨min scaled_observable_family (1 / 2), lt_min hcM (by norm_num), fun τ hτ => ?_⟩
  obtain ⟨γ₀, h_loc_18427, hmax⟩ := hMax g τ hτ
  have h_loc_1011 : Siegel_1 (siegel_transform γ₀ τ) := (h_arg_4449 g γ₀ h_loc_18427 τ hτ).2.1
  obtain ⟨U, hU, h_arg_1080⟩ := hM ((siegel_transform γ₀ τ).map Complex.im) h_loc_1011.2
  simp only at h_arg_1080
  obtain ⟨h_loc_1503, hoff, h_loc_13741⟩ := h_arg_1080
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  set τ₁ := siegel_transform γ₀ τ with hτ₁
  set τ' := complex_of_int_matrix_1 Uᵀ * τ₁ * complex_of_int_matrix_1 U with hτ'
  have h_loc_18193 : τ'ᵀ = τ' := by
    have e1 : (complex_of_int_matrix_1 U)ᵀ = complex_of_int_matrix_1 Uᵀ := by ext; simp
    have e2 : (complex_of_int_matrix_1 Uᵀ)ᵀ = complex_of_int_matrix_1 U := by ext; simp
    rw [hτ', transpose_mul, transpose_mul, h_loc_1011.1.eq, e1, e2, Matrix.mul_assoc]
  set S : Matrix (Fin g) (Fin g) ℤ := fun i j => -round ((τ' i j).re) with h_loc_17124
  have hS : Sᵀ = S := by
    ext i j
    have := congrFun (congrFun h_loc_18193 i) j
    simp only [transpose_apply] at this
    show -round (τ' j i).re = -round (τ' i j).re
    rw [this]
  have h_loc_11100 := affine_matrix_symplectic hVU hS
  have hγ := mul_mem h_loc_11100 h_loc_18427
  refine ⟨_, hγ, ?_⟩
  have hcomp : siegel_transform (integral_sum_block_matrix U U⁻¹ S * γ₀) τ = τ' + complex_of_int_matrix_1 S := by
    rw [(h_arg_4449 g γ₀ h_loc_18427 τ hτ).2.2 _ h_loc_11100, siegel_affine_action hVU]
  set τ₂ := siegel_transform (integral_sum_block_matrix U U⁻¹ S * γ₀) τ with hτ₂
  have h_loc_3355 : Siegel_1 τ₂ := (h_arg_4449 g _ hγ τ hτ).2.1
  have hY : τ₂.map Complex.im =
      (U.map (Int.cast : ℤ → ℝ))ᵀ * τ₁.map Complex.im * U.map (Int.cast : ℤ → ℝ) := by
    rw [hcomp, ← imaginary_congruence_formula U τ₁]
    ext i j
    simp [hτ']
  have dif_105 : (τ₂.map Complex.im).det = (τ₁.map Complex.im).det := by
    have hdU : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) U).symm
    rw [hY, det_mul, det_mul, det_transpose, hdU]
    rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]
  have h_mem_2549 : ∀ γ ∈ symplecticGroup (Fin g) ℤ,
      ((siegel_transform γ τ₂).map Complex.im).det ≤ (τ₂.map Complex.im).det := by
    intro γ' hγ'
    rw [← (h_arg_4449 g _ hγ τ hτ).2.2 γ' hγ', dif_105]
    exact hmax _ (mul_mem hγ' hγ)
  have twisted_real_part_cosine_bound : ∀ i j, |(τ₂ i j).re| ≤ 1 / 2 := by
    intro i j
    rw [hcomp]
    have := abs_sub_round (τ' i j).re
    have e : complex_of_int_matrix_1 S i j = ((-round (τ' i j).re : ℤ) : ℂ) := rfl
    rw [Matrix.add_apply, e, Complex.add_re, Complex.intCast_re]
    push_cast
    simpa [sub_eq_add_neg] using this
  rw [← hY] at h_loc_1503 hoff h_loc_13741
  simp only [Matrix.map_apply] at h_loc_1503 hoff
  have h_loc_15793 : ∀ i : Fin g, 1 / 2 ≤ (τ₂ i i).im := by
    intro i
    have hk : (⟨0, i.pos⟩ : Fin g).val = 0 := rfl
    have := first_diagonal_reduction h_arg_4449 h_loc_3355 h_mem_2549 ⟨0, i.pos⟩ hk (twisted_real_part_cosine_bound _ _)
    exact this.trans (h_loc_1503 _ _ (by rw [Fin.le_def]; exact Nat.zero_le _))
  have hsym : ∀ i j, (τ₂ j i).im = (τ₂ i j).im := fun i j => by rw [h_loc_3355.1.apply]
  have hc1 : min scaled_observable_family (1 / 2) ≤ 1 := (min_le_right _ _).trans (by norm_num)
  refine ⟨fun i => (min_le_right _ _).trans (h_loc_15793 i), fun i j => ?_, fun m => ?_, twisted_real_part_cosine_bound⟩
  · have key : |(τ₂ i j).im| ≤ min (τ₂ i i).im (τ₂ j j).im := by
      rcases lt_trichotomy i j with h | h | h
      · have h1 := hoff i j h
        have h2 := h_loc_1503 i j h.le
        have h3 := h_loc_15793 i
        exact le_min (by linarith [abs_nonneg (τ₂ i j).im]) (by linarith [abs_nonneg (τ₂ i j).im])
      · subst h
        rw [abs_of_pos (by linarith [h_loc_15793 i]), min_self]
      · have h1 := hoff j i h
        have h2 := h_loc_1503 j i h.le
        have h3 := h_loc_15793 j
        rw [hsym] at h1
        exact le_min (by linarith [abs_nonneg (τ₂ i j).im]) (by linarith [abs_nonneg (τ₂ i j).im])
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans key
  · have hs : 0 ≤ ∑ i, (τ₂ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [h_loc_15793 i]) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs).trans (h_loc_13741 m)

end w_arith.AbelianHeights_1
