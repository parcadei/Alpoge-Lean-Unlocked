module
public import P.PeriodFrameCoordinates_M57805

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private theorem hermitian_imaginary_quadratic_expansion {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (w : Fin g → ℂ) :
    (star w ⬝ᵥ τ *ᵥ w).im =
      (fun i => (w i).re) ⬝ᵥ τ.map Complex.im *ᵥ (fun i => (w i).re) +
        (fun i => (w i).im) ⬝ᵥ τ.map Complex.im *ᵥ (fun i => (w i).im) := by
  have hs : ∀ i j, τ j i = τ i j := fun i j => by
    simpa using congrFun (congrFun hτ i) j
  have key : ∑ i, ∑ j, (τ i j).re * ((w i).re * (w j).im - (w i).im * (w j).re) = 0 := by
    have h : ∑ i, ∑ j, (τ i j).re * ((w i).im * (w j).re) =
        ∑ i, ∑ j, (τ i j).re * ((w i).re * (w j).im) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hs]; ring
    simp only [mul_sub, Finset.sum_sub_distrib, h, sub_self]
  have expand : (star w ⬝ᵥ τ *ᵥ w).im = ∑ i, ∑ j,
      ((τ i j).re * ((w i).re * (w j).im - (w i).im * (w j).re) +
        ((w i).re * ((τ i j).im * (w j).re) + (w i).im * ((τ i j).im * (w j).im))) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Complex.im_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [expand]
  simp only [Finset.sum_add_distrib, key, zero_add, dotProduct, mulVec, Matrix.map_apply,
    Finset.mul_sum]

private theorem siegel_im_quadratic_pos {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    {w : Fin g → ℂ} (hw : w ≠ 0) : 0 < (star w ⬝ᵥ τ *ᵥ w).im := by
  rw [hermitian_imaginary_quadratic_expansion hτ.1]
  have h0 := hτ.2.posSemidef.dotProduct_mulVec_nonneg
  have twisted_real_part_cosine_bound := h0 (fun i => (w i).re)
  have has_fderiv_at_im_of_has_deriv_at := h0 (fun i => (w i).im)
  rw [star_trivial] at twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
  by_cases hr : (fun i => (w i).re) = 0
  · have hi : (fun i => (w i).im) ≠ 0 := by
      intro hi
      apply hw
      funext i
      exact Complex.ext (congrFun hr i) (congrFun hi i)
    have hp := hτ.2.dotProduct_mulVec_pos hi
    rw [star_trivial] at hp
    linarith
  · have hp := hτ.2.dotProduct_mulVec_pos hr
    rw [star_trivial] at hp
    linarith

private theorem determinant_is_unit {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    IsUnit τ.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨w, hw, h_loc_8940⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h := siegel_im_quadratic_pos hτ hw
  rw [h_loc_8940, dotProduct_zero, Complex.zero_im] at h
  exact lt_irrefl _ h

private theorem im_real_quadratic_form (A : Matrix (Fin g) (Fin g) ℂ) (x : Fin g → ℝ) :
    ((fun j => (x j : ℂ)) ⬝ᵥ A *ᵥ fun j => (x j : ℂ)).im = x ⬝ᵥ A.map Complex.im *ᵥ x := by
  simp only [dotProduct, mulVec, Complex.im_sum, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem siegel_neg_inv {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    Siegel_1 (-τ⁻¹) := by
  have hu := determinant_is_unit hτ
  have hs : (-τ⁻¹).IsSymm := hτ.1.inv.neg
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · ext i j
    simp only [conjTranspose_apply, Matrix.map_apply, star_trivial]
    exact congrArg Complex.im (congrFun (congrFun hs i) j)
  · rw [star_trivial, ← im_real_quadratic_form]
    set definable_exists_of_reindexing : Fin g → ℂ := fun j => (x j : ℂ)
    have h_loc_8940 : τ *ᵥ (τ⁻¹ *ᵥ definable_exists_of_reindexing) = definable_exists_of_reindexing := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    have hw : τ⁻¹ *ᵥ definable_exists_of_reindexing ≠ 0 := by
      intro h0
      apply hx
      funext j
      have h := congrFun h_loc_8940 j
      rw [h0, mulVec_zero] at h
      simpa [definable_exists_of_reindexing] using h.symm
    have h_loc_6437 : star definable_exists_of_reindexing = definable_exists_of_reindexing := by
      funext j
      simp [definable_exists_of_reindexing]
    have h : definable_exists_of_reindexing ⬝ᵥ (-τ⁻¹) *ᵥ definable_exists_of_reindexing = -star (star (τ⁻¹ *ᵥ definable_exists_of_reindexing) ⬝ᵥ τ *ᵥ (τ⁻¹ *ᵥ definable_exists_of_reindexing)) := by
      rw [neg_mulVec, dotProduct_neg, ← star_dotProduct_star, star_star, h_loc_8940, h_loc_6437]
    rw [h, Complex.neg_im, Complex.star_def, Complex.conj_im, neg_neg]
    exact siegel_im_quadratic_pos hτ hw

private theorem siegel_add_symmetric_integer_1 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm) : Siegel_1 (τ + B.map (Int.cast : ℤ → ℂ)) := by
  refine ⟨hτ.1.add (hB.map _), ?_⟩
  have h : (τ + B.map (Int.cast : ℤ → ℂ)).map Complex.im = τ.map Complex.im := by
    ext i j
    simp
  rw [h]
  exact hτ.2

private theorem matrix_inv_neg_2 {A : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit A.det) :
    (-A)⁻¹ = -A⁻¹ :=
  inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ h])

section exists_homogeneous_relation_on_cone

variable {M : ℕ} {C : Matrix (Fin g) (Fin g) ℤ} {C' : Fin g → Fin g → ℤ}
  {β : Fin g → ℝ} {b : Fin g → ℤ}

private theorem integer_matrix_mul_vec_eq_sum (hC : ∀ i j, C i j = 2 * M ^ 2 * C' i j)
    (hβ : ∀ j, (M : ℝ) * β j = b j) :
    C.map (Int.cast : ℤ → ℝ) *ᵥ β =
      fun i => ((2 * M * ∑ j, C' i j * b j : ℤ) : ℝ) := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, hC]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hβ j]
  ring

private theorem exists_integral_characteristic_shift (hC : ∀ i j, C i j = 2 * M ^ 2 * C' i j)
    (hβ : ∀ j, (M : ℝ) * β j = b j) :
    ∃ k : Fin g → ℤ, (C.map (Int.cast : ℤ → ℝ) *ᵥ β +
        fun j => (C j j : ℝ) / 2) = (fun j => (k j : ℝ)) ∧
      ∃ m : ℤ, (β ⬝ᵥ fun j => (k j : ℝ)) = m := by
  refine ⟨fun i => 2 * M * (∑ j, C' i j * b j) + M ^ 2 * C' i i, ?_,
    ∑ i, b i * (2 * ∑ j, C' i j * b j + M * C' i i), ?_⟩
  · rw [integer_matrix_mul_vec_eq_sum hC hβ]
    funext i
    simp only [Pi.add_apply, hC]
    push_cast
    ring
  · simp only [dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hβ i]
    ring

private theorem characteristic_quadratic_sum_even (hC : ∀ i j, C i j = 2 * M ^ 2 * C' i j)
    (hβ : ∀ j, (M : ℝ) * β j = b j) :
    ∃ n : ℤ, (β ⬝ᵥ C.map (Int.cast : ℤ → ℝ) *ᵥ β) +
      (β ⬝ᵥ fun j => (C j j : ℝ)) = 2 * n := by
  refine ⟨∑ i, b i * (∑ j, C' i j * b j + M * C' i i), ?_⟩
  rw [integer_matrix_mul_vec_eq_sum hC hβ]
  simp only [dotProduct, ← Finset.sum_add_distrib, hC]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hβ i]
  ring

end exists_homogeneous_relation_on_cone

private theorem exp_neg_pi_mul_even_eq_one {x y : ℝ} {n : ℤ} (h : x + y = 2 * n) :
    exp (-(Real.pi * I * ((x : ℂ) + (y : ℂ)))) = 1 := by
  have e : -(Real.pi * I * ((x : ℂ) + (y : ℂ))) = ((-n : ℤ) : ℂ) * (2 * Real.pi * I) := by
    rw [← Complex.ofReal_add, h]
    push_cast
    ring
  rw [e, Complex.exp_int_mul_two_pi_mul_I]

private theorem exp_two_pi_mul_int_eq_one (m : ℤ) : exp (2 * Real.pi * I * ((m : ℝ) : ℂ)) = 1 := by
  rw [show 2 * Real.pi * I * ((m : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

theorem finite_matrix_polynomial_criterion : polynomial_sum_condition := by
  intro hinv trace_bound_of_entry_bounds hsym g M _ hM
  obtain ⟨hshift, hneg, hconst⟩ := hsym g
  refine ⟨2 * M ^ 2, by positivity, fun C hC hL τ hτ => ?_⟩
  choose C' hC' using hL
  have twice_const_le : ∀ i j, (-C) i j = 2 * (M : ℤ) ^ 2 * (-C') i j := fun i j => by
    rw [neg_apply, hC' i j]
    push_cast
    simp only [Pi.neg_apply]
    ring
  set has_scaled_derivative_denominators : Matrix (Fin g) (Fin g) ℂ := C.map (Int.cast : ℤ → ℂ)
  have hu := determinant_is_unit hτ
  have h₁ := siegel_neg_inv hτ
  have h₂ := siegel_add_symmetric_integer_1 h₁ hC.neg
  have hcast : (-C).map (Int.cast : ℤ → ℂ) = -has_scaled_derivative_denominators := by
    ext i j
    simp [has_scaled_derivative_denominators]
  rw [hcast] at h₂
  have hfac : τ⁻¹ + has_scaled_derivative_denominators = (has_scaled_derivative_denominators * τ + 1) * τ⁻¹ := by
    rw [add_mul, one_mul, mul_assoc, mul_nonsing_inv _ hu, mul_one, add_comm]
  have hτ₂ : -τ⁻¹ + -has_scaled_derivative_denominators = -((has_scaled_derivative_denominators * τ + 1) * τ⁻¹) := by
    rw [← hfac, neg_add]
  have hu₂ := determinant_is_unit h₂
  have dif_105 : IsUnit (has_scaled_derivative_denominators * τ + 1).det := by
    rw [hτ₂, det_neg, det_mul] at hu₂
    exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hu₂)
  have hP : IsUnit ((has_scaled_derivative_denominators * τ + 1) * τ⁻¹).det := by
    rw [det_mul]
    exact dif_105.mul (isUnit_nonsing_inv_det _ hu)
  have hτ₃ : -(-τ⁻¹ + -has_scaled_derivative_denominators)⁻¹ = τ * (has_scaled_derivative_denominators * τ + 1)⁻¹ := by
    rw [hτ₂, matrix_inv_neg_2 hP, neg_neg, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hu]
  have h₃ := siegel_neg_inv h₂
  rw [hτ₃] at h₃
  obtain ⟨k₁, hk₁, hθ₁⟩ := hinv g τ hτ
  obtain ⟨k₂, hk₂, h_arg_9825⟩ := hinv g _ h₂
  refine ⟨dif_105, h₃, k₁ * k₂, ?_, fun c => ?_⟩
  · have hd : τ.det * τ⁻¹.det = 1 := by
      rw [← det_mul, mul_nonsing_inv _ hu, det_one]
    have hI : (-I) ^ Fintype.card (Fin g) * I ^ Fintype.card (Fin g) = 1 := by
      rw [← mul_pow]
      simp
    rw [mul_pow, hk₁, hk₂, hτ₂, smul_neg, neg_neg, ← neg_smul, det_smul, det_smul, det_mul]
    linear_combination (τ.det * τ⁻¹.det * (has_scaled_derivative_denominators * τ + 1).det) * hI + (has_scaled_derivative_denominators * τ + 1).det * hd
  · rw [hconst, hconst, ← hτ₃, h_arg_9825]
    set α : Fin g → ℝ := fun j => ((c.1 j : ℕ) : ℝ) / M
    set β : Fin g → ℝ := fun j => ((c.2 j : ℕ) : ℝ) / M
    have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hβ : ∀ j, (M : ℝ) * β j = (((c.2 j : ℕ) : ℤ) : ℝ) := fun j => by
      simp only [β, Int.cast_natCast]
      field_simp
    obtain ⟨k, hk, m, hm⟩ := exists_integral_characteristic_shift twice_const_le hβ
    obtain ⟨n, hn⟩ := characteristic_quadratic_sum_even twice_const_le hβ
    have ht := trace_bound_of_entry_bounds g _ h₁ (-C) hC.neg β (-α)
    rw [hcast] at ht
    rw [ht, add_assoc, hk, (hshift _ β (-α) k).2, hm, hθ₁, hneg, exp_neg_pi_mul_even_eq_one hn,
      exp_two_pi_mul_int_eq_one]
    have he : exp (2 * Real.pi * I * ((α ⬝ᵥ β : ℝ) : ℂ)) *
        exp (2 * Real.pi * I * ((β ⬝ᵥ -α : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, dotProduct_neg, dotProduct_comm β α, Complex.ofReal_neg,
        show 2 * Real.pi * I * ((α ⬝ᵥ β : ℝ) : ℂ) + 2 * Real.pi * I * -((α ⬝ᵥ β : ℝ) : ℂ) = 0 by
          ring, Complex.exp_zero]
    linear_combination (k₁ * k₂ * theta_characteristic_value τ α β) * he

end w_arith.AbelianHeights_1
