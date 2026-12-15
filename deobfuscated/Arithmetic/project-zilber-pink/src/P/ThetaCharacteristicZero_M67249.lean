module
public import P.SymplecticLevelCondition_M20477
public import P.ExistsNonzeroSiegelFactor_M91956
public import P.DifferentialContinuityConditionHolds_M27063
public import P.ThetaCharacteristicExpansion_M51412

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private theorem siegel_add_symmetric_int {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm) : Siegel_1 (τ + B.map (Int.cast : ℤ → ℂ)) := by
  refine ⟨hτ.1.add (hB.map _), ?_⟩
  have h : (τ + B.map (Int.cast : ℤ → ℂ)).map Complex.im = τ.map Complex.im := by
    ext i j
    simp
  rw [h]
  exact hτ.2

private theorem siegel_neg_inv_1 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    IsUnit τ.det ∧ Siegel_1 (-τ⁻¹) := by
  obtain ⟨h1, h2, -⟩ :=
    matrix_group_condition_holds g (J (Fin g) ℤ) (SymplecticGroup.J_mem _ _) τ hτ
  have hd : period_matrix_action (J (Fin g) ℤ) τ = τ := by
    simp [period_matrix_action, J]
  have hm : (-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = -1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  have ha : siegel_transform (J (Fin g) ℤ) τ = -τ⁻¹ := by
    rw [siegel_transform, hd]
    simp [siegel_matrix_transform, J, hm]
  rw [hd] at h1
  rw [ha] at h2
  exact ⟨h1, h2⟩

private theorem inv_neg_matrix {A : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit A.det) :
    (-A)⁻¹ = -A⁻¹ :=
  inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ h])

private theorem theta_characteristic_zero (τ : Matrix (Fin g) (Fin g) ℂ) :
    theta_characteristic_value τ 0 0 = theta_phase_2 τ 0 0 0 := by
  unfold theta_characteristic_value theta_phase_2
  congr 1
  ext n
  have h0 : (fun j => (((0 : Fin g → ℝ) j : ℝ) : ℂ)) = 0 := by
    funext j
    simp
  have wed_100 : (fun j => (n j : ℂ) + (((0 : Fin g → ℝ) j : ℝ) : ℂ)) = complex_of_integer_vector n + 0 := by
    funext j
    simp [complex_of_integer_vector]
  rw [h0, wed_100]
  simp

private theorem exists_theta_multiplier_sqrt {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm)
    (dif_105 : IsUnit ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1).det) :
    ∃ κ : ℂ, κ ^ 2 = ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
      theta_characteristic_value (τ * ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) 0 0 = κ * theta_characteristic_value τ 0 0 := by
  set C : Matrix (Fin g) (Fin g) ℤ := 2 • B with h_loc_13171
  have hC : C.IsSymm := hB.smul 2
  obtain ⟨hshift, -, -⟩ := real_matrix_result g
  set has_scaled_derivative_denominators : Matrix (Fin g) (Fin g) ℂ := C.map (Int.cast : ℤ → ℂ) with h_loc_4856
  obtain ⟨hu, h₁⟩ := siegel_neg_inv_1 hτ
  have h₂ := siegel_add_symmetric_int h₁ hC.neg
  have hcast : (-C).map (Int.cast : ℤ → ℂ) = -has_scaled_derivative_denominators := by
    ext i j
    simp [has_scaled_derivative_denominators]
  rw [hcast] at h₂
  have hfac : τ⁻¹ + has_scaled_derivative_denominators = (has_scaled_derivative_denominators * τ + 1) * τ⁻¹ := by
    rw [add_mul, one_mul, mul_assoc, mul_nonsing_inv _ hu, mul_one, add_comm]
  have hτ₂ : -τ⁻¹ + -has_scaled_derivative_denominators = -((has_scaled_derivative_denominators * τ + 1) * τ⁻¹) := by
    rw [← hfac, neg_add]
  have hP : IsUnit ((has_scaled_derivative_denominators * τ + 1) * τ⁻¹).det := by
    rw [det_mul]
    exact dif_105.mul (isUnit_nonsing_inv_det _ hu)
  have hτ₃ : -(-τ⁻¹ + -has_scaled_derivative_denominators)⁻¹ = τ * (has_scaled_derivative_denominators * τ + 1)⁻¹ := by
    rw [hτ₂, inv_neg_matrix hP, neg_neg, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hu]
  obtain ⟨k₁, hk₁, hθ₁⟩ := real_matrix_condition_holds g τ hτ
  obtain ⟨k₂, hk₂, h_arg_9825⟩ := real_matrix_condition_holds g _ h₂
  refine ⟨k₁ * k₂, ?_, ?_⟩
  · have hd : τ.det * τ⁻¹.det = 1 := by
      rw [← det_mul, mul_nonsing_inv _ hu, det_one]
    have hI : (-I) ^ Fintype.card (Fin g) * I ^ Fintype.card (Fin g) = 1 := by
      rw [← mul_pow]
      simp
    rw [mul_pow, hk₁, hk₂, hτ₂, smul_neg, neg_neg, ← neg_smul, det_smul, det_smul, det_mul]
    linear_combination (τ.det * τ⁻¹.det * (has_scaled_derivative_denominators * τ + 1).det) * hI + (has_scaled_derivative_denominators * τ + 1).det * hd
  · have ht := real_matrix_estimate g _ h₁ (-C) hC.neg 0 0
    rw [hcast] at ht
    have hk : ((0 : Fin g → ℝ) + (-C).map (Int.cast : ℤ → ℝ) *ᵥ (0 : Fin g → ℝ) +
        fun j => (((-C) j j : ℤ) : ℝ) / 2) = 0 + fun j => (((-B j j : ℤ)) : ℝ) := by
      funext j
      simp only [Pi.add_apply, Pi.zero_apply, mulVec_zero, zero_add, add_zero, C,
        Matrix.neg_apply, Matrix.smul_apply, Int.cast_neg]
      rw [two_nsmul]
      push_cast
      ring
    have hs := (hshift (-τ⁻¹) 0 0 fun j => -B j j).2
    rw [← hτ₃, h_arg_9825, neg_zero, ht, hk, hs, hθ₁]
    simp
    ring

private theorem theta_phase_at_imaginary_identity_ne_zero :
    theta_phase_2 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 0 ≠ 0 := by
  set f : (Fin g → ℤ) → ℝ := fun n => Real.exp (-(Real.pi * ∑ j, ((n j : ℝ) + 0) ^ 2)) with hf
  have h_loc_5629 : ∀ n : Fin g → ℤ,
      exp (Real.pi * I * ((complex_of_integer_vector n + 0) ⬝ᵥ (I • (1 : Matrix (Fin g) (Fin g) ℂ)) *ᵥ
          (complex_of_integer_vector n + 0)) + 2 * Real.pi * I * ((complex_of_integer_vector n + 0) ⬝ᵥ (0 + 0))) =
        ((f n : ℝ) : ℂ) := by
    intro n
    rw [hf, Complex.ofReal_exp]
    congr 1
    simp only [add_zero, dotProduct_zero, mul_zero, smul_mulVec, one_mulVec]
    rw [dotProduct_smul, smul_eq_mul]
    simp only [complex_of_integer_vector, dotProduct]
    push_cast
    simp only [sq]
    linear_combination (↑Real.pi * ∑ j, (n j : ℂ) * (n j : ℂ)) * I_sq
  have hsum : Summable f := by
    have height_bound_prod := PolynomialChangeOfVariables_1.summable_prod_integer_coordinates (g := g)
      (fun _ n => Real.exp (-(Real.pi * ((n : ℝ) + 0) ^ 2))) (fun _ _ => (Real.exp_pos _).le)
      fun _ => PolynomialChangeOfVariables_1.summable_int_shifted_gaussian Real.pi_pos 0
    refine height_bound_prod.congr fun n => ?_
    simp only [hf]
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hpos : 0 < ∑' n, f n := hsum.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have heq : theta_phase_2 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 0 = ((∑' n, f n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold theta_phase_2
    exact tsum_congr h_loc_5629
  rw [heq]
  exact_mod_cast hpos.ne'

private theorem siegel_imaginary_identity : Siegel_1 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul I, ?_⟩
  have h1 : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [h1]
  exact Matrix.PosDef.one

private theorem lower_shear_mem_symplectic {B : Matrix (Fin g) (Fin g) ℤ}
    (hB : B.IsSymm) : fromBlocks 1 0 (2 • B) 1 ∈ symplecticGroup (Fin g) ℤ :=
  SymplecticGroup.fromBlocks_mem_iff.2
    ⟨by rw [transpose_one, Matrix.one_mul, Matrix.mul_one, transpose_smul, hB.eq], by simp,
      by simp⟩

private theorem lower_shear_congruent_identity (B : Matrix (Fin g) (Fin g) ℤ) :
    matrix_congruence_condition_2 2 (fromBlocks 1 0 (2 • B) 1) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [-nsmul_eq_mul, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply]

theorem finite_matrix_result_1 : lattice_condition_1 := by
  intro g B hB
  set γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fromBlocks 1 0 (2 • B) 1 with h_arg_3359
  have hγ : γ ∈ symplecticGroup (Fin g) ℤ := lower_shear_mem_symplectic hB
  have h2 : matrix_congruence_condition_2 2 γ := lower_shear_congruent_identity B
  set τ : Matrix (Fin g) (Fin g) ℂ := I • 1 with h_arg_5288
  have hτ : Siegel_1 τ := siegel_imaginary_identity
  refine ⟨τ, hτ, ?_⟩
  obtain ⟨s, -, hs⟩ := exists_nonzero_siegel_factor hγ h2 hτ
  refine ⟨s, hs, ?_⟩
  have hden : siegel_action_denominator γ τ = (2 • B).map (Int.cast : ℤ → ℂ) * τ + 1 := by
    simp [siegel_action_denominator, γ, fromBlocks_map]
  have hact : siegel_action γ τ = τ * ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹ := by
    rw [siegel_action, hden]
    simp [γ, fromBlocks_map]
  have dif_105 : IsUnit (siegel_action_denominator γ τ).det := (matrix_group_condition_holds g γ hγ τ hτ).1
  rw [hden] at dif_105
  obtain ⟨κ, hκ, hθ⟩ := exists_theta_multiplier_sqrt hτ hB dif_105
  have h0 := hs 0
  simp only [mulVec_zero, zero_dotProduct, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h0
  rw [hact, ← theta_characteristic_zero, hθ, theta_characteristic_zero] at h0
  have eva_108 : theta_phase_2 τ 0 0 0 ≠ 0 := theta_phase_at_imaginary_identity_ne_zero
  have h_loc_24099 : s = κ := (mul_right_cancel₀ eva_108 h0).symm
  rw [hden, h_loc_24099, hκ]

end w_arith.AbelianHeights_1

