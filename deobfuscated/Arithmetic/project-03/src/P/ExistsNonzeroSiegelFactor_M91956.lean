module
public import P.SiegelFactorCondition_M49157
public import P.ComplexOfMulVec_M65156
public import P.MatrixGroupConditionHolds_M48801
public import P.DifferentialSubmoduleCriterion_M08474
public import P.ContinuousMatrixSpec_M50149

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private lemma complex_cast_half_of_even {u : Fin g → ℤ} (hu : ∀ i, 2 ∣ u i) :
    (fun i => ((u i : ℤ) : ℂ) / 2) = complex_of_integer_vector (fun i => u i / 2) := by
  ext i
  obtain ⟨k, hk⟩ := hu i
  simp only [complex_of_integer_vector, hk, Int.mul_ediv_cancel_left k two_ne_zero]
  push_cast
  ring

private lemma theta_phase_integer_characteristics (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ)
    (z : Fin g → ℂ) : theta_phase_2 τ (complex_of_integer_vector u) (complex_of_integer_vector v) z = theta_phase_2 τ 0 0 z := by
  have h1 := theta_phase_add_integer_left τ 0 (complex_of_integer_vector v) z u
  have h2 := theta_phase_integer_translation τ 0 0 z v
  rw [zero_add] at h1 h2
  rw [h1, h2, zero_dotProduct, mul_zero, Complex.exp_zero, one_mul]

private lemma two_dvd_lower_left_block {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : matrix_congruence_condition_2 2 γ) (i j : Fin g) : 2 ∣ γ.toBlocks₂₁ i j := by
  have := h (Sum.inr i) (Sum.inl j)
  simpa [toBlocks₂₁] using this

private lemma two_dvd_upper_right_block {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : matrix_congruence_condition_2 2 γ) (i j : Fin g) : 2 ∣ γ.toBlocks₁₂ i j := by
  have := h (Sum.inl i) (Sum.inr j)
  simpa [toBlocks₁₂] using this

private lemma matrix_congruence_of_mul {n m : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : matrix_congruence_condition_2 (n * m) γ) : matrix_congruence_condition_2 m γ := fun i j =>
  dvd_trans (by exact_mod_cast Dvd.intro_left n rfl) (h i j)

theorem exists_nonzero_siegel_factor {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h2 : matrix_congruence_condition_2 2 γ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) : ∃ s : ℂ, s ≠ 0 ∧ siegel_factor_condition γ τ s := by
  obtain ⟨s, hs0, hs⟩ := exists_nonzero_theta_multiplier matrix_group_condition_holds
    differential_submodule_criterion continuous_matrix_spec hγ hτ
  have hCD : ∀ i, 2 ∣ (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i := fun i => by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => (two_dvd_lower_left_block h2 i k).mul_right _
  have hAB : ∀ i, 2 ∣ (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i := fun i => by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => by
      simpa [transpose_apply] using (two_dvd_upper_right_block h2 i k).mul_left (γ.toBlocks₁₁ i k)
  have e1 : (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) =
      complex_of_integer_vector (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i / 2) := complex_cast_half_of_even hCD
  have e2 : (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) =
      complex_of_integer_vector (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i / 2) := complex_cast_half_of_even hAB
  refine ⟨s, hs0, fun z => ?_⟩
  have hz := hs z
  rw [e1, e2, theta_phase_integer_characteristics] at hz
  exact hz

theorem complex_linear_of_matrix_group (hF : complex_matrix_condition_1) :
    complex_linear_condition := by
  intro g
  obtain ⟨K, hK, hF'⟩ := hF g
  refine ⟨2 * K, by omega, fun γ hγ hcong τ hτ z => ?_⟩
  have hK' : matrix_congruence_condition_2 K γ := matrix_congruence_of_mul hcong
  have h2 : matrix_congruence_condition_2 2 γ := matrix_congruence_of_mul (by rwa [mul_comm] at hcong)
  obtain ⟨s, -, hs⟩ := exists_nonzero_siegel_factor hγ h2 hτ
  have hsq := hF' γ hγ hK' τ hτ s hs
  set q := z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (siegel_action_denominator γ τ)⁻¹ᵀ) *ᵥ z with hq
  have hθ : theta_phase_2 (siegel_action γ τ) 0 0 ((siegel_action_denominator γ τ)⁻¹ᵀ *ᵥ z) =
      s * theta_phase_2 τ 0 0 z * exp (Real.pi * I * q) := by
    rw [← hs z, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : exp (2 * Real.pi * I * q) = exp (Real.pi * I * q) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hθ, ← hsq, parabolic_lie_automorphism_exp_of_nilpotent_ad]
  ring

theorem complex_matrix_property_2 : complex_matrix_condition_17 := by
  intro hC hV g
  obtain ⟨K, hK, hV'⟩ := hV g
  refine ⟨2 * K, by omega, fun γ hγ hcong τ hτ s hs => ?_⟩
  have hK' : matrix_congruence_condition_2 K γ := matrix_congruence_of_mul hcong
  have h2 : matrix_congruence_condition_2 2 γ := matrix_congruence_of_mul (by rwa [mul_comm] at hcong)
  obtain ⟨c, hc⟩ := hC g γ hγ h2
  obtain ⟨τ₀, h_loc_6163, s₀, hs₀, h_arg_14129⟩ := hV' γ hγ hK'
  have dif_105 : (siegel_action_denominator γ τ₀).det ≠ 0 :=
    (matrix_group_condition_holds g γ hγ τ₀ h_loc_6163).1.ne_zero
  have hc₀ := hc τ₀ h_loc_6163 s₀ hs₀
  rw [h_arg_14129] at hc₀
  have hc1 : c = 1 := by
    have h0 : (c - 1) * (siegel_action_denominator γ τ₀).det = 0 := by linear_combination -hc₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right dif_105)
  rw [hc τ hτ s hs, hc1, one_mul]

end w_arith.AbelianHeights_1

