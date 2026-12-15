module

public import P.ComplexMatrixDimension_M50626
import P.ExistsNonzeroSiegelFactor_M91956

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private lemma congruent_mod_two_of_mod_four {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : matrix_congruence_condition_2 4 γ) : matrix_congruence_condition_2 2 γ := fun i j =>
  dvd_trans ⟨2, by norm_num⟩ (h i j)

private lemma siegel_factor_sq_of_level_four (hC : complex_matrix_condition_14) (hV : exists_siegel_factor_sq_eq_det)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (h4 : matrix_congruence_condition_2 4 γ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) {s : ℂ}
    (hs : siegel_factor_condition γ τ s) : s ^ 2 = (siegel_action_denominator γ τ).det := by
  obtain ⟨c, hc⟩ := hC g γ hγ (congruent_mod_two_of_mod_four h4)
  obtain ⟨τ₀, h_loc_6163, s₀, hs₀, h_arg_14129⟩ := hV g γ hγ h4
  have dif_105 : (siegel_action_denominator γ τ₀).det ≠ 0 :=
    (matrix_group_condition_holds g γ hγ τ₀ h_loc_6163).1.ne_zero
  have hc₀ := hc τ₀ h_loc_6163 s₀ hs₀
  rw [h_arg_14129] at hc₀
  have hc1 : c = 1 := by
    have h0 : (c - 1) * (siegel_action_denominator γ τ₀).det = 0 := by linear_combination -hc₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right dif_105)
  rw [hc τ hτ s hs, hc1, one_mul]

theorem complex_matrix_property : complex_matrix_projection_condition := by
  intro hC hV g γ hγ h4 τ hτ z
  obtain ⟨s, -, hs⟩ := exists_nonzero_siegel_factor hγ (congruent_mod_two_of_mod_four h4) hτ
  have hsq := siegel_factor_sq_of_level_four hC hV hγ h4 hτ hs
  set q := z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (siegel_action_denominator γ τ)⁻¹ᵀ) *ᵥ z
  have hθ : theta_phase_2 (siegel_action γ τ) 0 0 ((siegel_action_denominator γ τ)⁻¹ᵀ *ᵥ z) =
      s * theta_phase_2 τ 0 0 z * Complex.exp (Real.pi * I * q) := by
    rw [← hs z, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Complex.exp (2 * Real.pi * I * q) = Complex.exp (Real.pi * I * q) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hθ, ← hsq, parabolic_lie_automorphism_exp_of_nilpotent_ad]
  ring

end w_arith.AbelianHeights_1
