import P.Kappa31_M73054
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField w_arith

theorem uniform_parameter_bounds_mono_1 {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : uniform_parameter_bounds d ι κ n s k J₀ Q) (blo_104 : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : uniform_parameter_bounds d ι κ n s k J₁ Q₁ := by
  intro F _ _ hF J z ρ u g τ γ M hJ' hD hz hρ hu hM hMk
  have hQ' : (Q : ℝ) ≤ Q₁ := Nat.cast_le.2 hQ
  have hD0 : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    have h2 : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h1
    linarith [Real.log_nonneg h2]
  exact h F hF J z ρ u g τ γ M ((Nat.cast_le.2 blo_104).trans hJ')
    ((mul_le_mul_of_nonneg_right hQ' hD0).trans hD) hz
    (fun i => ⟨(hρ i).1, fun a => (mul_le_mul_of_nonneg_right hQ'
      (Real.log_nonneg (le_max_left _ _))).trans ((hρ i).2.1 a), (hρ i).2.2⟩) hu hM hMk

theorem finite_arithmetic_polynomial_result : fueter_polya_conjecture_1 := by
  intro B blockSize_1 hB hO d ι κ _ _ n s k h1 h2 h3 h4 h5 abv_100
  have hsq : k * k ≤ blockSize_1 k := by rw [← pow_two]; exact hO.1 k
  have h_le_515 : k ≤ blockSize_1 k := le_trans (Nat.le_mul_self k) hsq
  have hC := hB (ι × Fin d) (κ × Fin d) Unit n s (blockSize_1 k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h1 h3).trans hsq)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h2 h3).trans hsq)
    (by rw [Fintype.card_unit]; omega) h4 (h5.trans h_le_515) (abv_100.trans h_le_515)
  refine uniform_parameter_bounds_mono_1 (hO.2 d ι κ n s k _ _ h1 h2 h3 h4 h5 abv_100 hC) ?_ ?_
  · unfold kappa31_1
    nlinarith [Nat.zero_le (B (blockSize_1 k)), Nat.zero_le (blockSize_1 k)]
  · unfold kappa31_1
    nlinarith [Nat.zero_le (B (blockSize_1 k)), Nat.zero_le (blockSize_1 k)]

end ExplicitBounds_1.EffectiveSubspace_1
