module

public import P.EliminationOfContinuousPolynomials_M21670

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

private lemma regularity_const_mul {g : ℕ} (a : ℂ) {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : matrix_function_regularity F) : matrix_function_regularity (fun τ => a * F τ) :=
  fun τ hτ D => (hF τ hτ D).const_mul a

private lemma mem_period_set_of_siegel {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    τ ∈ period_matrix_set g := by
  have hT : τᵀ = τ := hτ.1
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hT]
    ext i j
    simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private lemma twisted_period_family_continuous_on (hG : derivation_divergence_regularity) {g M : ℕ}
    (σ : Der_100 g M ≃ Der_100 g M) (ζ : Der_100 g M → ℂ)
    (s : Der_100 g M ⊕ Frame g M) :
    matrix_function_regularity (fun τ => twisted_period_family σ ζ τ s) ∧
      ContinuousOn (fun τ => twisted_period_family σ ζ τ s) (period_matrix_set g) := by
  rcases s with c | f
  · obtain ⟨h₁, h₂⟩ := (hG g M).1 (σ c)
    exact ⟨regularity_const_mul (ζ c) h₁, continuousOn_const.mul h₂⟩
  · obtain ⟨h₁, h₂⟩ := (hG g M).2 (fun s => σ (f s))
    exact ⟨regularity_const_mul (∏ s, ζ (f s)) h₁, continuousOn_const.mul h₂⟩

theorem continuous_multivariate_polynomial_condition : continuous_evaluation_of_continuous_derivative := by
  intro hG hP g M σ ζ G
  have h := (hP g (Der_100 g M ⊕ Frame g M) (fun s τ => twisted_period_family σ ζ τ s)
    (twisted_period_family_continuous_on hG σ ζ) G).2
  exact h.mono fun τ hτ => mem_period_set_of_siegel hτ

end w_arith.AbelianHeights_1
