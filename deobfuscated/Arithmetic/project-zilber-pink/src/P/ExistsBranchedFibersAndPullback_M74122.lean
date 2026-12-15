import P.OneMatrixAction_M19561
set_option autoImplicit false
noncomputable section
namespace differential_continuity_condition.ControlledDifferentialFactorization
open Matrix Complex MvPolynomial SiegelGeometry differential_continuity_condition.is_regular_within_at

variable {g : ℕ} {W : Set (WittCoordinateLift g)} {Δ : Subgroup (GermExpressionBound g)}

section DifferentialExactness

variable {M : ℕ}

lemma local_period_constant (c : ℂ) : LocalInvariantPeriodFunction W Δ M 0 fun _ => c := by
  refine ⟨differentiableOn_const c, fun _ _ _ _ s _ => by simp, ‖c‖, fun τ _ => by simp⟩

lemma local_invariant_zero (k : ℕ) : LocalInvariantPeriodFunction W Δ M k fun _ => 0 := by
  refine ⟨differentiableOn_const 0, fun _ _ _ _ s _ => by simp, 0, fun τ _ => by simp⟩

lemma local_period_add {k : ℕ} {u v : WittCoordinateLift g → ℂ} (hu : LocalInvariantPeriodFunction W Δ M k u) (wed_100 : LocalInvariantPeriodFunction W Δ M k v) :
    LocalInvariantPeriodFunction W Δ M k fun τ => u τ + v τ := by
  obtain ⟨C₁, hC₁⟩ := hu.bdd
  obtain ⟨C₂, hC₂⟩ := wed_100.bdd
  refine ⟨hu.integral_of_derivation_valuation_bounds.add wed_100.integral_of_derivation_valuation_bounds, fun τ hτ τ' hτ' s h => ?_, C₁ + C₂, fun τ hτ => ?_⟩
  · rw [hu.inv τ hτ τ' hτ' s h, wed_100.inv τ hτ τ' hτ' s h]
    ring
  · calc ‖u τ + v τ‖ ≤ ‖u τ‖ + ‖v τ‖ := norm_add_le _ _
      _ ≤ C₁ * ‖number_field_evaluation_estimate M τ‖ ^ k + C₂ * ‖number_field_evaluation_estimate M τ‖ ^ k := add_le_add (hC₁ τ hτ) (hC₂ τ hτ)
      _ = (C₁ + C₂) * ‖number_field_evaluation_estimate M τ‖ ^ k := by ring

lemma local_invariant_period_function_mul {a b : ℕ} {u v : WittCoordinateLift g → ℂ} (hu : LocalInvariantPeriodFunction W Δ M a u) (wed_100 : LocalInvariantPeriodFunction W Δ M b v) :
    LocalInvariantPeriodFunction W Δ M (a + b) fun τ => u τ * v τ := by
  obtain ⟨C₁, hC₁⟩ := hu.bdd
  obtain ⟨C₂, hC₂⟩ := wed_100.bdd
  refine ⟨hu.integral_of_derivation_valuation_bounds.mul wed_100.integral_of_derivation_valuation_bounds, fun τ hτ τ' hτ' s h => ?_, C₁ * C₂, fun τ hτ => ?_⟩
  · rw [hu.inv τ hτ τ' hτ' s h, wed_100.inv τ hτ τ' hτ' s h]
    ring
  · calc ‖u τ * v τ‖ = ‖u τ‖ * ‖v τ‖ := norm_mul _ _
      _ ≤ (C₁ * ‖number_field_evaluation_estimate M τ‖ ^ a) * (C₂ * ‖number_field_evaluation_estimate M τ‖ ^ b) :=
        mul_le_mul (hC₁ τ hτ) (hC₂ τ hτ) (norm_nonneg _) ((norm_nonneg _).trans (hC₁ τ hτ))
      _ = C₁ * C₂ * ‖number_field_evaluation_estimate M τ‖ ^ (a + b) := by ring

end DifferentialExactness

section Line

variable {κ : Type}

def exists_branched_fibers_and_pullback (b : κ → ℕ) (u : κ → WittCoordinateLift g → ℂ) (τ : WittCoordinateLift g) : MvPolynomial κ ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval fun i => Polynomial.C (u i τ) * Polynomial.X ^ b i

lemma eval_weighted_substitution (b : κ → ℕ) (u : κ → WittCoordinateLift g → ℂ) (τ : WittCoordinateLift g) (P : MvPolynomial κ ℂ) (s : ℂ) :
    (exists_branched_fibers_and_pullback b u τ P).eval s = eval (fun i => s ^ b i * u i τ) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [exists_branched_fibers_and_pullback]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    simp only [exists_branched_fibers_and_pullback, aeval_X, eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring

lemma local_period_pullback_coeff {M : ℕ} {b : κ → ℕ} {u : κ → WittCoordinateLift g → ℂ}
    (hu : ∀ i, LocalInvariantPeriodFunction W Δ M (b i) (u i)) (P : MvPolynomial κ ℂ) (k : ℕ) :
    LocalInvariantPeriodFunction W Δ M k fun τ => (exists_branched_fibers_and_pullback b u τ P).coeff k := by
  induction P using MvPolynomial.induction_on generalizing k with
  | C a =>
    rcases k with _ | k
    · have h : (fun τ => (exists_branched_fibers_and_pullback b u τ (C a)).coeff 0) = fun _ => a := by
        funext τ
        simp [exists_branched_fibers_and_pullback]
      rw [h]
      exact local_period_constant a
    · have h : (fun τ => (exists_branched_fibers_and_pullback b u τ (C a)).coeff (k + 1)) = fun _ => 0 := by
        funext τ
        simp [exists_branched_fibers_and_pullback]
      rw [h]
      exact local_invariant_zero _
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add]
    exact local_period_add (hp k) (hq k)
  | mul_X p i hp =>
    have key : ∀ τ, (exists_branched_fibers_and_pullback b u τ (p * X i)).coeff k =
        if b i ≤ k then (exists_branched_fibers_and_pullback b u τ p).coeff (k - b i) * u i τ else 0 := by
      intro τ
      have h : exists_branched_fibers_and_pullback b u τ (p * X i) =
          exists_branched_fibers_and_pullback b u τ p * Polynomial.X ^ b i * Polynomial.C (u i τ) := by
        rw [map_mul]
        simp only [exists_branched_fibers_and_pullback, aeval_X]
        ring
      rw [h, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
      split_ifs <;> simp
    simp_rw [key]
    by_cases h : b i ≤ k
    · simp only [h, ↓reduceIte]
      have := local_invariant_period_function_mul (hp (k - b i)) (hu i)
      rwa [Nat.sub_add_cancel h] at this
    · simp only [h, ↓reduceIte]
      exact local_invariant_zero k

end Line

end differential_continuity_condition.ControlledDifferentialFactorization
