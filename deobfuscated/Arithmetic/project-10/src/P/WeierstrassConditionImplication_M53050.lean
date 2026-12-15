module
public import P.GaloisApproximationBound_M15497

@[expose] public section

namespace Corollaries_1

def weierstrass_curve_condition_5 : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 → ∃ (M : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2) (w : ℤ),
    1 ≤ M ∧ (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n = ((W.LFunction n : ℤ) : ℂ)) ∧
      (w = 1 ∨ w = -1) ∧ ∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
        f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ

def weierstrass_curve_condition_3 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ∃ (M : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2) (w : ℤ),
    1 ≤ M ∧ M ∣ 1728 * ∏ p ∈ W.Δ.natAbs.primeFactors, (if (p : ℤ) ∣ W.c₄ then p ^ 2 else p) ∧
      (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n = (((W.baseChange ℚ).LFunction n : ℤ) : ℂ)) ∧
      (w = 1 ∨ w = -1) ∧ ∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
        f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ

theorem weierstrass_condition_implication (h : weierstrass_curve_condition_5) : curve_polynomial_hypothesis := by
  intro W hW
  obtain ⟨M, f, w, hM, hq, hw, hf⟩ := h W hW
  refine ⟨M, f, hM, hq, ?_⟩
  rcases hw with rfl | rfl
  · exact ⟨1, by simpa using hf⟩
  · exact ⟨-1, by simpa using hf⟩

def weierstrass_curve_condition_8 : Prop :=
  sharp_szpiro_conjecture_4 → weierstrass_analytic_condition → weierstrass_analytic_condition_2 → two_cubic_hypothesis → weierstrass_l_series_condition_2 →
    curve_analytic_condition → elliptic_l_series_bound_1 → weierstrass_curve_condition_3 → curve_mvpolynomial_relation ∧ curve_mvpolynomial_identity

end Corollaries_1
