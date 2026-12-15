module
public import P.PrescribedLocalFactors_M01398

@[expose] public section

namespace Corollaries_1

open NumberField Module IsDedekindDomain

def complex_curve_relation {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ) : Prop :=
  ∃ L₁ L₂ : PeriodPair, is_period_pair (W₁.map σ) L₁ ∧ is_period_pair (W₂.map σ) L₂ ∧
    ∀ ω ∈ L₁.lattice, α * ω ∈ L₂.lattice

def weierstrass_parameter_algebraicity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ),
    W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → complex_curve_relation W₁ W₂ σ α → IsAlgebraic ℚ α

def weierstrass_local_factor_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ)
    (τ : ℂ ≃+* ℂ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → complex_curve_relation W₁ W₂ σ α →
      complex_curve_relation W₁ W₂ ((τ : ℂ →+* ℂ).comp σ) (τ α)

def scalar_galois_action_on_torsion_1 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, torsion_basis_condition_1 W p e ∧ ∀ σ, ∃ c : ZMod p, ∀ v, galois_action_on_points W σ (e v) = e (c • v)

def prime_bound_of_scalar_torsion_action : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → p.Prime → (p : 𝓞 F) ∈ v.asIdeal →
      v.valuation F (jInv_1 W) ≤ 1 → scalar_galois_action_on_torsion_1 W p →
      p ≤ 144 * finrank ℚ F + 1

def curve_relation_of_nonequivalence : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 →
    p.Prime → 144 * 480 * finrank ℚ F + 1 < p → embedded_tuple_valuation_approximation W₁ W₂ p → ¬ weierstrass_curve_equivalence W₁ W₂ →
      (weierstrass_curve_condition_1 W₁ → mod_prime_surjectivity W₁ p) → weierstrass_curve_relation W₁ W₂

def weierstrass_reduction_1 : Prop :=
  sharp_szpiro_conjecture_4 → sharp_szpiro_conjecture_3 → prime_bound_of_scalar_torsion_action → curve_relation_of_nonequivalence

end Corollaries_1
