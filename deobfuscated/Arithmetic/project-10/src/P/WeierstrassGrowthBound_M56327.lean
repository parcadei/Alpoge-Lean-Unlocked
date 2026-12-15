module
public import P.IterationBound_M55102

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def differential_order_bound_1 : ℕ := 35

def differential_growth_index (P : ℕ → ℕ) : ℕ := 104 * P 0 + 4

def genus_parameter_bound (g c : ℕ) : ℕ := g + 10 ^ 21 * (c + 1) + 16

def differential_threshold : ℕ := genus_parameter_bound differential_order_bound_1 (differential_growth_index iterated_elliptic_curve_count_bound)

noncomputable def weierstrass_growth_bound_1 (A n : ℕ) : ℝ := 1 / (6 * ((A : ℝ) + 1) * ((n : ℝ) + 1))

def differential_order_bound (A n : ℕ) : ℕ :=
  3 ^ (3 * ((A + 1) + 1 + (A + 1) ^ 2) + 6 +
    3 ^ 25 * (192 * 3 ^ 50 * (A + 1) ^ 2 * (n + 1) ^ 2) ^ (24 * (A + 1) * (n + 1)))

def derived_differential_bound (D : ℕ → ℕ) (n : ℕ) : ℕ := 320 * 3 ^ 44 * D n

def recursive_parameter_bound_1 (A : ℕ) (L : ℕ → ℕ → ℕ) (V : ℕ → ℕ) (r n : ℕ) : ℕ :=
  r.factorial * max (L A n * (6 * (A + 1) * (n + 1)) ^ r) (V n * (n + 4) ^ r)

def derivative_index : ℕ → ℕ → ℕ :=
  recursive_parameter_bound_1 differential_threshold differential_order_bound (derived_differential_bound iteration_bound)

def differential_constant : ℕ := 2 ^ 26

def rank_growth_bound (r n : ℕ) : ℕ := 3 * derivative_index r n

def differential_bound_condition_1 (C : ℕ) : Prop :=
  ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖(Complex.Gamma s)⁻¹‖ ≤ exp (C * (1 + |s.im|))

def curve_derivative_bound (C : ℕ) : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → has_fourier_coefficients f a →
    admissible_coefficients a → ∀ (σ : SL(2, ℤ)) (τ : ℍ), 2 ≤ τ.im →
      ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ‖ ≤ C * (M : ℝ) ^ 3 * exp (-τ.im / M)

def derivative_constant_bound (C : ℕ) : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → has_fourier_coefficients f a →
    admissible_coefficients a → l_series_condition_1 a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (C * (1 + |s.im| + log M))

def derivative_family_bound (L : ℕ → ℕ → ℕ) : Prop :=
  ∀ (A n : ℕ) (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G → (∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (A * (1 + |s.im| + m))) →
      ∀ s : ℂ, ‖s - 1‖ ≤ weierstrass_growth_bound_1 A n → ‖G s‖ ≤ L A n * exp (m / ((n : ℝ) + 1))

def derivative_majorant_condition (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → has_fourier_coefficients f a →
    admissible_coefficients a → l_series_condition_1 a G → cusp_form_condition f →
      ∀ s : ℂ, ‖s - 1‖ ≤ 1 / ((n : ℝ) + 4) → ‖G s‖ ≤ C n * (M : ℝ) ^ (1 / 4 + 1 / ((n : ℝ) + 1))

def uniform_weierstrass_bound (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (r n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ) (θ : ℝ), 1 ≤ M →
    has_fourier_coefficients f a → a 1 = 1 → admissible_coefficients a → l_series_condition_1 a G → BoundedAdjointLattice f G θ →
      ‖iteratedDeriv r G 1‖ ≤ C r n * (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1))

def uniform_constant_condition_1 (C : ℕ) : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ l : ℕ, l.Prime ∧ ¬ l ∣ M ∧ (l : ℝ) ≤ C * log (2 * M)

def curve_derivative_bound_family (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (r n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), cusp_form_matches_curve W L f →
    l_series_condition_1 (W.baseChange ℚ).LFunction G → BoundedAdjointLattice f G θ → ∀ Ω : ℝ,
      (Ω = real_curve_invariant (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) →
        ‖iteratedDeriv r G 1‖ ≤ C r n * (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1)) *
          complex_curve_height (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω

def curve_differentiability_condition : Prop := differential_bound_condition_1 differential_order_bound_1

def weierstrass_derivative_condition_1 : Prop :=
  ∀ P : ℕ → ℕ, continuous_chart_condition → continuous_derivative_condition_2 → upper_half_plane_mass_slash_equivariance → weierstrass_bound_condition P →
    curve_derivative_bound (differential_growth_index P)

def curve_differential_condition : Prop :=
  ∀ g c : ℕ, elliptic_series_condition_1 → curve_derivative_bound c → differential_bound_condition_1 g →
    derivative_constant_bound (genus_parameter_bound g c)

def curve_differential_bound : Prop := derivative_family_bound differential_order_bound

def curve_derivative_bound_1 : Prop :=
  ∀ D : ℕ → ℕ, elliptic_series_condition_1 → curve_measure_bound_3 D → differential_bound_condition_1 differential_order_bound_1 →
    derivative_majorant_condition (derived_differential_bound D)

def weierstrass_differential_condition_3 : Prop :=
  ∀ (A : ℕ) (L : ℕ → ℕ → ℕ) (V : ℕ → ℕ), derivative_constant_bound A → derivative_family_bound L →
    derivative_majorant_condition V → uniform_weierstrass_bound (recursive_parameter_bound_1 A L V)

def curve_derivative_condition : Prop := uniform_constant_condition_1 differential_constant

def uniform_derivative_condition : Prop :=
  ∀ C : ℕ → ℕ → ℕ, weierstrass_analytic_condition → admissible_weierstrass_coefficients → uniform_weierstrass_bound C → two_cubic_hypothesis →
    sharp_szpiro_conjecture → curve_derivative_bound_family (fun r n => 3 * C r n)

def differential_estimate_condition_2 : Prop :=
  Computable₂ differential_order_bound ∧ Computable₂ derivative_index ∧ Computable₂ rank_growth_bound

end Corollaries_1
