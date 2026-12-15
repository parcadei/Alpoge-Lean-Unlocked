module
public import P.ExistsAnnihilatorModPrincipal_M62182
public import P.ModularMatrix_M26446
public import P.CurveLinearIndependenceCondition_M91306

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

def iteration_bound (n : ℕ) : ℕ := (2 * (n + 1)) ^ 2 ^ (n + 1)

def elliptic_growth_bound (C : ℕ → ℕ) (n : ℕ) : ℕ := C (2 * n + 1) ^ 2

def curve_count_bound (S C : ℕ → ℕ) (n : ℕ) : ℕ := 64 * S (4 * n + 3) * C (4 * n + 3)

def iterated_elliptic_curve_count_bound : ℕ → ℕ := curve_count_bound (elliptic_growth_bound iteration_bound) iteration_bound

def weierstrass_measure_index : ℕ := 46176 ^ 3 + 7749120 ^ 2

def curve_measure_cutoff (C : ℕ) : ℕ := 2 * (Nat.log 2 C + 1) + 90

def measure_scale_5 : ℕ := 60 * (16 * curve_measure_cutoff weierstrass_measure_index)

def scaled_quadratic_mul_odd_eval (c : ℕ) (P : ℕ → ℕ) (n : ℕ) : ℕ := 2560 * c ^ 2 * (n + 1) ^ 2 * P (2 * n + 1)

def arithmetic_growth_function : ℕ → ℕ := scaled_quadratic_mul_odd_eval measure_scale_5 iterated_elliptic_curve_count_bound

def curve_measure_bound_3 (C : ℕ → ℕ) : Prop :=
  ∀ n m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C n * (m : ℝ) ^ (1 / ((n : ℝ) + 1))

def curve_measure_majorant (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → has_fourier_coefficients f a → admissible_coefficients a →
    ∀ Y : ℝ, 0 < Y → upper_half_plane_mass f (exists_annihilator_mod_principal 1 Y) ≤ ENNReal.ofReal (C n * Y ^ (-1 - 1 / ((n : ℝ) + 1)))

def weierstrass_bound_condition (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → has_fourier_coefficients f a → admissible_coefficients a →
    cusp_form_size f ≤ C n * (M : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))

def curve_volume_bound (C : ℕ) : Prop :=
  ∃ (u : Fin 2 → ℂ → ℂ) (b : Fin 2 → ℕ → ℤ),
    (∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ => (b i n : ℂ) * q ^ n) (u i q)) ∧
    (∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), u i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * u i (Function.Periodic.qParam 1 τ)) ∧
    (∀ i, ∀ Y : ℝ, 0 < Y → Y ≤ 1 → ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖u i q‖ ≤ C / Y ^ 12) ∧
    ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * u 0 q ^ (k : ℕ) * u 1 q ^ (D - k) = 0}.Countable

def curve_measure_bound_1 (C : ℕ) : Prop :=
  ∀ (M : ℕ) (w : ℍ → ℂ), 1 ≤ M → upper_half_plane_function_condition w →
    (∀ τ : ℍ, w (modular_matrix_2 M • τ) = w τ) → ∀ (m : ℕ) (γ : Fin m → SL(2, ℤ)),
      ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ)}.Countable →
        (m : ℝ) ≤ C * (M : ℝ) ^ 2 * log (2 * M)

def curve_measure_constant (C : ℕ) : Prop :=
  ∀ (M : ℕ) (w w' : ℍ → ℂ), 1 ≤ M → upper_half_plane_function_condition w → upper_half_plane_function_condition w' →
    (∀ τ : ℍ, w (modular_matrix_2 M • τ) = w τ) → (∀ τ : ℍ, w' (modular_matrix_2 M • τ) = w' τ) →
    ∀ (ι : Type) [Fintype ι] (γ : ι → SL(2, ℤ)),
      (∀ i j, i ≠ j → {τ : ℍ | w (γ i • τ) = w (γ j • τ) ∧ w' (γ i • τ) = w' (γ j • τ)}.Countable) →
        (Fintype.card ι : ℝ) ≤ C * (M : ℝ) ^ 2 * log (2 * M)

def curve_integral_bound (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M N : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → is_period_pair (W.map (Int.castRingHom ℂ)) L → 1 ≤ N → M ∣ N →
    weierstrass_coefficient_condition_1 W a → has_fourier_coefficients f a → ∀ (t : ℕ) (δ : Fin t → SL(2, ℤ)), (∀ i, δ i ∈ Gamma1 N) →
      (∀ i j, integral_fourier_series a (δ i • I) - integral_fourier_series a (δ j • I) ∈ L.lattice → i = j) →
        (t : ℝ) ≤ C * log (2 * N)

def uniform_curve_bound_condition (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → is_period_pair (W.map (Int.castRingHom ℂ)) L → 1 ≤ M →
    weierstrass_coefficient_condition_1 W a → has_fourier_coefficients f a →
      ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ C * log (2 * M) ∧ period_pair_condition_1 (Gamma0 M) a c L

def curve_measure_estimate_family (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    cusp_form_matches_curve W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ period_pair_condition_1 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        period_vanishing_order (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C n * (M : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) *
          complex_curve_height (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def curve_measure_bound_family (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    cusp_form_matches_curve W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ period_pair_condition_1 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        period_vanishing_order (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C n * (M : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))

def curve_measure_condition_1 : Prop := curve_measure_bound_3 iteration_bound

def curve_volume_condition_1 : Prop :=
  ∀ C : ℕ → ℕ, continuous_chart_condition → curve_measure_bound_3 C → curve_measure_majorant (elliptic_growth_bound C)

def curve_measurability_condition : Prop :=
  ∀ S C : ℕ → ℕ, curve_measure_majorant S → continuous_derivative_condition_2 → cusp_form_mass_sum_bound → curve_measure_bound_3 C →
    weierstrass_bound_condition (curve_count_bound S C)

def curve_volume_condition : Prop := curve_volume_bound weierstrass_measure_index

def curve_measure_estimate : Prop :=
  ∀ C₁ : ℕ, 1 ≤ C₁ → ∀ (M m : ℕ) (Y A₀ A₁ : ℝ), 1 ≤ M →
    1 / (8 * (M : ℝ) ^ 2) ≤ Y → Y ≤ 1 / (4 * (M : ℝ) ^ 2) →
    (∀ D : ℕ, 1 ≤ D → 2 * π * (((m * (D + 1)) / 2 : ℕ) : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - 2 * Y) ≤
      A₀ + D * (2 * log (C₁ / Y ^ 12) + 24 * Y * log (1 / (M * Y))) + A₁ * log (D + 1)) →
    (m : ℝ) ≤ curve_measure_cutoff C₁ * (M : ℝ) ^ 2 * log (2 * M)

def curve_integrability_condition : Prop :=
  ∀ C : ℕ, 1 ≤ C → meromorphic_weierstrass_condition → meromorphic_weierstrass_condition_3 → curve_volume_bound C → meromorphic_weierstrass_condition_2 →
    modular_relation_vanishing → curve_measure_estimate → curve_measure_bound_1 (curve_measure_cutoff C)

def curve_measure_condition : Prop := ∀ C : ℕ, curve_measure_bound_1 C → curve_measure_constant C

def weierstrass_measure_condition_1 : Prop :=
  ∀ C : ℕ, curve_measure_constant C → elliptic_curve_bound → gamma_one_coset_lower_bound → weierstrass_pole_condition_3 → weierstrass_integral_q_expansion →
    weierstrass_period_condition_1 → curve_integral_bound (16 * C)

def curve_measure_bound : Prop :=
  ∀ C : ℕ, curve_integral_bound C → curve_analytic_condition_1 → weierstrass_period_condition_1 → uniform_curve_bound_condition (60 * C)

def curve_measure_bound_2 : Prop :=
  ∀ (c : ℕ) (P : ℕ → ℕ), weierstrass_analytic_condition → admissible_weierstrass_coefficients → uniform_curve_bound_condition c → analytic_weierstrass_condition_1 →
    weierstrass_bound_condition P → sharp_szpiro_condition_1 → curve_measure_estimate_family (scaled_quadratic_mul_odd_eval c P)

end Corollaries_1
