module
public import P.ExistsAnnihilatorModPrincipal_M62182
public import P.FinitePrimeConditionOfWeierstrass_M83014

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def l_series_condition_1 (a : ℕ → ℤ) (G : ℂ → ℂ) : Prop :=
  Differentiable ℂ G ∧ ∀ s : ℂ, 2 < s.re → G s = LSeries (fun n => (a n : ℂ)) s

def cusp_form_condition {M : ℕ} (f : CuspForm (Gamma0 M) 2) : Prop :=
  ∃ w : ℤˣ, ∀ τ τ' : ℍ, (M : ℂ) * τ * τ' = -1 → f τ' = ((w : ℤ) : ℂ) * M * (τ : ℂ) ^ 2 * f τ

def BoundedAdjointLattice {M : ℕ} (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ) : Prop :=
  (θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) ∨ (θ = 1 / 4 ∧ cusp_form_condition f)

open scoped Classical in
noncomputable def point_height_1 (W : WeierstrassCurve ℚ) (P : W.toAffine.Point) : ℝ :=
  limUnder atTop fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m

open scoped Classical in
noncomputable def point_family_regulator (W : WeierstrassCurve ℚ) {k : ℕ} (P : Fin k → W.toAffine.Point) : ℝ :=
  (Matrix.of fun i j => (point_height_1 W (P i + P j) - point_height_1 W (P i) - point_height_1 W (P j)) / 2).det

open scoped Classical in
noncomputable def weierstrass_conductor (W : WeierstrassCurve ℚ) : ℕ :=
  Nat.card (AddCommGroup.torsion W.toAffine.Point)

open scoped Classical in
def elliptic_l_series_bound_1 : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), cusp_form_matches_curve W L f →
    l_series_condition_1 (W.baseChange ℚ).LFunction G → BoundedAdjointLattice f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C * (M : ℝ) ^ (1 / 2 + θ + δ) * real_curve_invariant (W.map (Int.castRingHom ℝ)) *
          point_family_regulator (W.baseChange ℚ) P

def weierstrass_l_series_condition : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), cusp_form_matches_curve W L f →
    l_series_condition_1 (W.baseChange ℚ).LFunction G → BoundedAdjointLattice f G θ →
    ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ n : ℕ, (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p r) → n ≠ 0 →
        (n : ℝ) ≤ C * (M : ℝ) ^ (1 / 2 + θ + δ)

open scoped Classical in
def curve_lseries_coefficient_condition : Prop :=
  ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), cusp_form_matches_curve W L f →
    l_series_condition_1 (W.baseChange ℚ).LFunction G → BoundedAdjointLattice f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      real_curve_invariant (W.map (Int.castRingHom ℝ)) * point_family_regulator (W.baseChange ℚ) P ≤
        ‖iteratedDeriv k G 1‖ / k.factorial * (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2 →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, point_height_1 (W.baseChange ℚ) (Q i) ≤ C * (M : ℝ) ^ (1 / 2 + θ + δ)

open scoped Classical in
def weierstrass_l_series_condition_2 : Prop :=
  ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      c * log (complex_curve_height (W.map (Int.castRingHom ℂ))) ^ k ≤ point_family_regulator (W.baseChange ℚ) P

def curve_lseries_compatibility : Prop := SmoothHypersurfaceEstimates → elliptic_l_series_bound_1 ∧ weierstrass_l_series_condition ∧ curve_lseries_coefficient_condition ∧ weierstrass_l_series_condition_2

def elliptic_series_condition_1 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → has_fourier_coefficients f a →
    (∃ G, l_series_condition_1 a G) ∧ ∀ G, l_series_condition_1 a G → ∀ s : ℂ,
      MellinConvergent (fun t : ℝ => f (ofComplex (Complex.I * t))) s ∧
      G s = (2 * π : ℂ) ^ s / Complex.Gamma s * mellin (fun t : ℝ => f (ofComplex (Complex.I * t))) s

def admissible_growth_function : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → has_fourier_coefficients f a →
    admissible_coefficients a → ∀ (σ : SL(2, ℤ)) (τ : ℍ), 2 ≤ τ.im →
      ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ‖ ≤ C * (M : ℝ) ^ 3 * exp (-τ.im / M)

def number_field_ideal_condition_12 : Prop := continuous_chart_condition → continuous_derivative_condition_2 → upper_half_plane_mass_slash_equivariance → elliptic_uniformization_condition → admissible_growth_function

def elliptic_l_series_bound : Prop :=
  ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖(Complex.Gamma s)⁻¹‖ ≤ exp (C * (1 + |s.im|))

def curve_lseries_condition : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → has_fourier_coefficients f a →
    admissible_coefficients a → l_series_condition_1 a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (C * (1 + |s.im| + log M))

def weierstrass_l_series_hypothesis : Prop := elliptic_series_condition_1 → admissible_growth_function → elliptic_l_series_bound → curve_lseries_condition

def weierstrass_l_series_principle : Prop :=
  ∀ A δ : ℝ, 0 < δ → ∃ C ρ : ℝ, 0 < ρ ∧ ∀ (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G →
    (∀ s : ℂ, 1 < s.re → G s ≠ 0) → (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (A * (1 + |s.im| + m))) →
      ∀ s : ℂ, ‖s - 1‖ ≤ ρ → ‖G s‖ ≤ C * exp (δ * m)

def elliptic_l_series_condition : Prop :=
  ∀ (r : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ)
    (θ : ℝ), 1 ≤ M → has_fourier_coefficients f a → a 1 = 1 → admissible_coefficients a → l_series_condition_1 a G →
    BoundedAdjointLattice f G θ → ‖iteratedDeriv r G 1‖ ≤ C * (M : ℝ) ^ (θ + δ)

def curve_lseries_bound_1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C ρ : ℝ, 0 < ρ ∧ ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ),
    1 ≤ M → has_fourier_coefficients f a → admissible_coefficients a → l_series_condition_1 a G → cusp_form_condition f →
      ∀ s : ℂ, ‖s - 1‖ ≤ ρ → ‖G s‖ ≤ C * (M : ℝ) ^ (1 / 4 + δ)

def weierstrass_l_series_bound : Prop := elliptic_series_condition_1 → is_dedekind_bound → curve_lseries_bound_1

def curve_lseries_hypothesis : Prop := curve_lseries_condition → weierstrass_l_series_principle → curve_lseries_bound_1 → elliptic_l_series_condition

def weierstrass_lseries_condition : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M l : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M →
    weierstrass_coefficient_condition_1 W a → has_fourier_coefficients f a → l_series_condition_1 a G → l.Prime → ¬ l ∣ M → ¬ (l : ℤ) ∣ W.Δ →
      ∃ γ ∈ Gamma0 M, ((l + 1 - frobenius_trace W l : ℤ) : ℂ) * G 1 = integral_fourier_series a (γ • I) - integral_fourier_series a I

def curve_lseries_bound_condition : Prop := elliptic_series_condition_1 → weierstrass_period_condition_1 → weierstrass_lseries_condition

def elliptic_l_series_condition_2 : Prop :=
  ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∃ l : ℕ, l.Prime ∧ ¬ l ∣ M ∧ (l : ℝ) ≤ C * log (2 * M)

def curve_lseries_estimate : Prop :=
  weierstrass_analytic_condition → admissible_weierstrass_coefficients → weierstrass_analytic_condition_1 → weierstrass_analytic_condition_2 → analytic_uniformization_condition_1 → weierstrass_lseries_condition →
    elliptic_l_series_condition_2 → elliptic_l_series_condition → sharp_szpiro_conjecture_5 → weierstrass_l_series_condition

def elliptic_l_series_condition_1 : Prop :=
  ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm → 0 < μ →
    (∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ ∑ i, ∑ j, B i j * v i * v j) →
      ∃ U : GL (Fin k) ℤ, ∏ l, ∑ i, ∑ j, B i j * U l i * U l j ≤ (4 / 3) ^ (k * (k - 1) / 2) * B.det

open scoped Classical in
def l_series_weierstrass_condition : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W → ∃ (A B : ℤ)
    (e : (W.baseChange ℚ).toAffine.Point ≃+ weierstrass_model A B), weierstrass_invariant A B ≠ 0 ∧ szpiro_pair_condition A B ∧
      c * log (complex_curve_height (W.map (Int.castRingHom ℂ))) ≤ weierstrass_height_1 A B ∧
      ∀ P, point_height_1 (W.baseChange ℚ) P = binary_map_height (e P)

def curve_lseries_bound : Prop := finite_place_order_hypothesis → weierstrass_polynomial_condition → l_series_weierstrass_condition

def curve_l_series_condition : Prop :=
  l_series_weierstrass_condition → elliptic_curve_condition_1 → uniform_nontorsion_height_lower_bound → elliptic_l_series_condition_1 → weierstrass_l_series_condition_2

def curve_lseries_analytic_condition : Prop :=
  weierstrass_analytic_condition → admissible_weierstrass_coefficients → weierstrass_analytic_condition_2 → elliptic_l_series_condition → sharp_szpiro_conjecture_5 →
    l_series_weierstrass_condition → uniform_weierstrass_torsion_card_bound → weierstrass_l_series_condition_2 → elliptic_l_series_bound_1

def curve_lseries_convergence : Prop :=
  elliptic_l_series_bound_1 → two_cubic_hypothesis → l_series_weierstrass_condition → elliptic_curve_condition_1 → uniform_nontorsion_height_lower_bound → elliptic_l_series_condition_1 →
    curve_lseries_coefficient_condition

end Corollaries_1
