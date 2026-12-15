module
public import P.BoundedAdjointLattice_M95141

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def curve_linear_independence_bound : Prop :=
  ∀ (r : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), cusp_form_matches_curve W L f →
    l_series_condition_1 (W.baseChange ℚ).LFunction G → BoundedAdjointLattice f G θ → ∀ Ω : ℝ,
      (Ω = real_curve_invariant (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) →
        ‖iteratedDeriv r G 1‖ ≤
          C * (M : ℝ) ^ (θ + δ) * complex_curve_height (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω

def weierstrass_independence_condition_3 : Prop :=
  weierstrass_analytic_condition → admissible_weierstrass_coefficients → elliptic_l_series_condition → two_cubic_hypothesis → sharp_szpiro_conjecture → curve_linear_independence_bound

def curve_linear_independence_1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2), cusp_form_matches_curve W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ period_pair_condition_1 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        period_vanishing_order (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C * (M : ℝ) ^ (1 + δ) * complex_curve_height (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def weierstrass_independence_hypothesis : Prop :=
  weierstrass_analytic_condition → admissible_weierstrass_coefficients → analytic_uniformization_condition_1 → analytic_weierstrass_condition_1 → elliptic_uniformization_condition →
    sharp_szpiro_condition_1 → curve_linear_independence_1

open scoped Classical in
def curve_linear_independence_condition : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, point_height_1 (W.baseChange ℚ) (Q i) ≤ C * point_family_regulator (W.baseChange ℚ) P

def weierstrass_linear_relation_condition : Prop :=
  l_series_weierstrass_condition → elliptic_curve_condition_1 → uniform_nontorsion_height_lower_bound → elliptic_l_series_condition_1 → curve_linear_independence_condition

open scoped Classical in
def weierstrass_height_independence_condition : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 → 1 ≤ weierstrass_conductor W ∧
    (∀ P : W.toAffine.Point, Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop
      (nhds (point_height_1 W P))) ∧
    ∀ x y h, (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point).naiveHeight =
      log (max |(x.num : ℝ)| x.den)

def curve_span_condition : Prop :=
  ∀ (W : WeierstrassCurve ℝ) (L : PeriodPair) (Ω : ℝ), is_period_pair (W.map Complex.ofRealHom) L →
    (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) →
      real_curve_invariant W = if 0 < W.Δ then 2 * |Ω| else |Ω|

def weierstrass_period_condition : Prop := sharp_szpiro_conjecture_3 → sharp_szpiro_conjecture_2 → curve_span_condition

open scoped Classical in
def weierstrass_independence_condition : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, 1 ≤ C ∧ ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ B : ℝ), cusp_form_matches_curve W L f →
    l_series_condition_1 (W.baseChange ℚ).LFunction G → BoundedAdjointLattice f G θ →
    B = C * (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) →
      (∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2 ≤
          B * real_curve_invariant (W.map (Int.castRingHom ℝ)) * point_family_regulator (W.baseChange ℚ) P) ∧
      (G 1 ≠ 0 → ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) ∧
        ∀ s : ℚ, G 1 = s * Ω → ∀ n : ℕ, n ≠ 0 →
          (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p s) → (n : ℝ) ≤ B)

def weierstrass_independence_condition_2 : Prop :=
  weierstrass_analytic_condition → admissible_weierstrass_coefficients → weierstrass_analytic_condition_1 → weierstrass_analytic_condition_2 → analytic_uniformization_condition_1 → weierstrass_lseries_condition →
    elliptic_l_series_condition_2 → elliptic_l_series_condition → sharp_szpiro_conjecture_5 → l_series_weierstrass_condition → uniform_weierstrass_torsion_card_bound → weierstrass_l_series_condition_2 →
      weierstrass_independence_condition

def weierstrass_linear_independence_condition : Prop := SmoothHypersurfaceEstimates → weierstrass_independence_condition ∧ curve_linear_independence_condition

end Corollaries_1
