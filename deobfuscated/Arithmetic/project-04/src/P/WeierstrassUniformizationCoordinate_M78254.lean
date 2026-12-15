module

public import P.WeierstrassRepresentationSpace_M92196

@[expose] public section

namespace Corollaries_1

open Real Filter Topology WeierstrassCurve

noncomputable def period_invariant (L : PeriodPair) : ℂ := L.g₂ ^ 3 - 27 * L.g₃ ^ 2

def weierstrass_derivative_zero_locus : Prop :=
  ∀ L : PeriodPair, period_invariant L ≠ 0 ∧
    ∀ z ∉ L.lattice, (L.derivWeierstrassP z = 0 ↔ 2 * z ∈ L.lattice)

def weierstrass_meromorphic_bound : Prop := sharp_szpiro_conjecture_3 → weierstrass_derivative_zero_locus

def weierstrass_p_first_and_second_derivatives : Prop :=
  ∀ L : PeriodPair, ∀ z ∉ L.lattice, HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z ∧
    HasDerivAt L.derivWeierstrassP (6 * L.weierstrassP z ^ 2 - L.g₂ / 2) z

def weierstrass_character_condition : Prop :=
  ∀ L : PeriodPair, Tendsto (fun z => z ^ 2 * L.weierstrassP z) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun z => z ^ 3 * L.derivWeierstrassP z) (𝓝[≠] 0) (𝓝 (-2))

noncomputable def weierstrass_pair_value_1 (L : PeriodPair) (z w : ℂ) : ℂ :=
  (L.derivWeierstrassP z - L.derivWeierstrassP w) / (L.weierstrassP z - L.weierstrassP w)

def meromorphic_curve_condition : Prop :=
  ∀ (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w →
      L.weierstrassP (z + w) = weierstrass_pair_value_1 L z w ^ 2 / 4 - L.weierstrassP z - L.weierstrassP w

def weierstrass_meromorphic_condition_1 : Prop :=
  sharp_szpiro_conjecture_3 → weierstrass_p_first_and_second_derivatives → weierstrass_character_condition → meromorphic_curve_condition

def weierstrass_meromorphy_condition : Prop :=
  ∀ (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w → L.derivWeierstrassP (z + w) =
      -(L.derivWeierstrassP z + weierstrass_pair_value_1 L z w * (L.weierstrassP (z + w) - L.weierstrassP z))

def weierstrass_pole_condition_1 : Prop := weierstrass_p_first_and_second_derivatives → meromorphic_curve_condition → weierstrass_meromorphy_condition

noncomputable def weierstrass_uniformization_coordinate (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.weierstrassP z - W.b₂ / 12

noncomputable def weierstrass_period_function (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  (L.derivWeierstrassP z - W.a₁ * weierstrass_uniformization_coordinate W L z - W.a₃) / 2

def period_lattice_condition_2 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), is_period_pair W L →
    (∀ z ∉ L.lattice, W.toAffine.Nonsingular (weierstrass_uniformization_coordinate W L z) (weierstrass_period_function W L z)) ∧
    ∀ x y : ℂ, W.toAffine.Equation x y → ∃ z ∉ L.lattice, weierstrass_uniformization_coordinate W L z = x ∧ weierstrass_period_function W L z = y

def meromorphic_period_condition : Prop := sharp_szpiro_conjecture_3 → weierstrass_derivative_zero_locus → period_lattice_condition_2

def meromorphic_uniformization_condition : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w →
      weierstrass_uniformization_coordinate W L (z + w) = W.toAffine.addX (weierstrass_uniformization_coordinate W L z) (weierstrass_uniformization_coordinate W L w)
        (W.toAffine.slope (weierstrass_uniformization_coordinate W L z) (weierstrass_uniformization_coordinate W L w) (weierstrass_period_function W L z) (weierstrass_period_function W L w)) ∧
      weierstrass_period_function W L (z + w) = W.toAffine.addY (weierstrass_uniformization_coordinate W L z) (weierstrass_uniformization_coordinate W L w) (weierstrass_period_function W L z)
        (W.toAffine.slope (weierstrass_uniformization_coordinate W L z) (weierstrass_uniformization_coordinate W L w) (weierstrass_period_function W L z) (weierstrass_period_function W L w))

def weierstrass_periodicity_condition : Prop := meromorphic_curve_condition → weierstrass_meromorphy_condition → meromorphic_uniformization_condition

def weierstrass_derivative_condition : Prop :=
  sharp_szpiro_conjecture_3 → period_lattice_condition_2 → meromorphic_uniformization_condition → serre_uniformity_question_1

def meromorphic_uniformization_condition_2 : Prop :=
  ∀ (L : PeriodPair) (f g : ℂ → ℂ), Meromorphic f → Meromorphic g →
    (∀ l ∈ L.lattice, ∀ z, f (z + l) = f z) → (∀ l ∈ L.lattice, ∀ z, g (z + l) = g z) →
    (∀ z, meromorphicOrderAt g z ≠ ⊤) → (∀ z, meromorphicOrderAt g z ≤ meromorphicOrderAt f z) →
      ∃ c : ℂ, ∀ z, f =ᶠ[𝓝[≠] z] fun u => c * g u

def parameter_fiber_polynomial_elimination : Prop :=
  ∀ (L : PeriodPair) (z : ℂ),
    (z ∈ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = ((-3 : ℤ) : WithTop ℤ)) ∧
    (z ∉ L.lattice → 2 * z ∈ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = 1) ∧
    (2 * z ∉ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = 0)

def weierstrass_expansion_condition : Prop := weierstrass_derivative_zero_locus → weierstrass_p_first_and_second_derivatives → parameter_fiber_polynomial_elimination

def period_representatives (L L' : PeriodPair) (s : Finset ℂ) : Prop :=
  L.lattice ≤ L'.lattice ∧ (∀ t ∈ s, t ∈ L'.lattice ∧ t ∉ L.lattice) ∧
    (∀ t ∈ s, ∀ t' ∈ s, t - t' ∈ L.lattice → t = t') ∧
    ∀ z ∈ L'.lattice, z ∈ L.lattice ∨ ∃ t ∈ s, z - t ∈ L.lattice

def period_representatives_card_succ_mul_mem : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), period_representatives L L' s →
    ∀ x ∈ L'.lattice, ((s.card : ℂ) + 1) * x ∈ L.lattice

def weierstrass_scaling_condition : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), period_representatives L L' s → Even s.card → ∀ z ∉ L'.lattice,
    L.derivWeierstrassP z * ∏ t ∈ s, L.derivWeierstrassP (z + t) =
      (∏ t ∈ s, L.derivWeierstrassP t) * L'.derivWeierstrassP z

def weierstrass_meromorphicity_condition : Prop :=
  meromorphic_uniformization_condition_2 → parameter_fiber_polynomial_elimination → weierstrass_character_condition → period_representatives_card_succ_mul_mem → weierstrass_scaling_condition

def weierstrass_uniformity_condition_2 : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), 2 * a ∈ L.lattice → 2 * b ∈ L.lattice → a ∉ L.lattice →
    b ∉ L.lattice → a + b ∉ L.lattice → ∀ z : ℂ, 2 * z ∉ L.lattice →
      L.derivWeierstrassP z * L.derivWeierstrassP (z + a) * L.derivWeierstrassP (z + b) *
        L.derivWeierstrassP (z + (a + b)) = period_invariant L

def weierstrass_arithmetic_reduction : Prop :=
  sharp_szpiro_conjecture_3 → weierstrass_derivative_zero_locus → weierstrass_p_first_and_second_derivatives → weierstrass_character_condition → meromorphic_uniformization_condition_2 →
    parameter_fiber_polynomial_elimination → weierstrass_uniformity_condition_2

def finite_product_condition : Prop :=
  period_representatives_card_succ_mul_mem → weierstrass_scaling_condition → weierstrass_uniformity_condition_2 → weierstrass_representation_uniformity_condition

def weierstrass_meromorphic_condition_3 : Prop :=
  ∀ (L : PeriodPair) (p : ℕ) (t : ℂ), p.Prime → t ∉ L.lattice → (p : ℂ) * t ∈ L.lattice →
    ∃ L' : PeriodPair, ∀ z, z ∈ L'.lattice ↔ ∃ k : ℤ, z - k * t ∈ L.lattice

def weierstrass_meromorphic_condition_5 : Prop :=
  ∀ (L : PeriodPair) (c : ℂ), c ≠ 0 → ∃ L' : PeriodPair, (∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice) ∧
    period_invariant L' = c ^ 12 * period_invariant L

def period_torsion_invariant_factorization : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 →
    is_period_pair W L → p.Prime → 3 ≤ p → addOrderOf T = p →
      ∃ L' : PeriodPair, (∀ ω ∈ L'.lattice, (p : ℂ) * ω ∈ L.lattice) ∧
        period_invariant L' * torsion_point_invariant W p T = W.Δ

def meromorphic_uniformization_condition_1 : Prop := serre_uniformity_question_1 → weierstrass_representation_uniformity_condition → weierstrass_meromorphic_condition_3 → period_torsion_invariant_factorization

def period_uniformization_hypothesis : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℂ) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    addOrderOf T = p → 1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖torsion_point_invariant W p T‖

def weierstrass_meromorphic_extension_condition : Prop :=
  sharp_szpiro_conjecture_4 → period_torsion_invariant_factorization → lattice_discriminant_norm_bound → sharp_szpiro_conjecture → period_uniformization_hypothesis

def period_pair_compatibility : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    ∃ s : Finset W.toAffine.Point, (∀ T, T ∈ s ↔ addOrderOf T = p) ∧ s.card = p ^ 2 - 1 ∧
      (p : ℂ) ^ 12 * ∏ T ∈ s, twoCubic_1 W (T.xRep 0) ^ 2 = W.Δ ^ (p ^ 2 - 1)

def period_meromorphic_condition : Prop :=
  sharp_szpiro_conjecture_4 → serre_uniformity_question_1 → weierstrass_representation_uniformity_condition → weierstrass_meromorphic_condition_5 → period_pair_compatibility

def meromorphic_weierstrass_condition_1 : Prop := period_uniformization_hypothesis → period_pair_compatibility → torsion_invariant_product_condition

end Corollaries_1
