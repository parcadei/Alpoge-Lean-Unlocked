module
public import P.WeierstrassGrowthBound_M56327
public import P.CombinedIterationBound_M18188
public import P.WeierstrassBound_M21419
public import P.GaloisApproximationBound_M15497

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def independence_threshold : ℕ := 128

def degree_size_bound (d s k : ℕ) : ℕ := 2 ^ (k * (k - 1) / 2) * (d * s) ^ k

def quadratic_scale_independence_bound (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (t r k n : ℕ) : ℕ :=
  C r (2 * n + 1) * t ^ 2 * P (2 * n + 1) * R k

def linear_independence_bound (m l : ℕ) (C : ℕ → ℕ → ℕ) (P : ℕ → ℕ) (n : ℕ) : ℕ :=
  96 * m * l * (n + 1) ^ 2 * C 0 (4 * n + 3) * P (4 * n + 3)

def triangular_pow_mul_specialized_degree_factor (S : ℕ → ℕ → ℕ → ℕ) (d k n : ℕ) : ℕ :=
  2 ^ (k * (k - 1) / 2) * S k 0 n * (2 * d) ^ (k - 1)

def degree_weight_bound (d k : ℕ) : ℕ := 2 ^ (k * (k - 1) / 2) * (2 * d) ^ (k - 1)

def linear_independence_bound_4 (m l : ℕ) (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (t r k n : ℕ) : ℕ :=
  1 + quadratic_scale_independence_bound C P R t r k n + linear_independence_bound m l C P n

def derived_independence_bound (D : ℕ → ℕ) (n : ℕ) : ℕ := D n * (2 ^ 12 * 3 ^ 3) ^ 3

def independence_rank_bound (S : ℕ → ℕ → ℕ → ℕ) (r k n : ℕ) : ℕ := S r k n * (2 ^ 12 * 3 ^ 3) ^ 2

def independence_bound_transform (K : ℕ → ℕ) : ℕ → ℕ := degree_size_bound (weierstrass_search_bound (K 49)) independence_threshold

def independence_bound_1 (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  quadratic_scale_independence_bound derivative_index (iterated_parameter_bound K) (independence_bound_transform K) (elliptic_height_bound (K 49))

def independence_size_bound (K : ℕ → ℕ) : ℕ → ℕ :=
  linear_independence_bound measure_scale_5 differential_constant derivative_index (iterated_parameter_bound K)

def independence_pair_bound (K : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  triangular_pow_mul_specialized_degree_factor (independence_bound_1 K) (weierstrass_search_bound (K 49))

def independence_degree_bound_1 (K : ℕ → ℕ) : ℕ → ℕ := degree_weight_bound (weierstrass_search_bound (K 49))

def independence_triple_bound (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  linear_independence_bound_4 measure_scale_5 differential_constant derivative_index (iterated_parameter_bound K) (independence_bound_transform K)
    (elliptic_height_bound (K 49))

def independence_height_bound (K : ℕ → ℕ) : ℕ → ℕ := derived_independence_bound (computable_bound_transform_1 K)

def independence_family_bound (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := independence_rank_bound (independence_bound_1 K)

open scoped Classical in
def uniform_independence_bound_2 (C : ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W → ∃ (A B : ℤ)
    (e : (W.baseChange ℚ).toAffine.Point ≃+ weierstrass_model A B), weierstrass_invariant A B ≠ 0 ∧ szpiro_pair_condition A B ∧
      log (complex_curve_height (W.map (Int.castRingHom ℂ))) ≤ C * weierstrass_height_1 A B ∧
      ∀ P, point_height_1 (W.baseChange ℚ) P = binary_map_height (e P)

open scoped Classical in
def indexed_independence_bound (C : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      log (complex_curve_height (W.map (Int.castRingHom ℂ))) ^ k ≤ C k * point_family_regulator (W.baseChange ℚ) P

open scoped Classical in
def uniform_independence_estimate (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), cusp_form_matches_curve W L f →
    l_series_condition_1 (W.baseChange ℚ).LFunction G → BoundedAdjointLattice f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C r k n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1)) *
          real_curve_invariant (W.map (Int.castRingHom ℝ)) * point_family_regulator (W.baseChange ℚ) P

def has_independence_size_bound (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), cusp_form_matches_curve W L f →
    l_series_condition_1 (W.baseChange ℚ).LFunction G → BoundedAdjointLattice f G θ →
    ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ m : ℤ, x = m * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ m : ℕ, (∀ p : ℕ, p.Prime → p ∣ m → (padicValNat p m : ℤ) ≤ padicValRat p r) → m ≠ 0 →
        (m : ℝ) ≤ C n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1))

open scoped Classical in
def has_independence_pair_bound (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), cusp_form_matches_curve W L f →
    l_series_condition_1 (W.baseChange ℚ).LFunction G → BoundedAdjointLattice f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      real_curve_invariant (W.map (Int.castRingHom ℝ)) * point_family_regulator (W.baseChange ℚ) P ≤
        ‖iteratedDeriv k G 1‖ / k.factorial * (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2 →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, point_height_1 (W.baseChange ℚ) (Q i) ≤ C k n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1))

open scoped Classical in
def has_independence_degree_bound (C : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, point_height_1 (W.baseChange ℚ) (Q i) ≤ C k * point_family_regulator (W.baseChange ℚ) P

open scoped Classical in
def has_independence_triple_bound (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ B : ℝ), cusp_form_matches_curve W L f →
    l_series_condition_1 (W.baseChange ℚ).LFunction G → BoundedAdjointLattice f G θ →
    B = C r k n * (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + 1 / ((n : ℝ) + 1)) *
      (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1)) →
      (∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2 ≤
          B * real_curve_invariant (W.map (Int.castRingHom ℝ)) * point_family_regulator (W.baseChange ℚ) P) ∧
      (G 1 ≠ 0 → ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ m : ℤ, x = m * Ω) ∧
        ∀ s : ℚ, G 1 = s * Ω → ∀ m : ℕ, m ≠ 0 →
          (∀ p : ℕ, p.Prime → p ∣ m → (padicValNat p m : ℤ) ≤ padicValRat p s) → (m : ℝ) ≤ B)

def has_independence_height_bound (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), cusp_form_matches_curve W L f ∧
      weierstrass_conductor_1 W ∣ M ∧ M ∣ 2 ^ 12 * 3 ^ 3 * weierstrass_conductor_1 W ∧ 1 ≤ c ∧
      period_pair_condition_1 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      period_vanishing_order (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ C n * (weierstrass_conductor_1 W : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))

open scoped Classical in
def has_independence_family_bound (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (G : ℂ → ℂ) (θ : ℝ), W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    l_series_condition_1 (W.baseChange ℚ).LFunction G →
    (θ = 1 / 4 ∨ θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C r k n * (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1)) *
          real_curve_invariant (W.map (Int.castRingHom ℝ)) * point_family_regulator (W.baseChange ℚ) P

def weierstrass_linear_independence_1 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) →
    uniform_independence_estimate (independence_bound_1 K) ∧ has_independence_size_bound (independence_size_bound K) ∧
      has_independence_pair_bound (independence_pair_bound K) ∧ indexed_independence_bound (independence_bound_transform K)

def curve_linear_relation_condition : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) →
    has_independence_triple_bound (independence_triple_bound K) ∧ has_independence_degree_bound (independence_degree_bound_1 K)

def curve_span_condition_1 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) → curve_polynomial_hypothesis →
    has_independence_height_bound (independence_height_bound K) ∧ has_independence_family_bound (independence_family_bound K)

def curve_independence_condition : Prop := finite_place_order_hypothesis → weierstrass_polynomial_condition → uniform_independence_bound_2 independence_threshold

def curve_independence_estimate : Prop :=
  ∀ d s : ℕ, uniform_independence_bound_2 s → elliptic_curve_condition_1 → weierstrass_constant_condition (1 / (d : ℝ)) → elliptic_l_series_condition_1 →
    indexed_independence_bound (degree_size_bound d s)

def curve_rank_condition : Prop :=
  ∀ (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (s t : ℕ), weierstrass_analytic_condition → admissible_weierstrass_coefficients →
    weierstrass_analytic_condition_2 → uniform_weierstrass_bound C → szpiro_index_bound_condition P → uniform_independence_bound_2 s →
    weierstrass_level_condition_1 t → indexed_independence_bound R → uniform_independence_estimate (quadratic_scale_independence_bound C P R t)

def independence_estimate_condition : Prop :=
  ∀ (m l : ℕ) (C : ℕ → ℕ → ℕ) (P : ℕ → ℕ), weierstrass_analytic_condition → admissible_weierstrass_coefficients → weierstrass_analytic_condition_1 →
    weierstrass_analytic_condition_2 → uniform_curve_bound_condition m → weierstrass_lseries_condition → uniform_constant_condition_1 l →
    uniform_weierstrass_bound C → szpiro_index_bound_condition P → has_independence_size_bound (linear_independence_bound m l C P)

def linear_independence_condition_11 : Prop :=
  ∀ (S : ℕ → ℕ → ℕ → ℕ) (d s : ℕ), uniform_independence_estimate S → two_cubic_hypothesis → uniform_independence_bound_2 s →
    elliptic_curve_condition_1 → weierstrass_constant_condition (1 / (d : ℝ)) → elliptic_l_series_condition_1 →
    has_independence_pair_bound (triangular_pow_mul_specialized_degree_factor S d)

def curve_independence_condition_1 : Prop :=
  ∀ d s : ℕ, uniform_independence_bound_2 s → elliptic_curve_condition_1 → weierstrass_constant_condition (1 / (d : ℝ)) → elliptic_l_series_condition_1 →
    has_independence_degree_bound (degree_weight_bound d)

def uniform_independence_condition_2 : Prop :=
  ∀ (m l : ℕ) (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (s t : ℕ), weierstrass_analytic_condition → admissible_weierstrass_coefficients →
    weierstrass_analytic_condition_1 → weierstrass_analytic_condition_2 → uniform_curve_bound_condition m → weierstrass_lseries_condition → uniform_constant_condition_1 l →
    uniform_weierstrass_bound C → szpiro_index_bound_condition P → uniform_independence_bound_2 s → weierstrass_level_condition_1 t →
    indexed_independence_bound R → has_independence_triple_bound (linear_independence_bound_4 m l C P R t)

def finite_independence_condition : Prop :=
  ∀ (D : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ), sharp_szpiro_conjecture_4 → weierstrass_analytic_condition → weierstrass_uniformity →
    weierstrass_analytic_condition_2 → weierstrass_height_condition_4 → curve_measure_bound_family D → uniform_independence_estimate S →
    curve_polynomial_hypothesis → has_independence_height_bound (derived_independence_bound D) ∧
      has_independence_family_bound (independence_rank_bound S)

def curve_basis_condition : Prop :=
  ∀ K : ℕ → ℕ, Computable K →
    Computable (fun p : ℕ × ℕ × ℕ => independence_bound_1 K p.1 p.2.1 p.2.2) ∧
    Computable (independence_size_bound K) ∧ Computable₂ (independence_pair_bound K) ∧
    Computable (independence_bound_transform K) ∧ Computable (independence_degree_bound_1 K) ∧
    Computable (fun p : ℕ × ℕ × ℕ => independence_triple_bound K p.1 p.2.1 p.2.2) ∧
    Computable (independence_height_bound K) ∧
    Computable (fun p : ℕ × ℕ × ℕ => independence_family_bound K p.1 p.2.1 p.2.2)

end Corollaries_1
