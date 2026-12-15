module
public import P.WeierstrassConditionImplication_M53050
public import P.CurveLinearIndependenceCondition_M91306
public import P.WeierstrassRepresentationSpace_M92196
public import P.NumberFieldDedekindDomainCondition_M27679

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 w_arith.erdos_szemeredi_conjecture_1 Real Module NumberField Height UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def sizeRoot_1 (ε K : ℝ) (N : ℕ) : ℝ :=
  6 * (K * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))

def szpiro_condition_5 : Prop :=
  ∀ (M : ℕ) (w : ℍ → ℂ), 1 ≤ M → upper_half_plane_function_condition w → (∀ τ : ℍ, w (modular_matrix_2 M • τ) = w τ) →
    ∀ (m : ℕ) (γ : Fin m → SL(2, ℤ)), ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ)}.Countable →
      (m : ℝ) ≤ 200 * (M : ℝ) ^ 2 * log (2 * M)

def exists_period_pair_with_log_bound : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ),
    W.Δ ≠ 0 → is_period_pair (W.map (Int.castRingHom ℂ)) L → 1 ≤ M → weierstrass_coefficient_condition_1 W a →
    has_fourier_coefficients f a → ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ 200000 * log (2 * M) ∧ period_pair_condition_1 (Gamma0 M) a c L

def cusp_form_size_bound_of_admissible_coeffs : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → has_fourier_coefficients f a → admissible_coefficients a →
    cusp_form_size f ≤ 10 * M * (1 + log M) ^ 4

def period_vanishing_order_bound : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    cusp_form_matches_curve W L f → ∃ c D : ℕ, 1 ≤ c ∧ period_pair_condition_1 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      period_vanishing_order (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ 10 ^ 14 * M * (1 + log M) ^ 6 * complex_curve_height (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def weierstrass_size_twelfth_root_bound : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt_1 ε K → ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    IsGloballyMinimal_1 W →
      complex_curve_height (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) ≤ sizeRoot_1 ε K (weierstrass_conductor_1 W)

def szpiro_condition_6 : Prop :=
  weierstrass_curve_condition_3 → ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt_1 ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
      ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), cusp_form_matches_curve W L f ∧
        M ∣ 1728 * weierstrass_conductor_1 W ∧ 1 ≤ c ∧ period_pair_condition_1 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        period_vanishing_order (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ 10 ^ 18 * weierstrass_conductor_1 W * (9 + log (weierstrass_conductor_1 W)) ^ 6 *
          sizeRoot_1 ε K (weierstrass_conductor_1 W) ^ 2

def cusp_form_derivative_bound_at_one : Prop :=
  ∀ (r M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → has_fourier_coefficients f a →
    admissible_coefficients a → l_series_condition_1 a G → cusp_form_condition f → ‖iteratedDeriv r G 1‖ ≤
      r.factorial * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) * (1 + log M) ^ (r + 1)

def szpiro_condition_1 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → has_fourier_coefficients f a →
    admissible_coefficients a → l_series_condition_1 a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (100 * (1 + |s.im| + log M))

def factorial_exponential_size_budget (r n : ℕ) : ℕ :=
  r.factorial * (1000 * (n + 1)) ^ r * 3 ^ ((10 ^ 20 * (n + 1) ^ 2) ^ (2000 * (n + 1)))

def entire_derivative_bound_at_one : Prop :=
  ∀ (r n : ℕ) (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G → (∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (100 * (1 + |s.im| + m))) →
      ‖iteratedDeriv r G 1‖ ≤ factorial_exponential_size_budget r n * exp (m / (n + 1))

def cusp_form_approximation {M : ℕ} (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (r : ℕ) (B : ℝ) : Prop :=
  (cusp_form_condition f ∧ B = r.factorial * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) * (1 + log M) ^ (r + 1)) ∨
    ((∀ s : ℂ, 1 < s.re → G s ≠ 0) ∧ ∃ n : ℕ, B = factorial_exponential_size_budget r n * (M : ℝ) ^ (1 / (n + 1) : ℝ))

def point_height_bound_in_terms_of_regulator : Prop :=
  ∀ (ε K c : ℝ) (t : ℕ), 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt_1 ε K → 0 < c →
    (∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → szpiro_pair_condition A B → ∀ P : weierstrass_model A B, ¬ IsOfFinAddOrder P →
      c * weierstrass_height_1 A B ≤ binary_map_height P) →
    (∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ s : Finset (weierstrass_model A B), (∀ P ∈ s, IsOfFinAddOrder P) →
      s.card ≤ t) →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
      (r k : ℕ) (B : ℝ), cusp_form_matches_curve W L f → l_series_condition_1 (W.baseChange ℚ).LFunction G →
      cusp_form_approximation f G r B → ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2 ≤
          3 * (t : ℝ) ^ 2 * (4 / 3) ^ (k * k) * (2 / c) ^ k * B * sizeRoot_1 ε K (weierstrass_conductor_1 W) *
            real_curve_invariant (W.map (Int.castRingHom ℝ)) * point_family_regulator (W.baseChange ℚ) P ∧
        ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
          Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧ ∀ i,
            point_height_1 (W.baseChange ℚ) (Q i) ≤
              (4 / 3) ^ (k * k) * (2 / c) ^ (k - 1) * point_family_regulator (W.baseChange ℚ) P

def period_ratio_numerator_bound : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt_1 ε K →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (B : ℝ),
      cusp_form_matches_curve W L f → l_series_condition_1 (W.baseChange ℚ).LFunction G → cusp_form_approximation f G 0 B →
      ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ s : ℚ, G 1 = s * Ω → G 1 ≠ 0 →
        |(s.num : ℝ)| ≤ 10 ^ 9 * (1 + log M) ^ 3 * B * sizeRoot_1 ε K (weierstrass_conductor_1 W)

def szpiro_condition_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    ¬ mod_prime_surjectivity W p → arithmetic_height (jInv_1 W) ≤ 2 / (p + 1) * ht (jInv_1 W) + 40

def szpiro_bound_condition_4 : Prop :=
  (∀ (d : ℕ) (A : ℝ), EtaleSolution d (1 / 500) A → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 13 ≤ p → ¬ mod_prime_surjectivity W p →
      ht (jInv_1 W) ≤ 100 * elliptic_curve_height W + 50 * |A| * (1 + log |(discr F : ℝ)|) + 3000) ∧
  ∀ K : ℕ, 1 ≤ K → NaturalInequalityAt_1 (1 / 500) K → ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 →
    IsCoprime W.Δ W.c₄ → 3 ^ 350 * K ^ 7 ≤ weierstrass_conductor_1 W → p.Prime → 13 ≤ p →
      mod_prime_surjectivity (W.baseChange ℚ) p

def szpiro_height_bound_2 (d : ℕ) (ε : ℝ) (e H : ℕ) (C : ℝ) : Prop :=
  ∃ (G : MvPolynomial (Fin 5 × Fin 2) ℤ) (e' : ℕ), e' ≤ e ∧ binary_form_degree_condition G e' ∧
    ∑ m ∈ G.support, (G.coeff m).natAbs ≤ H ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin 5 → Fin 2 → F, pair_family_condition x →
      MvPolynomial.aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (permuted_coordinate_product x) ≤ pair_family_height_1 x + ε * pair_family_height x + log |(discr F : ℝ)| + C

def sharp_szpiro_condition_5 : Prop :=
  ∀ (ε C : ℝ) (e H : ℕ), 0 < ε → ε ≤ 1 / 10 ^ 4 → (∀ d ≤ 24, szpiro_height_bound_2 d ε e H C) →
    ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ G.IsWeightedHomogeneous ![2, 3, 4] w ∧
      w ≤ 2400 * e ∧ ∑ m ∈ G.support, (G.coeff m).natAbs ≤ (H + 2) ^ 600 * (e + 2) ^ (10 ^ 5 * (e + 1)) ∧
      ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b →
        MvPolynomial.eval ![x, y, a] G ≠ 0 →
          (1 - 6000 * ε) * ((1 / 2) * log (max |(x : ℝ)| 1) +
            (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2))) ≤
            log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + |C| + 200

end Corollaries_1
