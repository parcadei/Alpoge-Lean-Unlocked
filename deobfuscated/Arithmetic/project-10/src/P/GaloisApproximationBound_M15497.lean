module
public import P.ModularMatrix_M26446
public import P.BoundedAdjointLattice_M95141

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def galois_approximation_bound (a : ℕ → ℤ) (M : ℕ) : Prop := ∃ f : CuspForm (Gamma0 M) 2, has_fourier_coefficients f a

def integer_sequence_condition_1 (a : ℕ → ℤ) (M : ℕ) : Prop :=
  1 ≤ M ∧ galois_approximation_bound a M ∧ ∀ p : ℕ, p.Prime → p ∣ M → ¬ galois_approximation_bound a (M / p)

def weierstrass_height_condition_4 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M : ℕ), W.Δ ≠ 0 → weierstrass_coefficient_condition_1 W a → integer_sequence_condition_1 a M →
    M ∣ 2 ^ 12 * 3 ^ 3 * weierstrass_conductor_1 W

def curve_polynomial_hypothesis : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 → ∃ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M ∧
    has_fourier_coefficients f W.LFunction ∧ cusp_form_condition f

def curve_mvpolynomial_relation : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), cusp_form_matches_curve W L f ∧
      weierstrass_conductor_1 W ∣ M ∧ M ∣ 2 ^ 12 * 3 ^ 3 * weierstrass_conductor_1 W ∧ 1 ≤ c ∧
      period_pair_condition_1 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      period_vanishing_order (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ C * (weierstrass_conductor_1 W : ℝ) ^ (2 + δ)

open scoped Classical in
def curve_mvpolynomial_identity : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (G : ℂ → ℂ) (θ : ℝ), W.Δ ≠ 0 →
    IsGloballyMinimal_1 W → l_series_condition_1 (W.baseChange ℚ).LFunction G →
    (θ = 1 / 4 ∨ θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C * (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + θ + δ) * real_curve_invariant (W.map (Int.castRingHom ℝ)) *
          point_family_regulator (W.baseChange ℚ) P

def weierstrass_polynomial_identity_7 : Prop := SmoothHypersurfaceEstimates → curve_polynomial_hypothesis → curve_mvpolynomial_relation ∧ curve_mvpolynomial_identity

def curve_polynomial_bound_1 : Prop :=
  ∀ (M N : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → 1 ≤ N → has_fourier_coefficients f a →
    (∀ γ ∈ Gamma0 N, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f) → galois_approximation_bound a N

def weierstrass_uniformity : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → has_fourier_coefficients f a → a 1 ≠ 0 →
    cusp_form_condition f → integer_sequence_condition_1 a M

def curve_coordinate_condition : Prop :=
  ∀ N p : ℕ, p.Prime → Gamma0 (p * N) ⊔ Subgroup.zpowers (modular_matrix_2 N) = Gamma0 N

def curve_polynomial_conclusion : Prop :=
  ∀ (a : ℕ → ℤ) (M p : ℕ) (e : ℤ), p.Prime → integer_sequence_condition_1 a M →
    (∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) → ¬ p ∣ M

def weierstrass_polynomial_bound : Prop := curve_polynomial_bound_1 → curve_coordinate_condition → gamma_zero_prime_power_coset_permutation → curve_polynomial_conclusion

def prime_sq_not_dvd_level_of_eigenrelation : Prop :=
  ∀ (a : ℕ → ℤ) (M p : ℕ) (e : ℤ), p.Prime → integer_sequence_condition_1 a M → e ≠ 0 → (∀ n, a (p * n) = e * a n) →
    ¬ p ^ 2 ∣ M

def weierstrass_modular_condition : Prop := curve_polynomial_bound_1 → curve_coordinate_condition → prime_sq_not_dvd_level_of_eigenrelation

noncomputable def twisted_series (a : ℕ → ℤ) (h : ℕ) (x : ZMod h) (τ : ℍ) : ℂ :=
  ∑' n : ℕ, if (n : ZMod h) = x then (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n else 0

def exists_cusp_form_of_square_dvd_level : Prop :=
  ∀ (a : ℕ → ℤ) (M h : ℕ) (x : ZMod h), 1 ≤ M → h ^ 2 ∣ M → galois_approximation_bound a M →
    ∃ g : CuspForm (Gamma1 M) 2, (g : ℍ → ℂ) = twisted_series a h x

noncomputable def residue_series (a : ℕ → ℤ) (M h : ℕ) [NeZero h] (t : ZMod h) : ℍ → ℂ :=
  ∑ x : (ZMod h)ˣ, ∑ k : ZMod h, ((h : ℂ)⁻¹ * ZMod.stdAddChar (-(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k))) •
    twisted_series a h x ∣[(2 : ℤ)] (modular_matrix_2 (M / h) ^ k.val)

def curve_elimination_condition : Prop :=
  ∀ (a : ℕ → ℤ) (M h : ℕ) [NeZero h], 1 ≤ M → h ^ 3 ∣ M → galois_approximation_bound a M →
    (∀ (x : ZMod h) (k n : ℕ), (n : ZMod h) ≠ x →
      (qExpansion 1 (twisted_series a h x ∣[(2 : ℤ)] (modular_matrix_2 (M / h) ^ k))).coeff n = 0) ∧
    ∀ t : ZMod h, ∃ g : CuspForm (Gamma0 M) 2, (g : ℍ → ℂ) = residue_series a M h t

def weierstrass_polynomial_relation_6 : Prop := exists_cusp_form_of_square_dvd_level → curve_elimination_condition

def curve_multivariate_condition : Prop :=
  ∀ (a : ℕ → ℤ) (M h l : ℕ) [NeZero h] (e : ℤ) (t : ZMod h), 1 ≤ M → h ^ 3 ∣ M → galois_approximation_bound a M →
    l.Prime → ¬ l ∣ h → (∀ n, a (l * n) = e * a n - if l ∣ n ∧ ¬ l ∣ M then l * a (n / l) else 0) →
      ∀ n, (qExpansion 1 (residue_series a M h t)).coeff (l * n) =
        e * (qExpansion 1 (residue_series a M h t)).coeff n -
          if l ∣ n ∧ ¬ l ∣ M then l * (qExpansion 1 (residue_series a M h t)).coeff (n / l) else 0

def weierstrass_polynomial_condition_6 : Prop := curve_elimination_condition → curve_multivariate_condition

def curve_mvpolynomial_bound : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M p α : ℕ) [NeZero (p ^ α)], W.Δ ≠ 0 → weierstrass_coefficient_condition_1 W a →
    integer_sequence_condition_1 a M → p.Prime → 1 ≤ α → (p ^ α) ^ 3 ∣ M → ∃ t : (ZMod (p ^ α))ˣ,
      twisted_series a (p ^ α) 1 ∣[(2 : ℤ)] modular_matrix_2 (M / p ^ α) =
        ZMod.stdAddChar (t : ZMod (p ^ α)) • twisted_series a (p ^ α) 1

def weierstrass_polynomial_criterion_6 : Prop :=
  curve_elimination_condition → curve_multivariate_condition → curve_polynomial_conclusion → prime_sq_not_dvd_level_of_eigenrelation → prime_dvd_level_of_coeff_recurrence → curve_polynomial_bound_1 →
    curve_coordinate_condition → curve_mvpolynomial_bound

def curve_mvpolynomial_vanishing : Prop :=
  ∀ (M : ℕ) (g : ModularForm (Gamma1 M) 4), 5 ≤ M → ∃ (A B : MvPolynomial (Fin 3) ℂ) (k : ℕ),
    A.IsWeightedHomogeneous ![4, 6, 4] k ∧ B.IsWeightedHomogeneous ![4, 6, 4] (k + 4) ∧
    (∃ τ : ℍ, MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, level_modular_function M τ] A ≠ 0) ∧
    ∀ τ : ℍ, MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, level_modular_function M τ] A * g τ =
      MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, level_modular_function M τ] B

def weierstrass_polynomial_estimate_2 : Prop := level_slash_stabilizer_condition → curve_mvpolynomial_vanishing

def curve_polynomial_condition_2 : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (M h : ℕ) [NeZero h], h ∣ M → 2 < M / h → ∃ (b : ℕ → ℤ) (r : ℕ → ZMod h → ℚ),
    (∀ τ : ℍ, HasSum (fun n : ℕ => (b n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (κ * level_modular_function M τ)) ∧
    ∀ i : ℕ, i.Coprime h → ∀ τ : ℍ, HasSum (fun n : ℕ => (∑ d : ZMod h, (r n (i * d) : ℂ) *
      ZMod.stdAddChar d) * Function.Periodic.qParam h τ ^ n)
        (κ * (level_modular_function M ∣[(4 : ℤ)] (modular_matrix_2 (M / h) ^ i)) τ)

def curve_mvpolynomial_compatibility : Prop :=
  ∀ (M h : ℕ) [NeZero h] (g : CuspForm (Gamma1 M) 2) (b : ℕ → ℤ) (t : ZMod h), h ∣ M → 4 < M / h →
    g ≠ 0 → (∀ n, (qExpansion 1 g).coeff n = b n) →
    (g : ℍ → ℂ) ∣[(2 : ℤ)] modular_matrix_2 (M / h) = ZMod.stdAddChar t • (g : ℍ → ℂ) →
      ∀ u : (ZMod h)ˣ, 2 * t * ((u : ZMod h) ^ 2 - 1) = 0

def weierstrass_polynomial_hypothesis_1 : Prop := curve_mvpolynomial_vanishing → curve_polynomial_condition_2 → curve_mvpolynomial_compatibility

def weierstrass_polynomial_constraint : Prop :=
  weierstrass_analytic_condition_1 → curve_polynomial_conclusion → prime_sq_not_dvd_level_of_eigenrelation → exists_cusp_form_of_square_dvd_level → curve_mvpolynomial_bound → curve_mvpolynomial_compatibility →
    weierstrass_height_condition_4

def curve_polynomial_bound : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M p α : ℕ) [NeZero (p ^ α)] (f : CuspForm (Gamma0 M) 2),
    W.Δ ≠ 0 → weierstrass_coefficient_condition_1 W a → integer_sequence_condition_1 a M → has_fourier_coefficients f a → p.Prime → 1 ≤ α →
    (p ^ α) ^ 3 ∣ M → ∃ t : (ZMod (p ^ α))ˣ, residue_series a M (p ^ α) t = f ∧
      ∀ t' : ZMod (p ^ α), t' ≠ t → residue_series a M (p ^ α) t' = 0

def weierstrass_multivariate_condition_1 : Prop :=
  curve_elimination_condition → curve_multivariate_condition → curve_polynomial_conclusion → prime_sq_not_dvd_level_of_eigenrelation → prime_dvd_level_of_coeff_recurrence → curve_polynomial_bound_1 →
    curve_coordinate_condition → curve_polynomial_bound

def curve_polynomial_specialization : Prop :=
  ∀ (a : ℕ → ℤ) (M h c : ℕ) [NeZero h] (f : CuspForm (Gamma0 M) 2) (L : PeriodPair) (t : ZMod h),
    1 ≤ M → h ^ 3 ∣ M → 1 ≤ c → has_fourier_coefficients f a → a 1 ≠ 0 → period_pair_condition_1 (Gamma0 M) a c L →
    residue_series a M h t = f → ∀ u : (ZMod h)ˣ, residue_series a M h ((u : ZMod h) ^ 2 * t) ≠ 0

def weierstrass_polynomial_relation_condition : Prop := weierstrass_period_condition_1 → curve_polynomial_specialization

def weierstrass_polynomial_degree_condition : Prop :=
  weierstrass_analytic_condition_1 → curve_polynomial_conclusion → prime_sq_not_dvd_level_of_eigenrelation → sharp_szpiro_conjecture_4 → analytic_uniformization_condition_1 → curve_polynomial_bound → curve_polynomial_specialization →
    weierstrass_height_condition_4

def weierstrass_polynomial_property_2 : Prop :=
  sharp_szpiro_conjecture_4 → weierstrass_analytic_condition → weierstrass_uniformity → weierstrass_analytic_condition_2 → weierstrass_height_condition_4 →
    two_cubic_hypothesis → weierstrass_l_series_condition_2 → curve_analytic_condition → elliptic_l_series_bound_1 → curve_polynomial_hypothesis →
      curve_mvpolynomial_relation ∧ curve_mvpolynomial_identity

end Corollaries_1
