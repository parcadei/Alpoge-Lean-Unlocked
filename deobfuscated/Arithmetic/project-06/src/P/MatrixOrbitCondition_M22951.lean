module
public import P.ModularResidueValue_M31420

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix PowerSeries WeierstrassCurve
open scoped MatrixGroups ModularForm Classical

def curve_level_bound : ℕ := 2 ^ 2 ^ 2170

def j_height_or_radical_bound_of_not_surjective : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    curve_level_bound ≤ p → 120 * finrank ℚ F + 1 < p → ¬ mod_prime_surjectivity W p →
      ht (jInv_1 W) ≤ log p ^ 21 ∨ logarithmicRadical_1 (jInv_1 W / 1728) ≤ 47 / 48 * ht (jInv_1 W) + log p ^ 4

def weierstrass_bound_at (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → weierstrass_curve_condition_1 W →
    p.Prime → ¬ mod_prime_surjectivity W p → (p : ℝ) ≤ c * (finrank ℚ F + ht (jInv_1 W)) ^ γ

def dedekind_weierstrass_hypothesis_2 : Prop :=
  ∀ (c γ d : ℕ) (A : ℝ), weierstrass_bound_at c γ → EtaleSolution d (1 / 100) A →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (W : WeierstrassCurve F) (p : ℕ),
      W.Δ ≠ 0 → weierstrass_curve_condition_1 W → p.Prime → ¬ mod_prime_surjectivity W p →
        (p : ℝ) ≤ curve_level_bound + 120 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
          c * (2 * (d + 100 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ

def weierstrass_reduction_condition_21 : Prop := j_height_or_radical_bound_of_not_surjective → dedekind_weierstrass_hypothesis_2

def prime_to_char_gl_two_subgroup_dichotomy : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))), 5 ≤ p → ¬ p ∣ Nat.card G →
    (∃ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 ∧ J.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)) ∨
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
      ∀ g ∈ G, ∃ e ∈ Finset.Icc 1 5, g ^ e ∈ Subgroup.center (GL (Fin 2) (ZMod p))

noncomputable def weierstrass_point_value {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  (W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
    (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄)) ^ 3 * torsion_point_invariant W p T / W.Δ

def rational_function_height_lower_bound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p → ht (weierstrass_point_value W p T) ≤ ht (jInv_1 W) + 100 * log p

def matrix_orbit_condition {K : Type} [Field K] (j₀ u : K) (φ : K⟦X⟧) : Prop :=
  constantCoeff φ = 0 ∧ coeff 1 φ = u ∧ ∀ x y : K⟦X⟧, x = C j₀ + X → y = C j₀ + φ →
    (2 * derivative φ * derivative (derivative (derivative φ)) - 3 * derivative (derivative φ) ^ 2) *
        (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      derivative φ ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) =
      derivative φ ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)

def matrix_orbit_elliptic_reduction_condition : Prop :=
  ∀ j₀ : ℤ, j₀ = 0 ∨ j₀ = 1728 → ∃ P : ℕ → Polynomial ℤ, (∀ n, (P n).natDegree ≤ n ∧
    ∀ i, ((P n).coeff i).natAbs ≤ (6 * (3 * n + 1).factorial) ^ (200 * n)) ∧
    ∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), u ≠ 0 → (matrix_orbit_condition (j₀ : K) u φ ↔
      ∀ n, ((6 * (3 * n + 1).factorial : ℕ) : K) ^ (100 * n) * coeff n φ = Polynomial.aeval u (P n))

def prime_j_condition {K : Type} [Field K] (p : ℕ) (j₀ : ℤ) (u : K) : Prop :=
  ∃ (a b : ℤ) (θ : K), (j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p ∧ u * p ^ 2 = (a + b * θ) ^ 4) ∨
    (j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p ∧ u * p ^ 3 = (a + b * θ) ^ 6)

def weierstrass_arithmetic_hypothesis_2 : Prop :=
  ∀ (p : ℕ) (j₀ : ℤ) (u : ℂ) (φ : ℂ⟦X⟧) (A : MvPolynomial (Fin 2) ℂ), p.Prime → 5 ≤ p →
    prime_j_condition p j₀ u → matrix_orbit_condition (j₀ : ℂ) u φ → A ≠ 0 → A.degreeOf 1 ≤ p →
      MvPolynomial.aeval ![C (j₀ : ℂ) + X, C (j₀ : ℂ) + φ] A ≠ 0

def series_eval_eq_zero_of_high_order : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (u : K) (φ : K⟦X⟧) (A : MvPolynomial (Fin 2) K) (δ : ℕ),
    j₀ = 0 ∨ j₀ = 1728 → u ≠ 0 → matrix_orbit_condition (j₀ : K) u φ → Irreducible A → (∀ i, A.degreeOf i ≤ δ) →
    (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1) ∣ MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] A →
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] A = 0

def prime_stabilizer_condition {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[F] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1

def local_torsion_condition_1 {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L] (W : WeierstrassCurve F)
    (p : ℕ) (T : (W.baseChange L).toAffine.Point) (w : HeightOneSpectrum (𝓞 L)) : Prop :=
  w.valuation L (6 * p : L) = 1 ∧ w.valuation L (algebraMap F L (W.c₄ ^ 3 / W.Δ)) ≤ 1 ∧
    ∃ σ : L ≃ₐ[F] L, prime_stabilizer_condition w σ ∧
      Affine.Point.map (W' := W) (σ : L →ₐ[F] L) T ∈ AddSubgroup.zmultiples T ∧
      ∃ S : (W.baseChange L).toAffine.Point, p • S = 0 ∧
        (Affine.Point.map (W' := W) (σ : L →ₐ[F] L) S).xRep ≠ S.xRep

def torsion_value_truncation_error_bound : Prop :=
  ∀ (F L : Type) [Field F] [Field L] [NumberField L] [Algebra F L] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange L).toAffine.Point) (w : HeightOneSpectrum (𝓞 L)) (ξ : L), W.Δ ≠ 0 → p.Prime →
    5 ≤ p → addOrderOf T = p → IsPrimitiveRoot ξ 12 → local_torsion_condition_1 W p T w →
      ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), prime_j_condition p j₀ u ∧ matrix_orbit_condition (j₀ : L) u φ ∧
        w.valuation L (jInv_1 (W.baseChange L) - j₀) < 1 ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (weierstrass_point_value (W.baseChange L) p T - j₀ -
            (trunc μ φ).eval (jInv_1 (W.baseChange L) - j₀)) ≤
              w.valuation L (jInv_1 (W.baseChange L) - j₀) ^ μ

def analytic_derivative_condition_1 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (W : WeierstrassCurve F) (p : ℕ) (T : (W.baseChange L).toAffine.Point)
    (S : Finset (HeightOneSpectrum (𝓞 L))), W.Δ ≠ 0 → p.Prime → weierstrass_degree_bound_1 ≤ p →
    addOrderOf T = p → (∀ w ∈ S, local_torsion_condition_1 W p T w) → ht (jInv_1 W) ≤ log p ^ 3 ∨
      (∑ w ∈ S, (finite_place_order w (algebraMap F L (jInv_1 W * (jInv_1 W - 1728))) : ℝ) *
        log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ ht (jInv_1 W) / 5000 + log p ^ 3

def analytic_map_regularity_condition : Prop :=
  rational_function_height_lower_bound → matrix_orbit_elliptic_reduction_condition → weierstrass_arithmetic_hypothesis_2 → series_eval_eq_zero_of_high_order → torsion_value_truncation_error_bound → analytic_derivative_condition_1

def elliptic_valuation_condition_3 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (W : WeierstrassCurve F) (p e : ℕ) (S : (W.baseChange L).toAffine.Point)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), W.Δ ≠ 0 → p.Prime → 5 ≤ p →
    e = 2 ∨ e = 3 → addOrderOf S = p → w.asIdeal.LiesOver v.asIdeal → v.valuation F (6 * p : F) = 1 →
    0 ≤ finite_place_order v (jInv_1 W) → ¬ (e : ℤ) ∣ finite_place_order v W.Δ → ∃ σ : L ≃ₐ[F] L, prime_stabilizer_condition w σ ∧
      (Affine.Point.map (W' := W) (σ : L →ₐ[F] L) S).xRep ≠ S.xRep ∧
      ∀ R : (W.baseChange L).toAffine.Point, p • R = 0 →
        (Affine.Point.map (W' := W) ((σ ^ e : L ≃ₐ[F] L) : L →ₐ[F] L) R).xRep = R.xRep

noncomputable def weierstrass_prime_weight {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p e : ℕ) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (6 * p : F) = 1 ∧ 0 ≤ finite_place_order v (jInv_1 W) ∧
    ¬ (e : ℤ) ∣ finite_place_order v W.Δ), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def normalized_j_radical_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → W.c₄ ≠ 0 →
    W.c₆ ≠ 0 → p.Prime → 5 ≤ p →
      logarithmicRadical_1 (jInv_1 W / 1728) ≤ 5 / 6 * ht (jInv_1 W) + arithmetic_height (jInv_1 W) + weierstrass_prime_weight W p 2 +
        weierstrass_prime_weight W p 3 + 20 * log p ∧
      (elliptic_prime_power_condition W p 2 → logarithmicRadical_1 (jInv_1 W / 1728) ≤
        23 / 24 * ht (jInv_1 W) + arithmetic_height (jInv_1 W) + 40 * log p) ∧
      (elliptic_prime_power_condition W p 10 → logarithmicRadical_1 (jInv_1 W / 1728) ≤
        23 / 24 * ht (jInv_1 W) + arithmetic_height (jInv_1 W) + weierstrass_prime_weight W p 3 + 40 * log p)

def j_height_or_prime_power_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : Fin 2 → weierstrass_representation_space W),
    W.Δ ≠ 0 → p.Prime → weierstrass_degree_bound_1 ≤ p → 2 * finrank ℚ F + 1 < p → (∀ i, addOrderOf (T i) = p) →
    T 1 ∉ AddSubgroup.zmultiples (T 0) →
    (∀ σ i, ∃ j, galois_action_on_points W σ (T i) ∈ AddSubgroup.zmultiples (T j)) →
      ht (jInv_1 W) ≤ log p ^ 21 ∨ elliptic_prime_power_condition W p (if p % 3 = 2 then 2 else 10)

def modular_height_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W) (G : Subgroup (GL (Fin 2) (ZMod p))), W.Δ ≠ 0 →
    curve_level_bound ≤ p → 120 * finrank ℚ F + 1 < p → torsion_basis_condition_1 W p e →
    (∀ σ, ∃ g ∈ G, ∀ v, galois_action_on_points W σ (e v) = e (g.1 *ᵥ v)) →
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) →
    (∀ g ∈ G, ∃ n ∈ Finset.Icc 1 5, g ^ n ∈ Subgroup.center (GL (Fin 2) (ZMod p))) →
      ht (jInv_1 W) ≤ log p ^ 21 ∨ elliptic_prime_power_condition W p (if p % 3 = 2 then 2 else 10)

def weierstrass_discriminant_condition_4 : Prop :=
  torsion_basis_product_formula → serre_uniformity_question_2 → prime_to_char_gl_two_subgroup_dichotomy → analytic_derivative_condition_1 → elliptic_valuation_condition_3 → normalized_j_radical_bound →
    j_height_or_prime_power_condition → modular_height_condition → global_weierstrass_condition →
    (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
      3 ≤ p → ¬ mod_prime_surjectivity W p → arithmetic_height (jInv_1 W) ≤ 2 / (p + 1) * ht (jInv_1 W) + 80) →
      j_height_or_radical_bound_of_not_surjective

end Corollaries_1
