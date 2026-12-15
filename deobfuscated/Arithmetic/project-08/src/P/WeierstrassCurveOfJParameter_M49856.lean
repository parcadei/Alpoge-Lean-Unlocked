module
public import P.EllipticDiscriminantCondition_M56960
public import P.WeierstrassCurveCondition_M94059

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module Matrix PowerSeries WeierstrassCurve
open scoped Classical

def weierstrass_curve_of_j_parameter {K : Type} [CommRing K] (j₀ : ℤ) (t : K) : WeierstrassCurve K :=
  if j₀ = 1728 then { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27, a₆ := -54 * t }
  else { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27 * t, a₆ := -54 }

def weierstrass_coordinate_1 {K : Type} [Field K] (j₀ : ℤ) (θ : K) (x : K) : K :=
  if j₀ = 1728 then -x else θ * x

def weierstrass_parameter_condition (p : ℕ) (j₀ a b l : ℤ) {K : Type} [Field K] (θ : K) : Prop :=
  (j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p ∧ (p : ℤ) ∣ l ^ 2 + 1 ∨
    j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p ∧ (p : ℤ) ∣ l ^ 2 + l + 1) ∧
    (p : ℤ) ∣ a + b * l

def local_curve_integrality_condition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (w : HeightOneSpectrum (𝓞 L))
    (j₀ : ℤ) (p : ℕ), W.Δ ≠ 0 → p.Prime → j₀ = 0 ∨ j₀ = 1728 → (j₀ = 1728 → W.c₄ ≠ 0) →
    (j₀ = 0 → W.c₆ ≠ 0) →
    w.valuation L 6 = 1 → w.valuation L (jInv_1 W) ≤ 1 → w.valuation L (jInv_1 W - j₀) < 1 →
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L')
        (w' : HeightOneSpectrum (𝓞 L')) (e : ℕ) (t₀ : L') (C : VariableChange L')
        (s : Finset (weierstrass_curve_of_j_parameter j₀ (0 : L')).toAffine.Point),
        0 < e ∧ (∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) ∧
        w'.valuation L' t₀ < 1 ∧ C • W.baseChange L' = weierstrass_curve_of_j_parameter j₀ t₀ ∧
        s.card = p ^ 2 ∧ ∀ P ∈ s, p • P = 0

def elliptic_local_height_condition : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (C : VariableChange K)
    (ε : (C • W).toAffine.Point ≃+ W.toAffine.Point) (p : ℕ) (T : (C • W).toAffine.Point),
    W.Δ ≠ 0 → (∀ P, P ≠ 0 → (ε P).xRep 0 = (C.u : K) ^ 2 * P.xRep 0 + C.r) → p.Prime →
      addOrderOf T = p → weierstrass_point_value (C • W) p T = weierstrass_point_value W p (ε T)

def local_curve_valuation_condition : Prop :=
  ∀ (F L : Type) [Field F] [Field L] [NumberField L] [Algebra F L] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange L).toAffine.Point) (w : HeightOneSpectrum (𝓞 L)) (ξ : L), W.Δ ≠ 0 →
    p.Prime → 5 ≤ p → addOrderOf T = p → IsPrimitiveRoot ξ 12 → local_torsion_condition_1 W p T w →
      ∃ (j₀ a b : ℤ) (l : ℕ) (θ : L), weierstrass_parameter_condition p j₀ a b l θ ∧
        w.valuation L (jInv_1 (W.baseChange L) - j₀) < 1 ∧
        ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (w' : HeightOneSpectrum (𝓞 L'))
          (e : ℕ) (t₀ : L') (C : VariableChange L')
          (ε : (C • (W.baseChange L).baseChange L').toAffine.Point ≃+
            ((W.baseChange L).baseChange L').toAffine.Point)
          (T' : (C • (W.baseChange L).baseChange L').toAffine.Point), 0 < e →
          (∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) →
          w'.valuation L' t₀ < 1 → C • (W.baseChange L).baseChange L' = weierstrass_curve_of_j_parameter j₀ t₀ →
          (∀ P, P ≠ 0 → (ε P).xRep 0 = (C.u : L') ^ 2 * P.xRep 0 + C.r) →
          (ε T').xRep 0 = algebraMap L L' (T.xRep 0) →
            w'.valuation L' ((l • T').xRep 0 -
              weierstrass_coordinate_1 j₀ (algebraMap L L' θ) (T'.xRep 0)) < 1

def odd_torsion_iff_pre_psi_vanishes : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (P : W.toAffine.Point) (n : ℕ), W.Δ ≠ 0 →
    Odd n → (n : K) ≠ 0 → P ≠ 0 → (n • P = 0 ↔ (W.preΨ n).eval (P.xRep 0) = 0)

def division_polynomial_and_torsion_unit_conditions : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (p : ℕ)
    (s : Finset (weierstrass_curve_of_j_parameter j₀ (0 : L)).toAffine.Point), j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p →
    w.valuation L (6 * p : L) = 1 → s.card = p ^ 2 → (∀ Q ∈ s, p • Q = 0) →
    ∀ P Q : (weierstrass_curve_of_j_parameter j₀ (0 : L)).toAffine.Point, p • P = 0 → p • Q = 0 → P ≠ 0 →
      w.valuation L (P.xRep 0) ≤ 1 ∧
      w.valuation L (((weierstrass_curve_of_j_parameter j₀ (0 : L)).preΨ p).derivative.eval (P.xRep 0)) = 1 ∧
      (Q ≠ 0 → Q ≠ P → Q ≠ -P → w.valuation L (P.xRep 0 - Q.xRep 0) = 1)

def weierstrass_local_hypothesis_3 : Prop :=
  elliptic_discriminant_condition_3 → weierstrass_condition → odd_torsion_iff_pre_psi_vanishes → division_polynomial_and_torsion_unit_conditions

def local_curve_reduction_condition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (t₀ : L) (p : ℕ)
    (s : Finset (weierstrass_curve_of_j_parameter j₀ (0 : L)).toAffine.Point) (P : (weierstrass_curve_of_j_parameter j₀ t₀).toAffine.Point),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 →
    s.card = p ^ 2 → (∀ Q ∈ s, p • Q = 0) → addOrderOf P = p →
      ∃ P₀ : (weierstrass_curve_of_j_parameter j₀ (0 : L)).toAffine.Point, addOrderOf P₀ = p ∧ ∀ k : ℕ, 0 < k → k < p →
        w.valuation L ((k • P).xRep 0 - (k • P₀).xRep 0) < 1

def global_curve_hypothesis : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ) (P₀ : (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine.Point),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf P₀ = p →
      ∃ (T : (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)).toAffine.Point)
        (x : ℕ → K⟦X⟧), addOrderOf T = p ∧ ∀ k, 0 < k → k < p →
          (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (x k) ∧
          constantCoeff (x k) = (k • P₀).xRep 0 ∧
          ∀ (_ : NumberField K) (w : HeightOneSpectrum (𝓞 K)), w.valuation K (6 * p : K) = 1 →
            (∀ i, 0 < i → i < p → w.valuation K ((i • P₀).xRep 0) ≤ 1) →
              ∀ n, w.valuation K (coeff n (x k)) ≤ 1

def local_curve_hypothesis : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)).toAffine.Point)
    (x₁ h_arg_11591 : K⟦X⟧), p.Prime → 5 ≤ p → weierstrass_parameter_condition p j₀ a b l θ → addOrderOf T = p →
    T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K h_arg_11591 →
    constantCoeff h_arg_11591 = weierstrass_coordinate_1 j₀ θ (constantCoeff x₁) →
      ∃ (u : K) (φ : K⟦X⟧), prime_j_condition p j₀ u ∧ matrix_orbit_condition (j₀ : K) u φ ∧ ∀ μ : ℕ, ∃ g : K⟦X⟧,
        weierstrass_point_value (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)) p T - j₀ -
            Polynomial.aeval (jInv_1 (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)) - j₀)
              (trunc μ φ) =
          (jInv_1 (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)) - j₀) ^ μ *
            HahnSeries.ofPowerSeries ℤ K g

def matrix_orbit_coeff_valuation_le_one : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (j₀ : ℤ) (u : L)
    (φ : L⟦X⟧), p.Prime → 5 ≤ p → w.valuation L (6 * p : L) = 1 → prime_j_condition p j₀ u →
      matrix_orbit_condition (j₀ : L) u φ → ∀ n, w.valuation L (coeff n φ) ≤ 1

def weierstrass_global_hypothesis_1 : Prop := torsion_basis_product_formula → local_curve_integrality_condition

def elliptic_discriminant_condition_1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ) (P : (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine.Point),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf P = p →
      ((weierstrass_curve_of_j_parameter j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0) ≠ 0 ∧
      ∀ (_ : NumberField K) (w : HeightOneSpectrum (𝓞 K)), w.valuation K (6 * p : K) = 1 →
        (∀ i, 0 < i → i < p → w.valuation K ((i • P).xRep 0) ≤ 1) →
          w.valuation K (((weierstrass_curve_of_j_parameter j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0)) = 1

def curve_valuation_condition : Prop :=
  torsion_basis_product_formula → odd_torsion_iff_pre_psi_vanishes → division_polynomial_and_torsion_unit_conditions → elliptic_discriminant_condition_1

def curve_height_condition : Prop := odd_torsion_iff_pre_psi_vanishes → elliptic_discriminant_condition_1 → global_curve_hypothesis

def curve_reduction_condition_3 : Prop := odd_torsion_iff_pre_psi_vanishes → division_polynomial_and_torsion_unit_conditions → local_curve_reduction_condition

def curve_torsion_condition : Prop := elliptic_discriminant_condition_3 → weierstrass_condition → local_curve_valuation_condition

def local_curve_arithmetic_condition : Prop := weierstrass_curve_condition_4 → odd_torsion_iff_pre_psi_vanishes

def curve_discriminant_condition : Prop :=
  serre_uniformity_statement → matrix_orbit_elliptic_reduction_condition → local_curve_integrality_condition → elliptic_local_height_condition → local_curve_valuation_condition → odd_torsion_iff_pre_psi_vanishes →
    division_polynomial_and_torsion_unit_conditions → local_curve_reduction_condition → global_curve_hypothesis → local_curve_hypothesis → matrix_orbit_coeff_valuation_le_one →
      torsion_value_truncation_error_bound

end Corollaries_1
