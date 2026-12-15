import P.ContDiffClmApplyOfContDiff_M20387
import P.WeightedProductLeOfBounds_M82275
import P.WronskianProductBounds_M99564
import P.WittCoordinateLift_M05499

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Scheme

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

set_option linter.unusedVariables false

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K) {n : ℕ}
  (B : Fin n → Subalgebra O K) (θ : Fin n → K) (ch : ValuationSubring K → Fin n)

def exists_section_derivative_matrix : Ideal (∀ i, B i) := Ideal.pi fun i => Ideal.span {c : B i | ∃ b ∈ B i, (c : K) = d b / θ i}

def dvr_parameter_condition [IsDiscreteValuationRing O] (s : ℝ) : Prop := (∀ i, HomogeneousCoordinateCompatibility O d (B i) (θ i)) ∧
  (∀ W, UniformSectionFrameBounds O W → (B (ch W) : Set K) ⊆ W) ∧ ∃ (P : Type) (_ : Finite P)
    (ev : P → (∀ i, B i) →+* AlgebraicClosure (ResidueField O)) (m : P → ℕ), GaloisResidueEvaluation O (exists_section_derivative_matrix O d B θ) ev m s ∧
      ∀ h : ∀ i, B i, (∀ p, ev p h = 0) → padic_matrix_polynomial_condition O d B θ ch fun i => h i

end

def local_differential_generator_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (O : ValuationSubring F)
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] (i : C.X ⟶ 𝒳), O ≠ ⊤ → GeometricallyReduced t →
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (constants_1 t a) = algebraMap F C.field a) ∧ ∀ d : Derivation F C.field C.field, d ≠ 0 →
      ∀ U θ, regular_differential_on t U θ → ∃ B θ', HomogeneousCoordinateCompatibility O d B θ' ∧ (B : Set C.field) = e '' exists_polynomial_of_independent_ratios U ∧
        (∀ y ∈ U, (t.stalkMap y).hom.FormallySmooth → ∃ b ∈ exists_polynomial_of_independent_ratios U, is_unit_at y (e.symm (d (e b) / θ'))) ∧
        ∀ b ∈ exists_polynomial_of_independent_ratios U, D (Base t) _ b = e.symm (d (e b) / θ') • θ

def discrete_valuation_curve_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (s : ℝ) (d : Derivation F C.field C.field), O ≠ ⊤ → d ≠ 0 → valuation_threshold_condition C O s →
    ∃ (n : ℕ) (B : Fin n → _) (θ : _) (ch : _), dvr_parameter_condition O d B θ ch s

def number_field_valuation_condition_204 : Prop := valuation_derivation_criterion_1 fun {F K} _ _ _ _ O d => ∀ [IsDiscreteValuationRing O] (n : ℕ) (B : Fin n → _) θ ch
  (s : ℝ) (N : ℕ → ℕ), dvr_parameter_condition O d B θ ch s → (∀ w ≥ 2, ∃ e : Fin (N w) → K, LinearIndependent F e ∧
    ∀ φ, EquivariantDomainMap d w φ ↔ φ ∈ Submodule.span F (.range e)) → ∃ (ν : ℕ) (m : ℕ → ℕ) (G : ∀ w, Fin (N w) → K), ν ≤ N 2 ∧
    (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧ (∀ w ≥ 2, Dua_100 O d B θ w (G w)) ∧
    (∀ j : Fin (N 2), ν ≤ j → padic_matrix_polynomial_condition O d B θ ch fun i => G 2 j / θ i ^ 2) ∧ ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ →
      (∀ i i' l, ∃ y : Fin (N (2 * n₀ + n₁ + 1)) → O, (G n₀ i * d (G n₀ i') - G n₀ i' * d (G n₀ i)) * G n₁ l =
        ∑ j, (y j : F) • G _ j ∧ ∀ j : Fin _, j.1 < ν → y j ∈ maximalIdeal O ^ m j.1) ∧
      ∀ (i : Fin (N 2)) l, ∃ y : Fin (N (2 * n₀ + n₁ + 1)) → O, G 2 i * G (2 * n₀ + n₁ - 1) l =
        ∑ j, (y j : F) • G _ j ∧ ∀ j : Fin _, ν ≤ i.1 → j.1 < ν → y j ∈ maximalIdeal O

def finite_place_coordinate_condition_3 : Prop := derivation_frame_principle fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (n' : ℕ) (C : GaloisEquivariantPlaneData F K n') (l : FinitePlace F)
  (O : ValuationSubring F) [IsDiscreteValuationRing O] (n : ℕ) (B : Fin n → _) θ ch (s : ℝ), O ≠ ⊤ → d ≠ 0 →
  2 ≤ prime_matrix_condition_of_siegel_geometry base_field K → (∀ a, a ∈ O ↔ l a ≤ 1) → (∀ y, C.cartier_image_condition F y ↔ y ∈ Set.range (algebraMap K₀ K)) →
  dvr_parameter_condition O d B θ ch s → ∃ (ν : ℕ) (m : ℕ → ℕ), ν ≤ dim (prime_matrix_condition_of_siegel_geometry base_field K) 2 ∧ (∀ i, 0 < m i) ∧
    ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧ wronskian_product_bound_condition C X (prime_matrix_condition_of_siegel_geometry base_field K) l ν m

def arithmetic_place_condition_2 : Prop := ConePolynomialSystem.frame_place_transfer fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : GaloisEquivariantPlaneData F K n) (X : Frame base_field K)
  (l : FinitePlace F) (s : ℝ), 2 ≤ prime_matrix_condition_of_siegel_geometry base_field K → (∀ y, P.cartier_image_condition F y ↔ y ∈ Set.range j) → P.cartier_image_condition F X.x →
    valuation_threshold_condition C (l.maximalIdeal.valuation F).valuationSubring s → ∃ (ν : ℕ) (m : ℕ → ℕ),
      ν ≤ dim (prime_matrix_condition_of_siegel_geometry base_field K) 2 ∧ (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧
        wronskian_product_bound_condition P X (prime_matrix_condition_of_siegel_geometry base_field K) l ν m

end w_arith.ValuedFieldExtensions_5.Scheme
