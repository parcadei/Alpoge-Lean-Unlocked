import P.WeierstrassCurveCondition_M94059
import P.NumberFieldDescentCondition_M83446
import P.StableUnderBaseChangedEndomorphism_M02850

noncomputable section
namespace w_arith.AbelianHeights_1.WeierstrassModelHeights
open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

def FiberDegreeBounds {F : Type} [CommRing F] (t : ℕ) (x y : F) : Prop := y ^ 2 + x * y = x ^ 3 + 4 * t * x ^ 2 + t * x

def coordinate_pair_condition (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] {g : ℕ} (t : ℕ) (x y : Fin g → F) : Prop :=
  (∀ i, FiberDegreeBounds t (x i) (y i)) ∧ IntermediateField.adjoin K (Set.range x ∪ Set.range y) = ⊤

def exists_injective_partition_area_formula (t : ℕ) : ℝ≥0∞ := ∫⁻ z : ℂ, (‖z * (4 * z + 1) * (z + 4 * t)‖₊ : ℝ≥0∞)⁻¹

def weierstrass_model_hypothesis : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 0 < t → exists_injective_partition_area_formula t ≤ ENNReal.ofReal (C * t ^ (ε - 1))

def dedekind_weierstrass_condition_2 : Prop := ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] (g t : ℕ) (x y b : Fin g → F),
  coordinate_pair_condition K t x y → AlgebraicIndependent K b → ∃ m : AffineFunctionFieldModel K F g, (∀ i, (m.coord i : F) = x i) ∧
    (m.coeff : F) = ∏ i, (2 * y i + x i)⁻¹ ∧ ∀ s, 0 < m.archimedean_contribution s ∧ m.archimedean_contribution s ≤ (2 * exists_injective_partition_area_formula t) ^ g

def weierstrass_reduction_condition_27 : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (O : ValuationSubring F) (t : ℕ)
  (x y : F), FiberDegreeBounds t x y → ∃ a ∈ O, ∃ u : Fˣ, (2 * y + x)⁻¹ • D K F x = a • (u : F)⁻¹ • D K F u

def weierstrass_integrality_condition_9 : Prop := ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (g : ℕ)
  (m : AffineFunctionFieldModel K F g) (V : ℝ), 0 < V → (∀ s, m.archimedean_contribution s ≤ ENNReal.ofReal V) →
    (∀ O : ValuationSubring F, InLogLattice_1 O 1 (m.base_change_volume_form K F)) →
      ((finrank ℚ K * (-Real.log V / 2) : ℝ) : EReal) ≤ m.lang_silverman_constant

def weierstrass_extension_property : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), n ≠ 0 →
  ∃ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, (n : 𝓞 K) ∉ w.asIdeal) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ K * Real.log n

def weierstrass_torsion_integral_and_separated : Prop := ∀ (F : Type) [Field F] [DecidableEq F] (v : Valuation F ℝ≥0) (W : WeierstrassCurve ℤ)
  (n : ℕ) (x y x' y' : F) (h : (W.baseChange F).toAffine.Nonsingular x y)
  (h' : (W.baseChange F).toAffine.Nonsingular x' y'), v (W.Δ : ℤ) = 1 → v n = 1 → n • Affine.Point.some x y h = 0 →
    (v x ≤ 1 ∧ v y ≤ 1) ∧ (n • Affine.Point.some x' y' h' = 0 → v (x' - x) < 1 → v (y' - y) < 1 → x' = x ∧ y' = y)

def weierstrass_arithmetic_condition_8 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (E : Type) [Field E] (i : E →+* X.functionField)
  (P : Spec (.of E) ⟶ X), Spec.map (CommRingCat.ofHom i) ≫ P = X.fromSpecStalk (genericPoint X) → Function.Surjective i

def exceptional_polynomial_height_bound : Prop := ∀ (K : Type) [Field K] (A B C : AbelianVariety_1 K) (p : C.toOver ⟶ A.toOver)
  (q : C.toOver ⟶ B.toOver), IsIso (lift p q) → ∃ (i : A.coordinate_field_of_two_families →ₐ[K] C.coordinate_field_of_two_families)
    (j : B.coordinate_field_of_two_families →ₐ[K] C.coordinate_field_of_two_families), IntermediateField.adjoin K (Set.range i ∪ Set.range j) = ⊤

def weierstrass_model_bound : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (t g : ℕ), 0 < t →
  ∃ (A : AbelianVariety_1 K) (x y : Fin A.dim → A.coordinate_field_of_two_families), A.dim = g ∧ coordinate_pair_condition K t x y ∧
    ∀ w : HeightOneSpectrum (𝓞 K), ((t * (16 * t - 1) : ℕ) : 𝓞 K) ∉ w.asIdeal → A.local_reduction_condition_2 w

def weierstrass_model_condition_7 : Prop := Corollaries_1.weierstrass_curve_condition_4 → weierstrass_torsion_integral_and_separated
def admissibility_bound_condition : Prop := weierstrass_arithmetic_condition_8 → exceptional_polynomial_height_bound
def weierstrass_reduction_condition_5 : Prop := ∀ C, Dual.ternary_arithmetic_bound_condition C → Dual.height_bound_conjecture → Dual.number_field_descent_condition_1 →
  weierstrass_model_hypothesis → dedekind_weierstrass_condition_2 → weierstrass_reduction_condition_27 → weierstrass_integrality_condition_9 → weierstrass_extension_property → weierstrass_model_bound → group_height_conjecture

end w_arith.AbelianHeights_1.WeierstrassModelHeights
