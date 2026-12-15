import P.IntegralDifferentialBasis_M80946

noncomputable section

namespace w_arith.ValuedFieldExtensions_5

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain SmoothCurve_1

variable {F : Type} [Field F] (C : SmoothCurve_1 F)

def integral_model_level_condition (O : ValuationSubring F) (ν : ℕ) {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O))
    (i : C.X ⟶ 𝒳) : Prop := IsProper t ∧ GeometricallyReduced t ∧
  IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype)) ∧ (∀ y, ∃ U θ, y ∈ U ∧ regular_differential_on t U θ) ∧
  ∀ (k : Type) [Field k] (s : Spec (.of k) ⟶ Spec (.of O)), {p : Spec (.of k) ⟶ 𝒳 | p ≫ t = s ∧
    ¬(t.stalkMap (p (IsLocalRing.closedPoint k))).hom.FormallySmooth}.encard ≤ ν

def exists_integral_model_at_level (O : ValuationSubring F) (ν : ℕ) : Prop :=
  ∃ (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳), integral_model_level_condition C O ν t i

def number_field_height_condition_5 [NumberField F] (m : ℕ) (h : ℝ) : Prop := ∀ (n : ℕ) (t : C.field) (s : Fin n → C.field)
  (γ : InfinitePlace F → Matrix (Fin n) (Fin n) F) (γ' : FinitePlace F → Matrix (Fin n) (Fin n) F),
  Transcendental F t → LinearIndependent F s →
  Submodule.span F (.range fun j => s j • exists_joint_modular_model F m (D F _ t)) = C.tensor_differentials ∅ m →
  (∀ v, (γ v).det ≠ 0 ∧ ∀ i σ, InfinitePlace.mk σ = v → C.paired_integrals_eq_diagonal σ m (∑ j, γ v i j • s j) t ≤ 1) →
  (∀ v, (γ' v).det ≠ 0 ∧ ∀ i, local_differential_bound_1 ((∑ j, γ' v i j • s j) • exists_joint_modular_model F m (D F _ t)) v.1) →
  {v : FinitePlace F | v (γ' v).det ≠ 1}.Finite →
    ∑ v : InfinitePlace F, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace F, Real.log (v (γ' v).det) ≤ h

def vojta_point_inequality : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ A : ℝ, ∀ (F E : Type) [Field F]
  [NumberField F] [Field E] [NumberField E] [Algebra F E] (C : SmoothCurve_1 F) (C' : SmoothCurve_1 E) (p : C'.X ⟶ C.X)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℕ), finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g →
  is_curve_cover p → C.uniform_mordell_bound_1 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ ν, exists_integral_model_at_level C (l.valuation F).valuationSubring ν ∧ 3 * ν ≤ r l) →
    number_field_height_condition_5 C' m (finrank F E * (m ^ 2 / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A))

end w_arith.ValuedFieldExtensions_5
