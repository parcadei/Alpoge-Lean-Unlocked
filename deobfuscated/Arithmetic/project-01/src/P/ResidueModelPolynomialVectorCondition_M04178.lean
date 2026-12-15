import P.GeometricReductionHypotheses_M43846

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces_1.EffectiveCase_1 ProjectiveVarieties_1.BirationalCase_1

namespace ProjectiveVarieties_1.point_set_with_small_value_inclusion

def residue_model_polynomial_vector_condition : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (κ : ℕ), κ = G (N + d + finrank ℚ K) →
  (∀ I : Ideal (MvPolynomial (Fin N) K), PointTransferHypotheses n d S I → ∃ (L R : Type) (_ : Field L) (_ : NumberField L)
    (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R) (t : Fin (n + 1) → R)
    (χ : MvPolynomial (Fin (n + 1)) K), finrank ℚ L ≤ κ ∧ IsFunctionField_1 (I.map (map (algebraMap K L))) x ∧
      IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap K L) χ) = 0 ∧ χ.totalDegree ≤ κ ∧
        ∀ α, Height.logHeight₁ (χ.coeff α) ≤ κ * cond_1 S) ∧
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * cond_1 S) ∧
    ∀ I, PointTransferHypotheses n d S I → ∃ J ∈ T, Birational_1 K I J

def shafarevich_variety_condition : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
  (I : Ideal (MvPolynomial (Fin N) K)), 0 < a → 0 < b → IntegralProjectiveFamily n d a b I →
    (∀ v ∉ S, GoodReduction_1 n d a b (v.valuation K).valuationSubring I) → PointTransferHypotheses n d S I

end ProjectiveVarieties_1.point_set_with_small_value_inclusion
