import P.Local_M03524

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces_1.EffectiveCase_1 ProjectiveVarieties_1.BirationalCase_1 ProjectiveVarieties_1.FieldCase_1 ProjectiveVarieties_1.GeneralTypeCase_1

namespace ProjectiveVarieties_1.ShafarevichVarieties_1

def projective_valuation_matrix_condition : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (κ : ℕ), κ = (2 * finrank ℚ K) ^ G (N + d) →
  (∀ I : Ideal (MvPolynomial (Fin N) K), homogeneous_saturation_and_general_type n d I → GoodOutside_1 n S I → ∃ (L R : Type) (_ : Field L)
    (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R) (t : Fin (n + 1) → R)
    (χ : MvPolynomial (Fin (n + 1)) K), finrank ℚ L ≤ κ ∧ IsFunctionField_1 (I.map (map (algebraMap K L))) x ∧
      IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap K L) χ) = 0 ∧ χ.totalDegree ≤ κ ∧
        ∀ α, Height.logHeight₁ (χ.coeff α) ≤ κ * cond_1 S) ∧
  (∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * cond_1 S) ∧
    ∀ I, homogeneous_saturation_and_general_type n d I → GoodOutside_1 n S I → ∃ J ∈ T, Birational_1 K I J) ∧
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * cond_1 S) ∧
    ∀ I, linear_forms_subspace_condition n d I → GoodOutside_1 n S I → ∃ J ∈ T, Isomorphic_1 I J

end ProjectiveVarieties_1.ShafarevichVarieties_1
