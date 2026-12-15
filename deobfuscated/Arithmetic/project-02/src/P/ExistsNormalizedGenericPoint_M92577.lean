import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace GeometryOverFields
open CategoryTheory AlgebraicGeometry

def exi_109 (special_linear : ultrascale_valuation_condition) (Φ : SchemeFamilyOverRationals) (P : Φ.FinitePadicDifferentialData) {K : Type} [Field K]
    (φ : P.A →+* K) :
    Spec (.of K) ⟶ Φ.T :=
  ((special_linear Φ.T P.V K).2 P.is_affine_open φ).exists.choose

theorem residue_field_point_factorization (special_linear : ultrascale_valuation_condition) (Φ : SchemeFamilyOverRationals) (P : Φ.FinitePadicDifferentialData) {K : Type} [Field K]
    (φ : P.A →+* K) (a : P.A) : section_has_value (exi_109 special_linear Φ P φ) (V := P.V) a (φ a) :=
  ((special_linear Φ.T P.V K).2 P.is_affine_open φ).exists.choose_spec a

theorem normalized_generic_point_injective (special_linear : ultrascale_valuation_condition) (Φ : SchemeFamilyOverRationals) (P : Φ.FinitePadicDifferentialData) (K : Type) [Field K] :
    Function.Injective (exi_109 special_linear Φ P (K := K)) := by
  intro φ ψ h
  have h1 := residue_field_point_factorization special_linear Φ P φ
  have h2 := residue_field_point_factorization special_linear Φ P ψ
  rw [h] at h1
  obtain ⟨hV, -⟩ := h1 0
  obtain ⟨χ, hχ⟩ := ((special_linear Φ.T P.V K).1 (exi_109 special_linear Φ P ψ)).1 hV
  ext a
  exact (((hχ a).1 _).1 (h1 a)).symm.trans (((hχ a).1 _).1 (h2 a))

theorem mem_subring_of_initial_coeffs (special_linear : ultrascale_valuation_condition) (Φ : SchemeFamilyOverRationals) (P : Φ.FinitePadicDifferentialData) {K : Type} [Field K]
    (φ : P.A →+* K) (g : P.A) (hg : φ g ≠ 0) :
    combine_projector_height_bounds (exi_109 special_linear Φ P φ) ∈ Φ.T.basicOpen (U := P.V) g := by
  have h1 := residue_field_point_factorization special_linear Φ P φ
  obtain ⟨hV, -⟩ := h1 0
  obtain ⟨χ, hχ⟩ := ((special_linear Φ.T P.V K).1 (exi_109 special_linear Φ P φ)).1 hV
  rw [← (hχ g).2, ((hχ g).1 _).1 (h1 g)]
  exact hg

end GeometryOverFields

theorem generic_point_criterion : approximation_condition_1 := by
  intro G special_linear h_ne_zero_1014 h_mem_1663 Φ P g hMod h_loc_22687 K L _ _ _ _ h_loc_8922
  have fib : ∀ φ ∈ {t : P.A →+* K | t g ≠ 0 ∧ ∃ ρ : P.B →+* L, projective_polynomial_condition t ρ},
      ∃ F : Φ.DifferentialMatrixModel K, F.t = GeometryOverFields.exi_109 special_linear Φ P φ ∧
        Nonempty (F.C.field ≃ₐ[K] L) := by
    rintro φ ⟨hg, ρ, hρ⟩
    obtain ⟨F, hF⟩ := h_ne_zero_1014 Φ K _ (h_loc_22687 _ (GeometryOverFields.mem_subring_of_initial_coeffs special_linear Φ P φ g hg))
    refine ⟨F, hF, h_mem_1663 Φ K F P L φ ρ ?_ hρ h_loc_8922⟩
    intro a
    rw [hF]
    exact GeometryOverFields.residue_field_point_factorization special_linear Φ P φ a
  rcases Set.eq_empty_or_nonempty
      {t : P.A →+* K | t g ≠ 0 ∧ ∃ ρ : P.B →+* L, projective_polynomial_condition t ρ} with h | ⟨φ₀, h₀⟩
  · rw [h]
    exact Set.finite_empty
  obtain ⟨F₀, -, ⟨e₀⟩⟩ := fib φ₀ h₀
  refine (Set.Finite.preimage (GeometryOverFields.normalized_generic_point_injective special_linear Φ P K).injOn
    (hMod K F₀.C)).subset ?_
  intro φ hφ
  obtain ⟨F, hF, ⟨e⟩⟩ := fib φ hφ
  obtain ⟨i, hi⟩ := (G.birational_data K F.C F₀.C).2 ⟨e.trans e₀.symm⟩
  refine ⟨CategoryTheory.CategoryStruct.comp i.inv F.i, ?_⟩
  show CategoryTheory.IsPullback _ _ _ (GeometryOverFields.exi_109 special_linear Φ P φ)
  rw [← hF]
  exact F.isPullback.of_iso i (CategoryTheory.Iso.refl _) (CategoryTheory.Iso.refl _)
    (CategoryTheory.Iso.refl _) (by simp) (by simp [hi]) (by simp) (by simp)

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
