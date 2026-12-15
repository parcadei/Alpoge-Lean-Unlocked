import Statements.ShafarevichVarieties
import P.ExistsValuationAdaptedCoordinates_M78656

namespace ShafarevichVarietiesProofB

theorem definitions_eq_2 :
    @ShafarevichVarieties.SmoothHypersurfaces.subst = @_root_.SmoothHypersurfaces_1.subst ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.cond = @_root_.SmoothHypersurfaces_1.EffectiveCase_1.cond_1 ∧
    @ShafarevichVarieties.BirationalTypes.Regular = @_root_.GT.Regular_1 ∧
    @ShafarevichVarieties.BirationalTypes.GeneralType = @_root_.GT.GeneralType_1 ∧
    @ShafarevichVarieties.ProjectiveVarieties.IsSaturated = @_root_.ProjectiveVarieties_1.IsSaturated_1 ∧
    @ShafarevichVarieties.ProjectiveVarieties.tangent = @_root_.ProjectiveVarieties_1.tangent_1 ∧
    @ShafarevichVarieties.ProjectiveVarieties.move = @_root_.ProjectiveVarieties_1.move ∧
    @ShafarevichVarieties.ProjectiveVarieties.BirationalCase.IsFunctionField = @_root_.ProjectiveVarieties_1.BirationalCase_1.IsFunctionField_1 ∧
    @ShafarevichVarieties.ProjectiveVarieties.BirationalCase.Birational = @_root_.ProjectiveVarieties_1.BirationalCase_1.Birational_1 ∧
    @ShafarevichVarieties.ProjectiveVarieties.FieldCase.Smooth = @_root_.ProjectiveVarieties_1.FieldCase_1.Smooth_1 ∧
    @ShafarevichVarieties.ProjectiveVarieties.FieldCase.GoodOutside = @_root_.ProjectiveVarieties_1.FieldCase_1.GoodOutside_1 ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Local = @_root_.ProjectiveVarieties_1.GeneralTypeCase_1.Local_1 ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.SameModel = @_root_.ProjectiveVarieties_1.GeneralTypeCase_1.SameModel_1 ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Generate = @_root_.ProjectiveVarieties_1.GeneralTypeCase_1.Generate_1 ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Isomorphic = @_root_.ProjectiveVarieties_1.GeneralTypeCase_1.Isomorphic_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem is_smooth_iff {N : ℕ} {A : Type} [CommRing A] (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) :
    ShafarevichVarieties.ProjectiveVarieties.SmoothCase.IsSmooth n I ↔ _root_.ProjectiveVarieties_1.ShafarevichVarieties_2.FiberwisePrimePresentation n I :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem is_general_iff_field_condition {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.FieldCase.IsGeneral n d I ↔ _root_.ProjectiveVarieties_1.FieldCase_1.homogeneous_saturation_and_general_type n d I :=
  and_congr (is_smooth_iff n I) Iff.rfl

theorem canonically_polarised_iff {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsCanonicallyPolarised n d I ↔ _root_.ProjectiveVarieties_1.GeneralTypeCase_1.saturated_prime_presentation_with_generators n d I :=
  and_congr (is_smooth_iff n I) Iff.rfl

theorem minimal_surface_iff {N : ℕ} {K : Type} [Field K] (d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsMinimalSurface d I ↔ _root_.ProjectiveVarieties_1.GeneralTypeCase_1.ideal_degree_and_function_field_generation d I :=
  and_congr (is_general_iff_field_condition 2 d I) Iff.rfl

theorem general_type_linear_forms_condition {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsRigid n d I ↔ _root_.ProjectiveVarieties_1.GeneralTypeCase_1.linear_forms_subspace_condition n d I :=
  or_congr (canonically_polarised_iff n d I) (and_congr Iff.rfl (minimal_surface_iff d I))

theorem general_over_iff_field_condition : ShafarevichVarieties.ProjectiveVarieties.GeneralCase.General ↔ _root_.ProjectiveVarieties_1.ShafarevichVarieties_1.projective_valuation_matrix_condition := by
  constructor
  · rintro ⟨G, hG, h⟩
    refine ⟨G, hG, fun N n d K _ _ S κ hκ => ?_⟩
    obtain ⟨h1, ⟨T, hT, h2⟩, T', hT', h3⟩ := h N n d K S κ hκ
    exact ⟨fun I hI => h1 I ((is_general_iff_field_condition n d I).2 hI), ⟨T, hT, fun I hI => h2 I ((is_general_iff_field_condition n d I).2 hI)⟩,
      T', hT', fun I hI => h3 I ((general_type_linear_forms_condition n d I).2 hI)⟩
  · rintro ⟨G, hG, h⟩
    refine ⟨G, hG, fun N n d K _ _ S κ hκ => ?_⟩
    obtain ⟨h1, ⟨T, hT, h2⟩, T', hT', h3⟩ := h N n d K S κ hκ
    exact ⟨fun I hI => h1 I ((is_general_iff_field_condition n d I).1 hI), ⟨T, hT, fun I hI => h2 I ((is_general_iff_field_condition n d I).1 hI)⟩,
      T', hT', fun I hI => h3 I ((general_type_linear_forms_condition n d I).1 hI)⟩

theorem iff : ShafarevichVarieties.Varieties ↔ (type_of% @GeometricReduction.projective_valuation_condition_holds) :=
  general_over_iff_field_condition

theorem statement_proved_2 : ShafarevichVarieties.Varieties :=
  iff.2 GeometricReduction.projective_valuation_condition_holds

end ShafarevichVarietiesProofB
