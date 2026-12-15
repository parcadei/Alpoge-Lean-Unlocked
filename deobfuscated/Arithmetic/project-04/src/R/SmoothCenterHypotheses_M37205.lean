import Mathlib
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.SupportComapIso_M93611
import R.SupportComapIso_M53566
import R.BoundaryIdealFactorization_M28420
import R.BoundaryIntersectionBounds_M42939
import R.MonomialIdealFactorization_M04777
import R.SmoothPushforward_M01475
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

structure SmoothCenterHypotheses_1 : Prop where
  ideal_resolution_property_holds : ideal_resolution_property_2.{u}
  normalized_gap_condition_1 : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structure_morphism_to_spec) →
      boundary_resolution_condition T.structure_morphism_to_spec Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), ideal_morphism_condition π Z →
    ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
      (∀ x : ↥T.scheme, x ∈ Z.support → ideal_order_at J x = (c : ℕ∞)) →
    ∀ J' : X'.IdealSheafData,
      pullback_ideal_sheaf π Z ^ c * J' = J.comap π →
    ∀ C' : Set ↥X', scheme_subset_condition C' (↑(pullback_ideal_sheaf π Z).support : Set ↥X') →
      ¬ C' ⊆ (↑J'.support : Set ↥X')
  normalized_gap_order : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (I : T.scheme.IdealSheafData) (y : ↥(T.stable_under_base_changed_endomorphism L f).scheme),
      ideal_order_at (I.comap (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))) y =
        ideal_order_at I ((pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)).base y)
  normalized_gap_basis_bound_2 : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structure_morphism_to_spec) →
      boundary_resolution_condition T.structure_morphism_to_spec Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), ideal_morphism_condition π Z →
    ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
      (∀ x : ↥T.scheme, x ∈ Z.support → ideal_order_at J x = (c : ℕ∞)) →
    ∀ J' : X'.IdealSheafData,
      pullback_ideal_sheaf π Z ^ c * J' = J.comap π →
    ∀ x' : ↥X', x' ∈ (pullback_ideal_sheaf π Z).support → ideal_order_at J' x' ≤ (c : ℕ∞)
  normalized_gap_boundary : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
      (T.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing →
    ∀ M N : T.scheme.IdealSheafData,
      MonomialIdealFactorization T.boundary T.ideal M N →
      MonomialIdealFactorization (T.stable_under_base_changed_endomorphism L f).boundary (T.stable_under_base_changed_endomorphism L f).ideal
        (M.comap (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)))
        (N.comap (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)))
  monomial_factorization_pullback : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
      (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing →
    ∀ M N : T.scheme.IdealSheafData,
      MonomialIdealFactorization T.boundary T.ideal M N →
      MonomialIdealFactorization (T.pullback_scheme_data Y q h).boundary (T.pullback_scheme_data Y q h).ideal
        (M.comap h) (N.comap h)
  normalized_gap_factorization : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∃ M N : T.scheme.IdealSheafData, MonomialIdealFactorization T.boundary T.ideal M N
  normalized_gap_basis_compatibility : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ M N M' N' : T.scheme.IdealSheafData,
      MonomialIdealFactorization T.boundary T.ideal M N →
      MonomialIdealFactorization T.boundary T.ideal M' N' →
      M = M' ∧ N = N'
  normalized_gap_condition : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structure_morphism_to_spec) →
      boundary_resolution_condition T.structure_morphism_to_spec Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), ideal_morphism_condition π Z →
    ∀ D ∈ T.boundary,
    ∀ C' : Set ↥X', scheme_subset_condition C' (↑(transform_ideal_sheaf π Z D).support : Set ↥X') →
      ∃ (η' : ↥X') (C : Set ↥T.scheme),
        C' = closure {η'} ∧
        η' ∉ (pullback_ideal_sheaf π Z).support ∧
        scheme_subset_condition C (↑D.support : Set ↥T.scheme) ∧
        ¬ C ⊆ (↑Z.support : Set ↥T.scheme) ∧
        C = closure {π.base η'}
  scheme_data_4 : BoundaryIntersectionBounds.{u}

end SchemeGeometry_7

end
