import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.OrderLocusSubsetSupport_M99909
import R.MatrixMeasureMulLe_M80962
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ResolutionStepOfSmooth_M49351
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

def boundary_normalization_principle : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ →
    ideal_multiplicity_condition k p A μ →
    (∀ x : ↥P, ideal_order_at A x ≤ (μ : ℕ∞)) →
    ∀ (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData),
      ideal_sheaves_over_field p (H₁ :: N) → ideal_sheaves_over_field p (H₂ :: N) →
      ideal_sheaf_order_condition_1 k p A μ H₁ → ideal_sheaf_order_condition_1 k p A μ H₂ →
      ∃ (V : Scheme.{u}) (ψ₁ ψ₂ : V ⟶ P) (_ : AlgebraicGeometry.Etale ψ₁)
        (_ : AlgebraicGeometry.Etale ψ₂)
        (_ : AlgebraicGeometry.QuasiCompact (ψ₁ ≫ p))
        (hft : AlgebraicGeometry.LocallyOfFiniteType (ψ₁ ≫ p)),
        ψ₁ ≫ p = ψ₂ ≫ p ∧
        order_at_least_locus A μ ⊆ Set.range ψ₁.base ∧
        order_at_least_locus A μ ⊆ Set.range ψ₂.base ∧
        A.comap ψ₁ = A.comap ψ₂ ∧
        H₁.comap ψ₁ = H₂.comap ψ₂ ∧
        N.map (fun D => D.comap ψ₁) = N.map (fun D => D.comap ψ₂) ∧
        (@ideal_sheaf_transform k _ _ V (ψ₁ ≫ p) hft (A.comap ψ₁) μ).subschemeι ≫ ψ₁ =
          (@ideal_sheaf_transform k _ _ V (ψ₁ ≫ p) hft (A.comap ψ₁) μ).subschemeι ≫ ψ₂

def ideal_resolution_property_1 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (V : Scheme.{u})
      (q : V ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
      [AlgebraicGeometry.LocallyOfFiniteType q]
      (A' : V.IdealSheafData) (μ : ℕ), 1 ≤ μ →
    ∀ (E' : List V.IdealSheafData) (u : IdealBoundarySequence q A' μ E'),
      (∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.extend_by_product i)) →
      (∀ i : ℕ, i < u.length → ∀ J : (u.extend_by_product i).IdealSheafData,
        (((u.center i).support : Set ↥(u.extend_by_product i)) ⊆ ((J.support : Set ↥(u.extend_by_product i)))) →
        J ≤ u.center i) →
      ∃ c : ∀ i : ℕ, (u.extend_by_product i).IdealSheafData,
        c 0 = (ideal_sheaf_transform k q A' μ).comap u.isoZero.hom ∧
        (∀ i : ℕ, i < u.length →
          pullback_ideal_sheaf (u.transition_map i) (u.center i) * c (i + 1) =
            (c i).comap (u.transition_map i)) ∧
        (∀ i : ℕ, i < u.length → c i ≤ u.center i)

namespace SchemeMorphisms

structure IdealSpecializationAxioms : Prop where
  scheme_hypothesis_1 : ideal_resolution_property_1.{u}
  center_maps_to_order_at_least_locus : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → ∀ (s : T.UltrafilterSpecialization) (i : ℕ),
    i < s.length → ∀ x : ↥(s.extend_by_product i),
      x ∈ (((s.center i).support : Set ↥(s.extend_by_product i))) →
      (s.structure_morphism_to_spec i).base x ∈ order_at_least_locus T.ideal T.mult
  smooth_over_base_of_normalized_gap : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
      ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec]
        [AlgebraicGeometry.LocallyOfFiniteType q],
      ideal_sheaf_order_condition T.base T.structure_morphism_to_spec T.ideal T.mult →
      ideal_sheaf_order_condition T.base q (T.ideal.comap h) T.mult
  dimension_le_of_etale : ∀ (V P : Scheme.{u}) (f : V ⟶ P) [AlgebraicGeometry.Etale f]
      [AlgebraicGeometry.IsLocallyNoetherian P],
      topologicalKrullDim ↥P < ⊤ → scheme_complexity V ≤ scheme_complexity P
  locally_noetherian_tower_obj : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → ∀ (s : T.UltrafilterSpecialization) (i : ℕ),
    i ≤ s.length → AlgebraicGeometry.IsLocallyNoetherian (s.extend_by_product i)
  ideal_resolution_condition_holds : ideal_resolution_condition.{u}
  scheme_over_field_condition : ∀ (k : Type u) [Field k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData),
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
      ∀ J : X.IdealSheafData,
        (((Z.support : Set ↥X)) ⊆ ((J.support : Set ↥X))) → J ≤ Z
  geometric_condition_1 : boundary_normalization_principle.{u}
  blowup_sequence_pullback_compatibility : ∀ (X' X : Scheme.{u}) (φ : X' ⟶ X) (s' : BlowupSequence_1 X')
      (s : BlowupSequence_1 X), compatible_blowup_sequences φ s' s →
      (∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.extend_by_product i))).Nonempty) →
      (∀ i : ℕ, i < s.length → ∀ x ∈ (((s.center i).support : Set ↥(s.extend_by_product i))),
        (s.structure_morphism_to_spec i).base x ∈ Set.range φ.base) →
      scheme_data_compatible φ s' s
  scheme_condition_of_normalized_gap : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.structure_morphism_to_spec = q → (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing

end SchemeMorphisms

end SchemeGeometry_7

end
