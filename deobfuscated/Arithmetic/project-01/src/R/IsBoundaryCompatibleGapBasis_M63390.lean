import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.MarkedIdealReductionOfTwoLe_M44920
import R.ExistsIndependentLinearProjections_M37445
import R.IntegralLieBracketBasis_M20838
import R.SmoothPushforward_M01475
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace BlowupSequence

def marked_ideal_condition_at {X : Scheme.{u}} (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι =
      (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤

structure IsBoundaryCompatibleGapBasis (T : SchemeOverField.{u}) : Prop where
  valid : T.theta_value_entry_nonvanishing
  boundary_condition_of_order : ∀ x ∈ order_at_least_locus T.ideal T.mult, marked_ideal_condition_at T.boundary T.ideal x

theorem IsBoundaryCompatibleGapBasis.boundary_compatible_of_monomial {T : SchemeOverField.{u}}
    (h : MonomialIdealCondition T) : IsBoundaryCompatibleGapBasis T :=
  ⟨h.valid, fun x _ => h.monomial x⟩

structure CentersInBoundaryByDimension (P : ℕ → Prop) (F : scheme_parameter_type.{u}) : Prop where
  center_support_subset_1 :
    ∀ (T : SchemeOverField.{u}), IsBoundaryCompatibleGapBasis T → P T.dim →
      ∀ i < (F T).length,
        (↑((F T).center i).support : Set ↥((F T).extend_by_product i)) ⊆
          IdealBoundarySequence.product_extension_locus (F T) i
  cert :
    ∀ (T : SchemeOverField.{u}), IsBoundaryCompatibleGapBasis T → P T.dim →
      ∀ i < (F T).length,
        MarkedIdealTransform ((F T).extend_by_product i) (IdealBoundarySequence.boundary_structure_morphism (F T) i) ((F T).ideal i) T.mult
          (IdealBoundarySequence.product_extension_locus (F T) i) ((F T).center i)
  base_change :
    ∀ (T : SchemeOverField.{u}), IsBoundaryCompatibleGapBasis T → P T.dim →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
        (E' : List (T.stable_under_base_changed_endomorphism L f).scheme.IdealSheafData),
        SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism L f).boundary E' →
          IsBoundaryCompatibleGapBasis ((T.stable_under_base_changed_endomorphism L f).with_boundary E') →
            P ((T.stable_under_base_changed_endomorphism L f).with_boundary E').dim →
              compatible_blowup_sequences
                (Limits.pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
                (F ((T.stable_under_base_changed_endomorphism L f).with_boundary E')).toBlowupSequence_1 (F T).toBlowupSequence_1
  char_zero_scheme_condition_3 :
    ∀ (T : SchemeOverField.{u}), IsBoundaryCompatibleGapBasis T → P T.dim →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
        (E' : List (T.stable_under_base_changed_endomorphism L f).scheme.IdealSheafData),
        SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism L f).boundary E' →
          IsBoundaryCompatibleGapBasis ((T.stable_under_base_changed_endomorphism L f).with_boundary E') →
            P ((T.stable_under_base_changed_endomorphism L f).with_boundary E').dim →
              scheme_data_compatible
                (Limits.pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
                (F ((T.stable_under_base_changed_endomorphism L f).with_boundary E')).toBlowupSequence_1 (F T).toBlowupSequence_1
  center_eq :
    ∀ (T : SchemeOverField.{u}), IsBoundaryCompatibleGapBasis T → P T.dim →
      ∀ i < (F T).length,
        (F T).center i = combine_ideal_sheaves_1 ((F T).ideal i) T.mult ((F T).boundary i)
  boundary_invariant_ne_zero :
    ∀ (T : SchemeOverField.{u}), IsBoundaryCompatibleGapBasis T → P T.dim →
      ∀ i < (F T).length, boundary_order_index ((F T).ideal i) T.mult ((F T).boundary i) ≠ 0
  scaled_sq_mul_pow_le_two_pow_size :
    ∀ (T : SchemeOverField.{u}), IsBoundaryCompatibleGapBasis T → P T.dim →
      ∀ t, t + 1 < (F T).length →
        (addition_formula_derivatives ((F T).ideal t) T.mult ((F T).boundary t)).Le
          (addition_formula_derivatives ((F T).ideal (t + 1)) T.mult ((F T).boundary (t + 1)))
  order_locus_condition :
    ∀ (T : SchemeOverField.{u}), IsBoundaryCompatibleGapBasis T → P T.dim →
      ∀ i ≤ (F T).length, ∀ x ∈ order_at_least_locus ((F T).ideal i) T.mult,
        marked_ideal_condition_at ((F T).boundary i) ((F T).ideal i) x
  center_nonempty :
    ∀ (T : SchemeOverField.{u}), IsBoundaryCompatibleGapBasis T → P T.dim →
      ∀ i < (F T).length, (↑((F T).center i).support : Set ↥((F T).extend_by_product i)).Nonempty
  smooth_scheme_of_char_zero :
    ∀ (T : SchemeOverField.{u}), IsBoundaryCompatibleGapBasis T → P T.dim →
      IdealBoundarySequence.boundary_sequence_admissible_1 (F T)
  char_zero_scheme_condition_2 :
    ∀ (T : SchemeOverField.{u}), IsBoundaryCompatibleGapBasis T → P T.dim →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
        ∀ (E' : List Y.IdealSheafData),
          SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E' →
            IsBoundaryCompatibleGapBasis ((T.pullback_scheme_data Y q h).with_boundary E') →
              P ((T.pullback_scheme_data Y q h).with_boundary E').dim →
                compatible_blowup_sequences h
                  (F ((T.pullback_scheme_data Y q h).with_boundary E')).toBlowupSequence_1 (F T).toBlowupSequence_1
  char_zero_scheme_condition :
    ∀ (T : SchemeOverField.{u}), IsBoundaryCompatibleGapBasis T → P T.dim →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.structure_morphism_to_spec = q →
        ∀ (E' : List Y.IdealSheafData),
          SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E' →
            IsBoundaryCompatibleGapBasis ((T.pullback_scheme_data Y q h).with_boundary E') →
              P ((T.pullback_scheme_data Y q h).with_boundary E').dim →
                scheme_data_compatible h
                  (F ((T.pullback_scheme_data Y q h).with_boundary E')).toBlowupSequence_1 (F T).toBlowupSequence_1
  scheme_with_ideal_condition_1 :
    ∀ (T : SchemeOverField.{u}), IsBoundaryCompatibleGapBasis T → P T.dim →
      order_at_least_locus T.ideal T.mult = ∅ → (F T).length = 0

def boundary_order_pullback_condition : Prop :=
  ∀ (T : SchemeOverField.{u}), IsBoundaryCompatibleGapBasis T →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
      IsBoundaryCompatibleGapBasis (T.pullback_scheme_data Y q h) →
      ((boundary_order_index (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0 ∨
          (addition_formula_derivatives T.ideal T.mult T.boundary).Le
            (addition_formula_derivatives (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h))) ∧
        (((addition_formula_derivatives T.ideal T.mult T.boundary).rank =
              (addition_formula_derivatives (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).rank ∧
            (addition_formula_derivatives T.ideal T.mult T.boundary).value =
              (addition_formula_derivatives (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).value ∧
            (addition_formula_derivatives T.ideal T.mult T.boundary).finset_indices =
              (addition_formula_derivatives (T.ideal.comap h) T.mult
                (T.boundary.map fun D => D.comap h)).finset_indices) →
          combine_ideal_sheaves_1 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) =
            (combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap h) ∧
        ((combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap h = ⊤ →
          (addition_formula_derivatives T.ideal T.mult T.boundary).IntegralLieBracketBasis
              (addition_formula_derivatives (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)) ∨
            boundary_order_index (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0))

theorem order_bound_criterion (H : boundary_order_pullback_condition.{u}) : scheme_image_condition.{u} := by
  intro T hT Y q h _ hq hT'
  exact H T (IsBoundaryCompatibleGapBasis.boundary_compatible_of_monomial hT) Y q h hq
    (IsBoundaryCompatibleGapBasis.boundary_compatible_of_monomial hT')

end BlowupSequence

end SchemeGeometry_7

end
