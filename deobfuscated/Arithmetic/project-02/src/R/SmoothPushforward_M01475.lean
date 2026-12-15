import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.ChartConditionIffExistsCoordinates_M86516
import R.EtaleCoordinateChart_M97060
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

abbrev scheme_data_type : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData), is_admissible_center I →
      ∀ E : List X.IdealSheafData, ideal_sheaves_over_field p E → MarkedBlowupSequence p I E

abbrev spec_map_of_field_hom (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom f)

theorem spec_map_field_hom_eq (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    spec_map_of_field_hom k K f = Spec.map (CommRingCat.ofHom f) := rfl

instance spec_field_map_surjective (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Surjective (spec_map_of_field_hom k K f) := by
  have hk : Subsingleton (PrimeSpectrum k) := by
    refine ⟨fun x y => ?_⟩
    have hx : x.asIdeal = ⊥ := x.asIdeal.eq_bot_or_top.resolve_right x.isPrime.ne_top
    have hy : y.asIdeal = ⊥ := y.asIdeal.eq_bot_or_top.resolve_right y.isPrime.ne_top
    exact PrimeSpectrum.ext (hx.trans hy.symm)
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum K) := inferInstance
  refine ⟨fun y => ⟨x, ?_⟩⟩
  exact Subsingleton.elim (α := PrimeSpectrum k) _ _

instance flat_spec_map_field_hom (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Flat (spec_map_of_field_hom k K f) := by
  show Flat (Spec.map (CommRingCat.ofHom f))
  let _inst : Algebra k K := f.toAlgebra
  have exists_chain_preimage : Module.Flat k K := inferInstance
  have hf : RingHom.Flat (CommRingCat.ofHom f).hom := exists_chain_preimage
  exact HasRingHomProperty.Spec_iff.mpr hf

structure SmoothPushforward (A : scheme_data_type.{u}) : Prop where
  pushforward :
    ∀ (k : Type u) [Field k] [CharZero k] (S X : Scheme.{u})
      (pS : S ⟶ Spec (CommRingCat.of k)) (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth pS] [AlgebraicGeometry.LocallyOfFiniteType pS]
      [AlgebraicGeometry.QuasiCompact pS]
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (j : S ⟶ X) [IsClosedImmersion j] (_ : j ≫ p = pS)
      (c : ℕ) (_ : 1 ≤ c) (_ : relative_morphism_condition p j c)
      (I : S.IdealSheafData) (hI : is_admissible_center I)
      (hIX : is_admissible_center (ideal_sheaf_image_1 j I))
      (h_mem_1776 : ideal_sheaves_over_field pS ([] : List S.IdealSheafData))
      (h_loc_16937 : ideal_sheaves_over_field p ([] : List X.IdealSheafData)),
      blowup_sequences_compatible j (A k S pS I hI [] h_mem_1776).toBlowupSequence_1
        (A k X p (ideal_sheaf_image_1 j I) hIX [] h_loc_16937).toBlowupSequence_1
  base_change :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : is_admissible_center I)
      (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E)
      (K : Type u) [Field K] [CharZero K] (f : k →+* K)
      [AlgebraicGeometry.Smooth (pullback.snd p (spec_map_of_field_hom k K f))]
      [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (spec_map_of_field_hom k K f))]
      [AlgebraicGeometry.QuasiCompact (pullback.snd p (spec_map_of_field_hom k K f))]
      (hI' : is_admissible_center (I.comap (pullback.fst p (spec_map_of_field_hom k K f))))
      (hle_121 : ideal_sheaves_over_field (pullback.snd p (spec_map_of_field_hom k K f))
        (E.map fun D => D.comap (pullback.fst p (spec_map_of_field_hom k K f)))),
      compatible_blowup_sequences (pullback.fst p (spec_map_of_field_hom k K f))
        (A K (pullback p (spec_map_of_field_hom k K f)) (pullback.snd p (spec_map_of_field_hom k K f))
          (I.comap (pullback.fst p (spec_map_of_field_hom k K f))) hI'
          (E.map fun D => D.comap (pullback.fst p (spec_map_of_field_hom k K f))) hle_121).toBlowupSequence_1
        (A k X p I hI E hE).toBlowupSequence_1
  char_zero_scheme_condition_3 :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : is_admissible_center I)
      (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E)
      (K : Type u) [Field K] [CharZero K] (f : k →+* K)
      [AlgebraicGeometry.Smooth (pullback.snd p (spec_map_of_field_hom k K f))]
      [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (spec_map_of_field_hom k K f))]
      [AlgebraicGeometry.QuasiCompact (pullback.snd p (spec_map_of_field_hom k K f))]
      (hI' : is_admissible_center (I.comap (pullback.fst p (spec_map_of_field_hom k K f))))
      (hle_121 : ideal_sheaves_over_field (pullback.snd p (spec_map_of_field_hom k K f))
        (E.map fun D => D.comap (pullback.fst p (spec_map_of_field_hom k K f)))),
      scheme_data_compatible (pullback.fst p (spec_map_of_field_hom k K f))
        (A K (pullback p (spec_map_of_field_hom k K f)) (pullback.snd p (spec_map_of_field_hom k K f))
          (I.comap (pullback.fst p (spec_map_of_field_hom k K f))) hI'
          (E.map fun D => D.comap (pullback.fst p (spec_map_of_field_hom k K f))) hle_121).toBlowupSequence_1
        (A k X p I hI E hE).toBlowupSequence_1
  final_ideal_eq_top :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : is_admissible_center I)
      (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E),
      (A k X p I hI E hE).boundary_product_ideal = ⊤
  char_zero_scheme_condition_2 :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : is_admissible_center I)
      (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E)
      (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
      [AlgebraicGeometry.QuasiCompact p']
      (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] (_ : φ ≫ p = p')
      (hI' : is_admissible_center (I.comap φ))
      (hle_121 : ideal_sheaves_over_field p' (E.map fun D => D.comap φ)),
      compatible_blowup_sequences φ
        (A k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) hle_121).toBlowupSequence_1
        (A k X p I hI E hE).toBlowupSequence_1
  char_zero_scheme_condition :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : is_admissible_center I)
      (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E)
      (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
      [AlgebraicGeometry.QuasiCompact p']
      (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] [AlgebraicGeometry.Surjective φ]
      (_ : φ ≫ p = p')
      (hI' : is_admissible_center (I.comap φ))
      (hle_121 : ideal_sheaves_over_field p' (E.map fun D => D.comap φ)),
      scheme_data_compatible φ
        (A k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) hle_121).toBlowupSequence_1
        (A k X p I hI E hE).toBlowupSequence_1

namespace SmoothPushforward

theorem smooth_scheme_of_char_zero {A : scheme_data_type.{u}} (h : SmoothPushforward A)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : is_admissible_center I)
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E) :
    (A k X p I hI E hE).boundary_sequence_admissible_1 :=
  (MarkedBlowupSequence.terminal_iff_order_locus_empty _).mpr (h.final_ideal_eq_top k X p I hI E hE)

end SmoothPushforward

end SchemeGeometry_7
