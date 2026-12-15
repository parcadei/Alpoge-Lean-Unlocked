import Mathlib
import R.ExistsOpenImmersionSubschemeComap_M41749
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.MarkedTransformPullback_M86067
import R.SmoothIrreducibleLocus_M92401
import R.IdealSheafLocusRules_M27196
import R.ComapVanishingIdeal_M08114
import R.ClosedIdealEqVanishingIdeal_M54429
import R.ExistsAffineOpenMem_M47841
import R.ExistsAlgebraicallyClosedLift_M67285
import R.MarkedIdealReductionOfTwoLe_M44920

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

namespace dual_number_valuation_condition

theorem scheme_locus_principle : ideal_base_change_rules.{u} := by
  intro W T U T' hT'
  simp only [closed_ideal_eq_vanishing_ideal]
  exact comap_vanishing_ideal U.ι T T' hT'

theorem ideal_locus_rules : IdealSheafLocusRules (coordinate_ideal_data.{u}) :=
  ideal_sheaf_locus_rules_of_hypotheses closed_locus_ideal_property vanishing_ideal_condition scheme_locus_principle

private theorem smooth_irreducible_subscheme_locus :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)), Smooth p →
      ∀ T : Closeds ↥W, IsIrreducible (T : Set ↥W) →
      Smooth ((coordinate_ideal_data W T).subschemeι ≫ p) →
      (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ (T : Set ↥W)) →
      ∀ x ∈ (T : Set ↥W), SchemeGeometry_7.ideal_order_at (coordinate_ideal_data W T) x = 1 := by
  intro k _ _ W p hp T hirr eval2_smul_of_is_homogeneous hcomp x hx
  rw [closed_ideal_eq_vanishing_ideal] at eval2_smul_of_is_homogeneous ⊢
  exact smooth_irreducible_locus p hp T hirr eval2_smul_of_is_homogeneous hcomp x hx

private theorem smooth_open_restriction :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens), Smooth p → Smooth (U.ι ≫ p) := by
  intro k _ _ W p U hp
  have : Smooth p := hp
  infer_instance

private theorem ideal_locus_on_subscheme :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (H : (U.toScheme).IdealSheafData),
      ideal_sheaf_over_field_condition (U.ι ≫ p) H →
      ∀ (T : Closeds ↥W) (S : Closeds ↥(H.subscheme)),
        (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
        (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
        Smooth ((coordinate_ideal_data W T).subschemeι ≫ p) →
        Smooth ((coordinate_ideal_data H.subscheme S).subschemeι ≫ (H.subschemeι ≫ (U.ι ≫ p))) := by
  intro k _ _ W p U H hH T S hS h_loc_14443 hT
  rw [closed_ideal_eq_vanishing_ideal] at hT ⊢
  exact vanishing_ideal_open_subscheme p U H hH T S hS h_loc_14443 hT

private theorem closed_locus_open_preimage :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (T : Closeds ↥W)
      (S : Closeds ↥(U.toScheme)),
      (S : Set ↥(U.toScheme)) = U.ι.base ⁻¹' (T : Set ↥W) →
      Smooth ((coordinate_ideal_data W T).subschemeι ≫ p) →
      Smooth ((coordinate_ideal_data U.toScheme S).subschemeι ≫ (U.ι ≫ p)) := by
  intro k _ _ W p U T S hS hT
  rw [closed_ideal_eq_vanishing_ideal] at hT ⊢
  exact smooth_subscheme_congr (U.ι ≫ p)
    (comap_vanishing_ideal U.ι T S hS).symm
    (smooth_comap_subscheme U.ι
      (Scheme.IdealSheafData.vanishingIdeal T) p hT)

theorem smooth_irreducible_locus_of_field : SmoothIrreducibleLocus (coordinate_ideal_data.{u}) where
  scheme_field_eq_one := smooth_irreducible_subscheme_locus
  scheme_field_eq := smooth_open_restriction
  scheme_ideal_eq := ideal_locus_on_subscheme
  scheme_field_identity := closed_locus_open_preimage

theorem marked_transform_locus_condition {k : Type u} [Field k] [CharZero k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : MarkedIdealTransform W p I m Mem Z) :
    admissible_center (coordinate_ideal_data.{u}) W p I m Mem Z :=
  marked_transform_of_locus_rules ideal_locus_rules smooth_irreducible_locus_of_field h

end dual_number_valuation_condition

theorem ideal_restriction_rules (k : Type u) [Field k] : IdealRestrictionRules.{u} k := by
  refine ⟨?_, ?_, ?_⟩
  · intro V W f hf J blo_104
    have : IsOpenImmersion f := hf
    exact is_admissible_center.marked_transform_pullback blo_104 f
  · intro V W f hf D
    have : IsOpenImmersion f := hf
    exact dual_number_valuation_condition.open_immersion_of_subscheme_pullback f D (comap_subscheme_morphism f D) (comap_subscheme_morphism_comp f D)
  · intro V W f hf p D hD
    have : IsOpenImmersion f := hf
    exact dual_number_valuation_condition.ideal_sheaf_condition_open_comap f p D hD

theorem MarkedIdealTransform.marked_transform_open_restriction {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : MarkedIdealTransform W p I m Mem Z) {V : Scheme.{u}} (f : V ⟶ W)
    [IsOpenImmersion f] :
    MarkedIdealTransform V (f ≫ p) (I.comap f) m (f.base ⁻¹' Mem) (Z.comap f) :=
  h.marked_transform_pullback (ideal_restriction_rules k) f

end SchemeGeometry_7

end
