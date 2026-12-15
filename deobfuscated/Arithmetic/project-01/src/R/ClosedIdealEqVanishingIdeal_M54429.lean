import Mathlib
import R.EtaleCoordinateChart_M97060
import R.LeIdealOrderIff_M13793
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.MemSupportComapOfMemSupport_M17658
import R.IdealSheafLocusRules_M27196

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7.dual_number_valuation_condition

noncomputable def coordinate_ideal_data : scheme_ideal_data.{u} :=
  fun _ T => Scheme.IdealSheafData.vanishingIdeal T

theorem closed_ideal_eq_vanishing_ideal (X : Scheme.{u}) (T : Closeds ↥X) :
    coordinate_ideal_data X T = Scheme.IdealSheafData.vanishingIdeal T := rfl

def marked_ideal_resolution_condition : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (U : W.Opens) (D : (U.toScheme).IdealSheafData),
    ideal_sheaf_over_field_condition (U.ι ≫ p) D →
    ∀ (T : Closeds ↥(D.subscheme)) (y : ↥(D.subscheme)),
      IsGenericPoint y (T : Set ↥(D.subscheme)) →
      (T : Set ↥(D.subscheme)) ∉ irreducibleComponents ↥(D.subscheme) →
      ideal_order_at (coordinate_ideal_data D.subscheme T) y = 1

def ideal_restriction_principle : Prop :=
  ∀ (W : Scheme.{u}) (N : W.IdealSheafData) (U : W.Opens)
    (H : (U.toScheme).IdealSheafData) (T : Closeds ↥W) (S : Closeds ↥(H.subscheme))
    (x : ↥(H.subscheme)),
    (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
    (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
    ideal_sheaf_relation_at N (coordinate_ideal_data W T) ((H.subschemeι ≫ U.ι).base x) →
    ideal_sheaf_relation_at ((N.comap U.ι).comap H.subschemeι) (coordinate_ideal_data H.subscheme S) x

def ideal_base_change_rules : Prop :=
  ∀ (W : Scheme.{u}) (T : Closeds ↥W) (V : W.Opens) (S : Closeds ↥(V.toScheme)),
    (S : Set ↥(V.toScheme)) = V.ι.base ⁻¹' (T : Set ↥W) →
    (coordinate_ideal_data W T).comap V.ι = coordinate_ideal_data V.toScheme S

def scheme_descent_condition : Prop :=
  ∀ (W : Scheme.{u}) (I J : W.IdealSheafData) (x : ↥W),
    ideal_sheaf_relation_at I J x → ideal_order_at I x = ideal_order_at J x

private theorem comap_eq_on_smaller_open {W : Scheme.{u}} {I J : W.IdealSheafData} {U U' : W.Opens}
    (h : U' ≤ U) (h_loc_5482 : I.comap U.ι = J.comap U.ι) :
    I.comap U'.ι = J.comap U'.ι := by
  have hι : W.homOfLE h ≫ U.ι = U'.ι := by simp
  rw [← hι, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, h_loc_5482]

theorem ideal_relation_comap_open (W : Scheme.{u}) (V : W.Opens) (I J : W.IdealSheafData)
    (y : ↥(V.toScheme)) (h : ideal_sheaf_relation_at I J (V.ι.base y)) :
    ideal_sheaf_relation_at (I.comap V.ι) (J.comap V.ι) y := by
  obtain ⟨U, hU, h_loc_5482⟩ := (ideal_relation_iff_local_eq I J (V.ι.base y)).mp h
  refine (ideal_relation_iff_local_eq _ _ _).mpr ⟨V.ι ⁻¹ᵁ U, hU, ?_⟩
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι V.ι U, Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.comap_comp, h_loc_5482]

theorem order_comap_open (W : Scheme.{u}) (V : W.Opens) (I : W.IdealSheafData)
    (y : ↥(V.toScheme)) :
    ideal_order_at (I.comap V.ι) y = ideal_order_at I (V.ι.base y) :=
  SchemeGeometry_7.ideal_order_open_immersion V.ι I y

theorem ideal_locus_principle : scheme_descent_condition.{u} := by
  intro W I J x h
  obtain ⟨U, hxU, h_loc_5482⟩ := (ideal_relation_iff_local_eq I J x).mp h
  obtain ⟨y, hy⟩ : ∃ y : ↥(U.toScheme), U.ι.base y = x := by
    have hx : x ∈ Set.range ⇑U.ι.base := by simpa using hxU
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hy⟩
  rw [← hy, ← order_comap_open W U I y, ← order_comap_open W U J y, h_loc_5482]

theorem ideal_locus_rules_of_principle
    (h1 : marked_ideal_resolution_condition.{u}) (h2 : ideal_restriction_principle.{u})
    (h3 : ideal_base_change_rules.{u}) (h4 : scheme_descent_condition.{u}) :
    IdealSheafLocusRules coordinate_ideal_data.{u} :=
  { ideal_comparison_on_open := ideal_relation_comap_open
    ideal_sheaf_stalk_condition := by
      intro W I J K x hIJ hJK
      obtain ⟨dedekind_valuation_condition_1, hx1, e1⟩ := (ideal_relation_iff_local_eq I J x).mp hIJ
      obtain ⟨matrix_inv_and_det_derivative_formulas, hx2, e2⟩ := (ideal_relation_iff_local_eq J K x).mp hJK
      exact (ideal_relation_iff_local_eq I K x).mpr
        ⟨dedekind_valuation_condition_1 ⊓ matrix_inv_and_det_derivative_formulas, ⟨hx1, hx2⟩,
          (comap_eq_on_smaller_open inf_le_left e1).trans (comap_eq_on_smaller_open inf_le_right e2)⟩
    ideal_sheaf_comap_mul := fun W X f I J => Scheme.IdealSheafData.ideal_sheaf_comap_mul I J f
    base_comp := fun X Y Z f g x => by simp
    isClosed_support := fun W I => I.support.isClosed
    ideal_sheaf_condition_1 := fun W I =>
      IsClosedImmersion.isClosedEmbedding (f := I.subschemeι)
    is_embedding_open_inclusion := fun W U => U.ι.isOpenEmbedding.toIsEmbedding
    is_open_coe := fun W U => U.2
    ideal_order_at_smooth_comap := order_comap_open
    order_eq_of_local_equivalence := h4
    scheme_field_eq_one := h1
    range_ι := fun W U => by simp
    range_subschemeι := fun W I => by simp
    support_mul := fun W I J => by
      rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup]
    ideal_sheaf_compatibility := fun W I h => (admissible_center_iff I).mp h
    closed_subset_condition := fun W T => by simp [coordinate_ideal_data]
    top_mul := fun W I => by simp
    ideal_restriction_condition := h2
    closed_restriction_condition := h3 }

theorem ideal_sheaf_locus_rules_of_hypotheses
    (h1 : marked_ideal_resolution_condition.{u}) (h2 : ideal_restriction_principle.{u})
    (h3 : ideal_base_change_rules.{u}) :
    IdealSheafLocusRules coordinate_ideal_data.{u} :=
  ideal_locus_rules_of_principle h1 h2 h3 ideal_locus_principle

end SchemeGeometry_7.dual_number_valuation_condition
