import Mathlib
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsFixedSlTriple_M06201
import R.SmoothCenterHypotheses_M37205
import R.BoundaryAdjustedIdealEqOfUnique_M50169
import R.FieldExtensionPullbackCondition_M03579
import R.BoundaryIntersectionBounds_M42939
import R.ExistsBoundAfterMatrixMap_M81686
import R.FlatTerminalTowerMap_M91048
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace RelativeSchemeDiagram

variable {T : SchemeOverField.{u}} {Y : Scheme.{u}} {g : Y ⟶ T.scheme}

theorem smooth_left (S : RelativeSchemeDiagram T g) [AlgebraicGeometry.Smooth g] :
    AlgebraicGeometry.Smooth S.left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) S.isPullback.flip ‹AlgebraicGeometry.Smooth g›

theorem left_comp_structure (S : RelativeSchemeDiagram T g) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (hq : g ≫ T.structure_morphism_to_spec = q) :
    S.left ≫ S.structure_morphism_to_spec = S.top ≫ q := by
  rw [← S.comp_structure_morphism_1, ← hq, ← Category.assoc, S.isPullback.w, Category.assoc]

theorem boundary_intersection_bound_of_comap (h_arg_190 : BoundaryIntersectionBounds.{u}) (S : RelativeSchemeDiagram T g)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (E : List S.ambient_scheme.IdealSheafData)
    (hE : SchemeOverField.boundary_list_relation (List.map (fun D => D.comap S.left) S.boundary) E)
    (hV : (S.scheme_with_boundary k' q E).theta_value_entry_nonvanishing) :
    (S.exists_fixed_sl_triple.pullback_scheme_with_ideal_over_field S.ambient_scheme k' (S.top ≫ q) S.left).theta_value_entry_nonvanishing :=
  h_arg_190.normalized_gap_stability (S.scheme_with_boundary k' q E) hV
    ((S.exists_fixed_sl_triple.pullback_scheme_with_ideal_over_field S.ambient_scheme k' (S.top ≫ q) S.left).boundary) hE.symm

theorem left_pullback_order_le (S : RelativeSchemeDiagram T g) (hT : T.theta_value_entry_nonvanishing)
    (hg : compatible_scheme_morphism T g)
    (h_loc_11950 : ∀ x : ↥S.underlying_scheme_1, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞)) (y : ↥S.ambient_scheme) :
    ideal_order_at (S.ideal.comap S.left) y ≤ (S.mult : ℕ∞) :=
  S.order_comap_le hT hg S.ideal _ h_loc_11950 y

end RelativeSchemeDiagram

theorem tower_certificate_pullback (hG : SmoothCenterHypotheses_1.{u}) (τ : IdealSheafLocusInvariance.{u}) (n : ℕ)
    (F h_arg_2337 : scheme_parameter_type.{u}) (hF : IdealSequenceCertificate (fun d => d ≤ n) F h_arg_2337)
    (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g]
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (hq : g ≫ T.structure_morphism_to_spec = q) :
    FlatSchemeRule τ F n T g T.base q := by
  have h_loc_21784 : compatible_scheme_morphism T g := smooth_base_change_condition_1 T hT g
  refine ⟨?_, ?_, ?_, ?_, h_loc_21784⟩
  · intro S h_loc_11950 E hE hV h_loc_13833
    have : AlgebraicGeometry.Smooth S.left := RelativeSchemeDiagram.smooth_left S
    exact hF.char_zero_scheme_condition_2 S.exists_fixed_sl_triple S.valid (le_trans S.dim_le hdim) h_loc_11950 S.ambient_scheme
      (S.top ≫ q) S.left (RelativeSchemeDiagram.left_comp_structure S q hq) E hE hV h_loc_13833
      (fun y => RelativeSchemeDiagram.left_pullback_order_le S hT h_loc_21784 h_loc_11950 y)
  · exact inferInstance
  · intro S h_monic_17 E hE h_loc_17476
    have : AlgebraicGeometry.Smooth S.left := RelativeSchemeDiagram.smooth_left S
    exact smooth_pullback_ideal_condition hG.scheme_data_4 τ S.exists_fixed_sl_triple h_monic_17
      S.ambient_scheme (S.top ≫ q) S.left (RelativeSchemeDiagram.left_comp_structure S q hq) E hE h_loc_17476
  · intro S E hE hV
    have : AlgebraicGeometry.Smooth S.left := RelativeSchemeDiagram.smooth_left S
    exact hG.smooth_pullback_boundary_data S.exists_fixed_sl_triple S.valid S.ambient_scheme
      (S.top ≫ q) S.left (RelativeSchemeDiagram.left_comp_structure S q hq)
      (RelativeSchemeDiagram.boundary_intersection_bound_of_comap hG.scheme_data_4 S T.base q E hE hV)
      E hE hV

end SchemeGeometry_7

end
