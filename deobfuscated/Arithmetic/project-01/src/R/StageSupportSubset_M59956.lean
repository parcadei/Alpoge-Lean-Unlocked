import Mathlib
import R.IsNoetherianOfIdealMorphism_M73586
import R.IdealSheafImageEqKernel_M61719
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.OrderLocusSubsetSupport_M99909
import R.MatrixMeasureMulLe_M80962
import R.StableUnderBaseChangedEndomorphism_M91027
import R.KrullDimensionLtTop_M30102
import R.ResolutionStepOfSmooth_M49351
import R.IdealSpecializationAxioms_M37858
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

namespace SchemeMorphisms_1

private theorem boundary_sequence_parameter_congr {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : X.IdealSheafData} {m₁ m₂ : ℕ}
    {E₁ E₂ : List X.IdealSheafData} (s₁ : IdealBoundarySequence p I₁ m₁ E₁)
    (s₂ : IdealBoundarySequence p I₂ m₂ E₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hE : E₁ = E₂)
    (h : HEq s₁ s₂) : s₁.toBlowupSequence_1 = s₂.toBlowupSequence_1 := by
  subst hI
  subst hm
  subst hE
  rw [eq_of_heq h]

theorem subscheme_agreement_comap {A B C : Scheme.{u}} (e : A ⟶ B) (J : B.IdealSheafData)
    (f g : B ⟶ C) (h : J.subschemeι ≫ f = J.subschemeι ≫ g) :
    (J.comap e).subschemeι ≫ (e ≫ f) = (J.comap e).subschemeι ≫ (e ≫ g) := by
  have : IsClosedImmersion (Limits.pullback.fst e J.subschemeι) := inferInstance
  have exists_det_difference_representation : J.comap e = Scheme.Hom.ker (Limits.pullback.fst e J.subschemeι) := rfl
  have hc := Limits.pullback.condition (f := e) (g := J.subschemeι)
  have key : Limits.pullback.fst e J.subschemeι ≫ (e ≫ f)
      = Limits.pullback.fst e J.subschemeι ≫ (e ≫ g) := by
    calc Limits.pullback.fst e J.subschemeι ≫ (e ≫ f)
        = (Limits.pullback.fst e J.subschemeι ≫ e) ≫ f := by rw [Category.assoc]
      _ = (Limits.pullback.snd e J.subschemeι ≫ J.subschemeι) ≫ f := by rw [hc]
      _ = Limits.pullback.snd e J.subschemeι ≫ (J.subschemeι ≫ f) := by rw [Category.assoc]
      _ = Limits.pullback.snd e J.subschemeι ≫ (J.subschemeι ≫ g) := by rw [h]
      _ = (Limits.pullback.snd e J.subschemeι ≫ J.subschemeι) ≫ g := by rw [Category.assoc]
      _ = (Limits.pullback.fst e J.subschemeι ≫ e) ≫ g := by rw [hc]
      _ = Limits.pullback.fst e J.subschemeι ≫ (e ≫ g) := by rw [Category.assoc]
  rw [exists_det_difference_representation, ← kernel_subscheme_iso_hom_comp (Limits.pullback.fst e J.subschemeι), Category.assoc,
    Category.assoc, key]

theorem stage_support_subset (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u}) (T : SchemeOverField.{u}) (s : T.UltrafilterSpecialization)
    (i : ℕ) (hi : i < s.length) (J : (s.extend_by_product i).IdealSheafData)
    (blo_104 : (((s.center i).support : Set ↥(s.extend_by_product i))) ⊆ ((J.support : Set ↥(s.extend_by_product i)))) :
    J ≤ s.center i :=
  combine_arithmetic_bounds.scheme_over_field_condition T.base (s.extend_by_product i) (s.structure_morphism_to_spec i ≫ T.structure_morphism_to_spec) (s.center i)
    (s.smooth_boundary_strata i hi) J blo_104

theorem normalized_gap_dimension_induction
    (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u})
    (P : ℕ → Prop) (h_arg_7930 : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A B : scheme_parameter_type.{u}) (hspec : BoundaryBaseChangeCompatibility P 0 A B)
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec, T.finite_type_ideal_condition hft)
    (hlen : 0 < T.boundary.length)
    (V : Scheme.{u}) (q : V ⟶ Spec (CommRingCat.of T.base)) (ψ : V ⟶ T.scheme)
    (hψ : AlgebraicGeometry.Etale ψ) (hq : AlgebraicGeometry.QuasiCompact q)
    (hcomp : ψ ≫ T.structure_morphism_to_spec = q)
    (hcov : order_at_least_locus T.ideal T.mult ⊆ Set.range ψ.base) :
    (T.pullback_scheme_data V q ψ).theta_value_entry_nonvanishing ∧
      scheme_data_compatible ψ (A (T.pullback_scheme_data V q ψ)).toBlowupSequence_1 (A T).toBlowupSequence_1 := by
  have := hV.charZero
  have hft : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec := hV.membership_eq
  have : AlgebraicGeometry.QuasiCompact T.structure_morphism_to_spec := hV.quasi_compact
  have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := hV.smooth
  have : AlgebraicGeometry.Etale ψ := hψ
  have : AlgebraicGeometry.QuasiCompact q := hq
  have : AlgebraicGeometry.Smooth ψ := inferInstance
  have := hV.is_noetherian_of_ideal_morphism
  have : AlgebraicGeometry.IsLocallyNoetherian T.scheme := inferInstance
  have uniform_number_field_tuple_estimate : (T.pullback_scheme_data V q ψ).theta_value_entry_nonvanishing := combine_arithmetic_bounds.scheme_condition_of_normalized_gap T hV V q ψ hcomp
  have h_finite_4 : AlgebraicGeometry.LocallyOfFiniteType q := uniform_number_field_tuple_estimate.membership_eq
  have h_loc_22810 : T.admissible_scheme_with_ideal := (T.order_bound_iff).2 hO
  have hP' : P (T.pullback_scheme_data V q ψ).dim := by
    refine h_arg_7930 _ _ ?_ hP
    exact combine_arithmetic_bounds.dimension_le_of_etale V T.scheme ψ hV.krull_dimension_lt_top
  have h_loc_12522 : (T.pullback_scheme_data V q ψ).admissible_scheme_with_ideal := by
    rw [SchemeOverField.order_bound_iff]
    intro x
    exact le_of_eq_of_le (ideal_order_at_smooth_comap T.base T.structure_morphism_to_spec ψ T.ideal x) (hO _)
  have h_loc_16078 : ideal_sheaf_order_condition T.base T.structure_morphism_to_spec T.ideal T.mult := hD hft
  have h_loc_14862 : ideal_sheaf_order_condition T.base q (T.ideal.comap ψ) T.mult :=
    combine_arithmetic_bounds.smooth_over_base_of_normalized_gap T hV V q ψ hcomp h_loc_16078
  have hD' : ∀ h_finite_74 : AlgebraicGeometry.LocallyOfFiniteType (T.pullback_scheme_data V q ψ).structure_morphism_to_spec,
      (T.pullback_scheme_data V q ψ).finite_type_ideal_condition h_finite_74 := fun _ => h_loc_14862
  have hj' : 0 < (T.pullback_scheme_data V q ψ).boundary.length := by
    simpa [SchemeOverField.pullback_boundary_eq_map] using hlen
  have positive_matrix_family_data : compatible_blowup_sequences ψ (A (T.pullback_scheme_data V q ψ)).toBlowupSequence_1 (A T).toBlowupSequence_1 :=
    hspec.marked_reduction_smooth_pullback T hV hP h_loc_22810 (hD _) hlen V q ψ hcomp uniform_number_field_tuple_estimate hP' h_loc_12522 (hD' _) hj'
  refine ⟨uniform_number_field_tuple_estimate, combine_arithmetic_bounds.blowup_sequence_pullback_compatibility V T.scheme ψ _ _ positive_matrix_family_data ?_ ?_⟩
  · intro i hi
    exact hspec.center_nonempty T hV hP h_loc_22810 (hD _) hlen i hi
  · intro i hi x hx
    exact hcov (combine_arithmetic_bounds.center_maps_to_order_at_least_locus T hV (A T) i hi x hx)

theorem initial_boundary_compatibility
    (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u})
    (P : ℕ → Prop) (h_arg_7930 : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A B : scheme_parameter_type.{u}) (hspec : BoundaryBaseChangeCompatibility P 0 A B)
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec, T.finite_type_ideal_condition hft)
    (h_le_66 : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec],
      ideal_multiplicity_condition T.base T.structure_morphism_to_spec T.ideal T.mult)
    (N : List T.scheme.IdealSheafData) (H₁ H₂ : T.scheme.IdealSheafData)
    (noe_100 : T.boundary = H₁ :: N)
    (hV₂ : (T.with_boundary (H₂ :: N)).theta_value_entry_nonvanishing)
    (hH₁ : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 T.base T.structure_morphism_to_spec T.ideal T.mult H₁)
    (hH₂ : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 T.base T.structure_morphism_to_spec T.ideal T.mult H₂) :
    (A T).toBlowupSequence_1.isomorphic_blowup_sequences (A (T.with_boundary (H₂ :: N))).toBlowupSequence_1 := by
  have := hV.charZero
  have hft : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec := hV.membership_eq
  have : AlgebraicGeometry.QuasiCompact T.structure_morphism_to_spec := hV.quasi_compact
  have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := hV.smooth
  have h_loc_17962 : ideal_sheaves_over_field T.structure_morphism_to_spec (H₁ :: N) := by
    rw [← noe_100]; exact hV.scheme_compatibility
  have h_loc_13015 : ideal_sheaves_over_field T.structure_morphism_to_spec (H₂ :: N) := hV₂.scheme_compatibility
  obtain ⟨V, ψ₁, ψ₂, hψ₁, hψ₂, hqc, h_finite_4, h_loc_15567, h_arg_5120, h_arg_8565, hidl, h_loc_20275, hNN, hmax⟩ :=
    combine_arithmetic_bounds.geometric_condition_1 T.base T.scheme T.structure_morphism_to_spec T.ideal T.mult hV.one_le_mult h_le_66 hO
      N H₁ H₂ h_loc_17962 h_loc_13015 hH₁ hH₂
  have : AlgebraicGeometry.Etale ψ₁ := hψ₁
  have : AlgebraicGeometry.Etale ψ₂ := hψ₂
  have : AlgebraicGeometry.QuasiCompact (ψ₁ ≫ T.structure_morphism_to_spec) := hqc
  have h_loc_24477 : ψ₂ ≫ (T.with_boundary (H₂ :: N)).structure_morphism_to_spec = ψ₁ ≫ T.structure_morphism_to_spec := h_loc_15567.symm
  obtain ⟨h_arg_1501, h_arg_9672⟩ :=
    normalized_gap_dimension_induction combine_arithmetic_bounds P h_arg_7930 A B hspec T hV hP hO hD
      (by simp [noe_100]) V (ψ₁ ≫ T.structure_morphism_to_spec) ψ₁ hψ₁ hqc rfl h_arg_5120
  obtain ⟨h_arg_12476, h_arg_6386⟩ :=
    normalized_gap_dimension_induction combine_arithmetic_bounds P h_arg_7930 A B hspec (T.with_boundary (H₂ :: N)) hV₂
      (by rw [SchemeOverField.with_boundary_dim]; exact hP) (fun x => hO x) (fun h2 => hD h2)
      (by simp [SchemeOverField.with_boundary_boundary])
      V (ψ₁ ≫ T.structure_morphism_to_spec) ψ₂ hψ₂ hqc h_loc_24477 h_arg_8565
  have : AlgebraicGeometry.Smooth (ψ₁ ≫ T.structure_morphism_to_spec) := h_arg_1501.smooth
  have : AlgebraicGeometry.LocallyOfFiniteType (ψ₁ ≫ T.structure_morphism_to_spec) := h_finite_4
  have h_loc_16377 : List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₂) (H₂ :: N) := by
    rw [noe_100]
    simp only [List.map_cons]
    rw [h_loc_20275, hNN]
  have h_loc_10516 : T.pullback_scheme_data V (ψ₁ ≫ T.structure_morphism_to_spec) ψ₁
      = (T.with_boundary (H₂ :: N)).pullback_scheme_data V (ψ₁ ≫ T.structure_morphism_to_spec) ψ₂ := by
    show SchemeOverField.mk T.base V (ψ₁ ≫ T.structure_morphism_to_spec) (T.ideal.comap ψ₁) T.mult
        (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary)
      = SchemeOverField.mk T.base V (ψ₁ ≫ T.structure_morphism_to_spec) (T.ideal.comap ψ₂) T.mult
        (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₂) (H₂ :: N))
    rw [hidl, h_loc_16377]
  have h_loc_10294 : (A (T.pullback_scheme_data V (ψ₁ ≫ T.structure_morphism_to_spec) ψ₁)).toBlowupSequence_1
      = (A ((T.with_boundary (H₂ :: N)).pullback_scheme_data V (ψ₁ ≫ T.structure_morphism_to_spec) ψ₂)).toBlowupSequence_1 :=
    boundary_sequence_parameter_congr _ _ hidl rfl h_loc_16377 (congr_arg_heq A h_loc_10516)
  rw [← h_loc_10294] at h_arg_6386
  obtain ⟨c, hc0, h_loc_11481, hcle⟩ :=
    combine_arithmetic_bounds.scheme_hypothesis_1 T.base V (ψ₁ ≫ T.structure_morphism_to_spec) (T.ideal.comap ψ₁) T.mult hV.one_le_mult
      (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary)
      (A (T.pullback_scheme_data V (ψ₁ ≫ T.structure_morphism_to_spec) ψ₁))
      (fun i hi => combine_arithmetic_bounds.locally_noetherian_tower_obj (T.pullback_scheme_data V (ψ₁ ≫ T.structure_morphism_to_spec) ψ₁) h_arg_1501
        (A (T.pullback_scheme_data V (ψ₁ ≫ T.structure_morphism_to_spec) ψ₁)) i hi)
      (fun i hi J blo_104 => stage_support_subset combine_arithmetic_bounds (T.pullback_scheme_data V (ψ₁ ≫ T.structure_morphism_to_spec) ψ₁)
        (A (T.pullback_scheme_data V (ψ₁ ≫ T.structure_morphism_to_spec) ψ₁)) i hi J blo_104)
  refine BlowupSequence_1.blowup_comparison_of_center_cover (A T).toBlowupSequence_1
    (A (T.with_boundary (H₂ :: N))).toBlowupSequence_1 combine_arithmetic_bounds.ideal_resolution_condition_holds h_arg_9672 h_arg_6386 ?_ ?_ ?_ ?_ c ?_ h_loc_11481 hcle
  · intro i hi x hx
    exact h_arg_5120 (combine_arithmetic_bounds.center_maps_to_order_at_least_locus T hV (A T) i hi x hx)
  · intro i hi x hx
    exact h_arg_8565 (combine_arithmetic_bounds.center_maps_to_order_at_least_locus (T.with_boundary (H₂ :: N)) hV₂
      (A (T.with_boundary (H₂ :: N))) i hi x hx)
  · intro i hi J blo_104
    exact stage_support_subset combine_arithmetic_bounds T (A T) i hi J (SetLike.coe_subset_coe.mpr blo_104)
  · intro i hi J blo_104
    exact stage_support_subset combine_arithmetic_bounds (T.with_boundary (H₂ :: N)) (A (T.with_boundary (H₂ :: N))) i hi J
      (SetLike.coe_subset_coe.mpr blo_104)
  · rw [hc0]
    exact subscheme_agreement_comap _ _ ψ₁ ψ₂ hmax

end SchemeMorphisms_1

end SchemeGeometry_7
