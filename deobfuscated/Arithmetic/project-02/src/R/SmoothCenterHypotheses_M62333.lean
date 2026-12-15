import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IsNoetherianOfIdealMorphism_M73586
import R.IdealSheafPullbackEqComap_M66304
import R.SchemeResolution_M84029
import R.MemSupportIffIdealLePrime_M40070
import R.EtaleCoordinateChart_M97060
import R.SpanEqTopOfBasicOpenCover_M69892
import R.MemOrderAtLeastLocus_M29553
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.SupportComapIso_M53566
import R.ContDiffClmApplyOfContDiff_M49707
import R.NoetherianSchemeCondition_M87560
import R.SmoothCenterHypotheses_M37205
import R.MarkedReductionOfResolution_M81549
import R.ExistsIndependentLinearProjections_M37445
import R.BoundaryOrderEqOne_M83030
import R.FiniteBoundaryStrata_M11374
import R.IsClosedOfSchemeSubset_M76036
import R.BoundaryIntersectionBounds_M42939
import R.IdealPropertyOfMemBoundary_M94147
import R.EventuallySiegelFamilyEstimate_M85715
import R.ExistsBoundAfterMatrixMap_M83336
import R.SmoothBoundaryListCondition_M77256
import R.AdmissibleCenterStalkNeBot_M23695
import R.CubicSplittingHeightTransfer_M17238
import R.SmoothPushforward_M01475
import R.SchemeIdealPrinciple_M07460
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.IdealListProperty_M16639
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

structure BoundaryIntersectionBound : Prop where
  boundary_index_lt :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (J : Finset (Fin T.boundary.length)),
        (exists_independent_linear_projections T.boundary J).Nonempty → J.card < scheme_complexity T.scheme
  smooth_boundary_strata :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ exists_independent_linear_projections T.boundary J,
          ∀ (pri_108 : IsOpen (⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            AlgebraicGeometry.Smooth
              ((boundary_open_ideal T.boundary J 𝒞 pri_108).subschemeι ≫ T.structure_morphism_to_spec)
  boundary_open_subscheme_property :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ exists_independent_linear_projections T.boundary J,
          ∀ (pri_108 : IsOpen (⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            boundary_resolution_condition T.structure_morphism_to_spec (boundary_open_ideal T.boundary J 𝒞 pri_108) T.boundary
  normalized_gap_basis_condition :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structure_morphism_to_spec) →
          boundary_resolution_condition T.structure_morphism_to_spec Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), ideal_morphism_condition π Z →
              ∀ D ∈ T.boundary, ∀ (x' : ↥X'),
                ∃ (U' : X'.Opens) (ε : ℕ),
                  x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
                    (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
                      (Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme) ⊆
                        (D.support : Set ↥T.scheme)) ∧
                    (D.comap π).comap U'.ι =
                      (transform_ideal_sheaf π Z D).comap U'.ι *
                        (pullback_ideal_sheaf π Z).comap U'.ι ^ ε
  subset_boundary_support_iff :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ C ∈ exists_independent_linear_projections T.boundary J,
          ∀ (i : Fin T.boundary.length),
            C ⊆ ((T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J
  normalized_gap_basis_criterion :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (J₀ : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ exists_independent_linear_projections T.boundary J₀,
          ∀ (pri_108 : IsOpen (⇑(indexed_ideal_product T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞))
            (X' : Scheme.{u}) (π : X' ⟶ T.scheme),
            ideal_morphism_condition π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) →
              ∀ (J : Finset (Fin T.boundary.length)),
                ∀ C' ∈ exists_independent_linear_projections
                    (transform_ideal_list_1 π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) T.boundary)
                    (Finset.image
                      (transformed_boundary_index π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) T.boundary) J),
                  ∀ (coordinate_values : ↥X'), IsGenericPoint coordinate_values C' →
                    coordinate_values ∉ (pullback_ideal_sheaf π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108)).support ∧
                      ∃ C ∈ exists_independent_linear_projections T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              ((pullback_ideal_sheaf π
                                (boundary_open_ideal T.boundary J₀ 𝒞 pri_108)).support :
                                  Set ↥X')) ∧
                            ∀ (ξ : ↥T.scheme), IsGenericPoint ξ C → π coordinate_values = ξ
  smooth_boundary_intersection :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (J : Finset (Fin T.boundary.length)),
        AlgebraicGeometry.Smooth ((indexed_ideal_product T.boundary J).subschemeι ≫ T.structure_morphism_to_spec)
  local_construction_eq :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData),
        ideal_morphism_condition π Z →
          ∀ x' ∉ (pullback_ideal_sheaf π Z).support,
            ∀ (A : T.scheme.IdealSheafData), ideal_order_at (A.comap π) x' = ideal_order_at A (π x')
  boundary_order_eq_one :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ D ∈ T.boundary, ∀ x ∈ D.support, ideal_order_at D x = 1

theorem boundary_bounds_of_intersection_bound (hR : BoundaryIntersectionBound.{u}) :
    BoundaryIntersectionBounds.{u} where
  boundary_index_lt := hR.boundary_index_lt
  is_open_component_union_pullback := by
    intro T hT Y k' hk q g hg hT' J 𝒞 h𝒞 pri_108
    exact SchemeGeometry_7.is_open_component_union_pullback T hT Y k' q g hT' J 𝒞 h𝒞 pri_108
  smooth_boundary_strata := hR.smooth_boundary_strata
  boundary_open_subscheme_property := hR.boundary_open_subscheme_property
  gap_basis_hypothesis := by
    intro T hT J 𝒞 h𝒞 pri_108
    exact SchemeGeometry_7.boundary_open_support T hT J 𝒞 h𝒞 pri_108
  normalized_gap_basis_condition := hR.normalized_gap_basis_condition
  flat_pullback_gap_basis_relation := by
    intro T hT Y k' hk q g hg hT' J C' hC'
    exact SchemeGeometry_7.flat_pullback_gap_basis_relation T hT Y k' q g hT' J C' hC'
  flat_pullback_gap_basis_comparison := by
    intro T hT Y k' hk q g hg hT' J C hC y hy
    exact SchemeGeometry_7.flat_pullback_gap_basis_comparison T hT Y k' q g hT' J C hC y hy
  gap_basis_condition_1 := by
    intro T hT Y q h eval2_smul_of_is_homogeneous hq hV J C' hC'
    have : AlgebraicGeometry.Flat h := inferInstance
    have hV' : (T.pullback_scheme_with_ideal_over_field Y T.base q h).theta_value_entry_nonvanishing := by
      rw [SchemeOverField.pullback_same_base]
      exact hV
    have e : boundary_index_map T Y T.base q h = pullback_boundary_index_2 T Y q h := by
      funext j
      apply Fin.ext
      rw [field_pullback_boundary_index_val, pullback_boundary_index_val_2]
    have hC'' : C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y T.base q h).boundary
        (Finset.image (boundary_index_map T Y T.base q h) J) := by
      rw [e]
      exact hC'
    exact SchemeGeometry_7.flat_pullback_gap_basis_relation T hT Y T.base q h hV' J C' hC''
  gap_basis_condition := by
    intro T hT Y q h eval2_smul_of_is_homogeneous hq hV J C hC y hy
    have : AlgebraicGeometry.Flat h := inferInstance
    have hV' : (T.pullback_scheme_with_ideal_over_field Y T.base q h).theta_value_entry_nonvanishing := by
      rw [SchemeOverField.pullback_same_base]
      exact hV
    have e : boundary_index_map T Y T.base q h = pullback_boundary_index_2 T Y q h := by
      funext j
      apply Fin.ext
      rw [field_pullback_boundary_index_val, pullback_boundary_index_val_2]
    obtain ⟨C', h_arg_2470, h_arg_13353, hgen⟩ :=
      SchemeGeometry_7.flat_pullback_gap_basis_comparison T hT Y T.base q h hV' J C hC y hy
    refine ⟨C', ?_, h_arg_13353, hgen⟩
    rw [← e]
    exact h_arg_2470
  disjoint_boundary_components := by
    intro T hT J C hC C' hC' eva_108
    exact SchemeGeometry_7.boundary_components_disjoint_1 T J (hR.smooth_boundary_intersection T hT J) C C' hC hC' eva_108
  finite_boundary_strata := by
    intro T hT J
    exact SchemeGeometry_7.finite_boundary_strata T hT J
  subset_boundary_support_iff := hR.subset_boundary_support_iff
  normalized_gap_basis_criterion := hR.normalized_gap_basis_criterion
  stage_dimension_le := by
    intro T hT s i hi
    have h := SchemeOverField.stage_dim_le_initial_dim SchemeGeometry_7.scheme_center_condition_1 hT s i hi
    rwa [SchemeOverField.stage_dim_eq_scheme_complexity] at h
  smooth_boundary_intersection := hR.smooth_boundary_intersection
  normalized_gap_basis_spec := by
    intro T hT s i hi
    exact SchemeOverField.theta_value_entry_nonvanishing.hom_congruence_of_trace_nondegenerate SchemeGeometry_7.scheme_ideal_principle hT s i hi
  normalized_gap_pullback := by
    intro T hT I hI
    exact SchemeGeometry_7.exists_uniform_order_bound T hT I hI
  local_construction_eq := hR.local_construction_eq
  boundary_order_eq_one := hR.boundary_order_eq_one
  gap_basis_conclusion := by
    intro T hT J 𝒞 h𝒞
    exact SchemeGeometry_7.boundary_component_union_open T hT J (hR.smooth_boundary_intersection T hT J) 𝒞 h𝒞
  normalized_gap_stability := by
    intro T hT E' hE
    apply SchemeOverField.ideal_list_property <;> assumption

structure SmoothCenterHypotheses_2 : Prop where
  normalized_gap_basis_bound_2 :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structure_morphism_to_spec) →
          boundary_resolution_condition T.structure_morphism_to_spec Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), ideal_morphism_condition π Z →
              ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
                (∀ x ∈ Z.support, ideal_order_at J x = (c : ℕ∞)) →
                  ∀ (J' : X'.IdealSheafData),
                    pullback_ideal_sheaf π Z ^ c * J' = J.comap π →
                      ∀ x' ∈ (pullback_ideal_sheaf π Z).support, ideal_order_at J' x' ≤ (c : ℕ∞)
  normalized_gap_condition :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structure_morphism_to_spec) →
          boundary_resolution_condition T.structure_morphism_to_spec Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), ideal_morphism_condition π Z →
              ∀ D ∈ T.boundary,
                ∀ C' : Set ↥X',
                  scheme_subset_condition C' ((transform_ideal_sheaf π Z D).support : Set ↥X') →
                    ∃ (coordinate_values : ↥X') (C : Set ↥T.scheme),
                      C' = closure ({coordinate_values} : Set ↥X') ∧
                        coordinate_values ∉ (pullback_ideal_sheaf π Z).support ∧
                          scheme_subset_condition C (D.support : Set ↥T.scheme) ∧
                            ¬ C ⊆ (Z.support : Set ↥T.scheme) ∧
                              C = closure ({π coordinate_values} : Set ↥T.scheme)
  monomial : BoundaryIntersectionBound.{u}

theorem smooth_hypotheses_of_bounds (hR : SmoothCenterHypotheses_2.{u}) : SmoothCenterHypotheses_1.{u} where
  ideal_resolution_property_holds := SchemeGeometry_7.ideal_resolution_property_holds
  normalized_gap_condition_1 := by
    intro T hT Z h_loc_6603 h_arg_8553 X' π hπ J c h_loc_11950 J' trace_bound_of_entry_bounds C' hC'
    have := hT.charZero
    have := hT.smooth
    have := hT.is_noetherian_of_ideal_morphism
    have := SchemeGeometry_7.locally_noetherian_of_ideal_morphism π Z hπ
    refine SchemeGeometry_7.transform_boundary_condition_1 T.structure_morphism_to_spec Z T.boundary h_arg_8553 π hπ
      J c h_loc_11950 J' trace_bound_of_entry_bounds C' hC'.1 hC'.2.1 ?_
    intro S hirr hsub hsup
    exact hC'.2.2 S hirr hsup hsub
  normalized_gap_order := by
    intro T hT L hL h_loc_23182 f I y
    have := hT.charZero
    have := hT.smooth
    exact SchemeGeometry_7.ideal_order_field_extension T.structure_morphism_to_spec (CommRingCat.ofHom f) I y
  normalized_gap_basis_bound_2 := hR.normalized_gap_basis_bound_2
  normalized_gap_boundary := by
    intro T hT L hL h_loc_23182 f hV M N hs
    exact SchemeGeometry_7.monomial_factorization_comap_1
      (CategoryTheory.Limits.pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) hs
  monomial_factorization_pullback := by
    intro T hT Y q h eval2_smul_of_is_homogeneous hq hV M N hs
    exact SchemeGeometry_7.monomial_factorization_comap h hs
  normalized_gap_factorization := by
    intro T hT
    have := hT.charZero
    have := hT.smooth
    have := hT.membership_eq
    have := hT.quasi_compact
    have := hT.is_noetherian_of_ideal_morphism
    exact SchemeGeometry_7.quasi_compact_smooth_boundary_condition T.structure_morphism_to_spec T.boundary hT.scheme_compatibility T.ideal
      hT.sheaf_membership_identity
  normalized_gap_basis_compatibility := by
    intro T hT M N M' N' hs hs'
    have := hT.charZero
    have := hT.smooth
    have := hT.membership_eq
    have := hT.quasi_compact
    have := hT.is_noetherian_of_ideal_morphism
    exact SchemeGeometry_7.locally_noetherian_smooth_boundary_condition T.structure_morphism_to_spec T.boundary hT.scheme_compatibility
      hT.sheaf_membership_identity hs hs'
  normalized_gap_condition := hR.normalized_gap_condition
  scheme_data_4 := boundary_bounds_of_intersection_bound hR.monomial

theorem marked_reduction_of_sequence_certificate (hR : SmoothCenterHypotheses_2.{u})
    (hres : scheme_resolution_property_3.{u}) (n : ℕ) (A B : scheme_parameter_type.{u})
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) :
    MarkedReductionCertificate (fun d => d ≤ n) ((scheme_data_of_resolution hres).specialization_step A) A :=
  IdealSheafPullback.marked_reduction_of_resolution (smooth_hypotheses_of_bounds hR) hres n A B hspec

end SchemeGeometry_7

end
