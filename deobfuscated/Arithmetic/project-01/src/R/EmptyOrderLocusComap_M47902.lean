import Mathlib
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.TransformEqComapConstruction_M47406
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.ExistsAffineOpenNeighborhood_M95754
import R.MemSupportComapOfMemSupport_M17658
import R.OrderLocusSubsetSupport_M99909
import R.MatrixMeasureMulLe_M80962
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryIdealFactorization_M28420
import R.TransformBoundaryLength_M91976
import R.EventuallySiegelFamilyEstimate_M11996
import R.CubicSplittingHeightTransfer_M17238
import R.FiniteTypeSchemeReduction_M23214
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.ProperCenterCondition_M47130
import R.ProperCenterBoundaryCompatibility_M89651
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace BlowupSequence_2

private theorem order_locus_eq_support (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) :
    order_at_least_locus A m = ((ideal_sheaf_transform k p A m).support : Set ↥P) := by
  have hlt : m - 1 < m := by omega
  have hd := order_locus_iterate k p A (r := m - 1) (m := m) hlt
  rw [show m - (m - 1) = 1 from by omega] at hd
  ext x
  rw [← hd]
  exact order_one_locus_iff_support _ x

private theorem restrict_ideal_sheaf_eq_comap {X : Scheme.{u}} (D : X.IdealSheafData) (V : X.Opens) :
    restrict_ideal_sheaf D V = D.comap V.ι := rfl

private theorem tower_support_order {k : Type u} [Field k]
    {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : IdealSheafTowerWithProjections p I m E) (H : X.IdealSheafData) (i : ℕ)
    (x : ↥(s.obj i))
    (hx : x ∈ ((SchemeGeometry_1.iterated_ideal_transform s H i).support : Set ↥(s.obj i))) :
    x ∈ ((s.toSchemeTowerOver.eventually_siegel_family_estimate i H).support : Set ↥(s.obj i)) := by
  have he := iterated_transform_eq_tower s H i
  rw [← he]
  exact hx

private theorem order_condition_locus (k : Type u) [Field k]
    [CharZero k] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (A H : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hH : ideal_sheaf_order_condition_1 k p A μ H) :
    order_at_least_locus A μ ⊆ (H.support : Set ↥P) := by
  intro x hx
  obtain ⟨U, _, hxU, h_mem_2233⟩ := hH x
  rcases h_mem_2233 with ⟨hdisj, _⟩ | ⟨_, _, _, h_loc_18213, h_arg_10308⟩
  · exact absurd hxU (Set.disjoint_left.1 hdisj hx)
  · have parabolic_automorphism_and_mul_inv : x ∈ ((ideal_sheaf_transform k p A μ).support : Set ↥P) := by
      rw [← order_locus_eq_support k p A μ hμ]
      exact hx
    have hbase : (U.ι).base (⟨x, hxU⟩ : ↥U) = x := rfl
    have h1 : (⟨x, hxU⟩ : ↥U) ∈ ((ideal_sheaf_transform k p A μ).comap U.ι).support := by
      refine AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_of_mem_support.2 ?_
      rw [hbase]
      exact parabolic_automorphism_and_mul_inv
    have hle : (H.comap U.ι) ≤ ((ideal_sheaf_transform k p A μ).comap U.ι) := by
      rw [← restrict_ideal_sheaf_eq_comap, ← restrict_ideal_sheaf_eq_comap, h_loc_18213]
      exact h_arg_10308
    have h2 : (⟨x, hxU⟩ : ↥U) ∈ (H.comap U.ι).support :=
      Scheme.IdealSheafData.support_antitone hle h1
    have h3 := AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_of_mem_support.1 h2
    rw [hbase] at h3
    exact h3

private theorem empty_order_locus_comap {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (n : ℕ) (blo_104 : order_at_least_locus J n = ∅) :
    order_at_least_locus (J.comap e.hom) n = ∅ := by
  rw [order_locus_comap_iso_1 e J n, blo_104, Set.preimage_empty]

private theorem locus_empty_of_comap_iso {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (n : ℕ) (blo_104 : order_at_least_locus (J.comap e.hom) n = ∅) :
    order_at_least_locus J n = ∅ := by
  rw [order_locus_comap_iso_1 e J n] at blo_104
  have hsurj : ∀ y : ↥Y, ∃ x : ↥X, e.hom x = y := by
    intro y
    refine ⟨e.inv y, ?_⟩
    simp
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  obtain ⟨x, hx⟩ := hsurj y
  have hmem : x ∈ (⇑e.hom ⁻¹' order_at_least_locus J n) := by
    simp only [Set.mem_preimage, hx]
    exact hy
  rw [blo_104] at hmem
  exact hmem

private theorem append_ideal_tower_compatibility {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : IdealSheafTowerWithProjections p I m E)
    (t : IdealSheafTowerWithProjections (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IdealSheafLocusInvariance.{u}) (n : ℕ)
    (ht : ∀ i : ℕ, i = t.length → order_at_least_locus (t.ideal i) n = ∅)
    (hs : t.length = 0 → ∀ i : ℕ, i = s.length → order_at_least_locus (s.ideal i) n = ∅) :
    order_at_least_locus ((s.append_reindexed_tower_maps t hinv).ideal (s.append_reindexed_tower_maps t hinv).length) n = ∅ := by
  have key : ∀ i : ℕ, i = s.length + t.length →
      order_at_least_locus ((s.append_reindexed_tower_maps t hinv).ideal i) n = ∅ := by
    rintro i rfl
    rw [IdealSheafTowerWithProjections.append_ideal_eq]
    rcases Nat.eq_zero_or_pos t.length with hz | hpos
    · have hle : s.length + t.length ≤ s.length := by omega
      have hobj : (s.initial_scheme_tower t).obj (s.length + t.length) = s.obj (s.length + t.length) :=
        IdealSheafTowerWithProjections.extend_obj_of_le_length s t hle
      rw [IdealSheafTowerWithProjections.extend_ideal_of_le_length s t hle]
      exact empty_order_locus_comap (eqToIso hobj) _ _                 (hs hz _ (by omega))
    · have hgt : s.length < s.length + t.length := by omega
      have hobj : (s.initial_scheme_tower t).obj (s.length + t.length)
          = t.obj (s.length + t.length - s.length) :=
        IdealSheafTowerWithProjections.concat_obj_of_length_lt_1 s t hgt
      rw [IdealSheafTowerWithProjections.concat_ideal_after_length s t hgt]
      exact empty_order_locus_comap (eqToIso hobj) _ _                 (ht _ (by omega))
  exact key _ (IdealSheafTowerWithProjections.append_length s t hinv)

private theorem specialization_of_order_bound (h_loc_6437 : ProperCenterCondition.{u}) (P : ℕ → Prop)
    (A : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (S : SchemeOverField.{u}) (h_mem_2400 : S.theta_value_entry_nonvanishing) (h_loc_8925 : 1 ≤ S.mult)
    (h_mem_2040 : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structure_morphism_to_spec))
    (Hc : (s.obj s.length).IdealSheafData)
    (h_loc_1738 : @ideal_sheaf_order_condition_1 S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.structure_morphism_to_spec) hft (s.ideal s.length) S.mult Hc)
    (keep : ℕ)
    (hVc : (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).theta_value_entry_nonvanishing)
    (h_arg_2624 : P (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).dim)
    (hN : ∀ i ≤ (IdealSheafTowerWithProjections.compatible_tower_of_centers
          (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep))).toSchemeTowerOver.length,
        AlgebraicGeometry.IsLocallyNoetherian
          ((IdealSheafTowerWithProjections.compatible_tower_of_centers
            (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep))).toSchemeTowerOver.obj i)) :
    ∀ i : ℕ, i = (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep)).length →
      order_at_least_locus ((A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep)).ideal i)
        (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).mult = ∅ := by
  rintro i rfl
  have := hft
  have := eval2_smul_of_is_homogeneous
  have : CharZero S.base := h_mem_2400.charZero
  have h_mem_1786 : (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).admissible_scheme_with_ideal :=
    SchemeConstructions.normalized_scheme_center h_loc_6437 S h_mem_2400 h_loc_8925 h_mem_2040 s hft [Hc] keep hVc
  have h_loc_16078 : (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).finite_type_ideal_condition hVc.membership_eq :=
    SchemeConstructions.boundary_sequence_finite_type_criterion h_loc_6437 S h_mem_2400 h_loc_8925 h_mem_2040 s hft [Hc] keep hVc
  have hj : 0 < (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).boundary.length := by
    rw [SchemeAlgebra.terminal_boundary_bound]
    simp
  obtain ⟨Isr_100, bv, _, finite_group_eq, _, submodule_geometry_eq, submodule_geometry, h_le_2747, _⟩ :=
    (hspec 0).shape (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep) hVc h_arg_2624 h_mem_1786 h_loc_16078 hj
  have h_loc_20128 : @ideal_sheaf_order_condition_1 S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.structure_morphism_to_spec) hft (SchemeConstructions.terminal_ideal_sheaf_1 S s hft) (multiplicity_bound S.mult) Hc :=
    positive_mark_ideal_resolution h_loc_6437 S.base (s.proj s.length ≫ S.structure_morphism_to_spec)
      (s.ideal s.length) S.mult h_loc_8925 (SchemeConstructions.terminal_ideal_order_bound h_loc_6437 S h_mem_2400 h_mem_2040 s) Hc h_loc_1738
  have h_loc_4516 : @ideal_sheaf_order_condition_1 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).base _
      (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).scheme
      (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).structure_morphism_to_spec hVc.membership_eq
      (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).ideal
      (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).mult Hc := by
    rw [SchemeAlgebra.tower_finite_type_reduction]
    exact @ideal_data_congr S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.structure_morphism_to_spec)
      (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).structure_morphism_to_spec hft hVc.membership_eq
      (SchemeConstructions.terminal_ideal_sheaf_1 S s hft) (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).ideal Hc Hc
      (multiplicity_bound S.mult)
      (SchemeAlgebra.terminal_scheme_property S s hft [Hc] keep).symm
      (SchemeConstructions.terminal_scheme_with_extra_boundary S s hft [Hc] keep).symm rfl h_loc_20128
  have h_loc_15764 : ∀ x : ↥(SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).scheme,
      ideal_order_at (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).ideal x
        ≤ (((SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).mult : ℕ) : ℕ∞) :=
    (SchemeOverField.order_bound_iff _).1 h_mem_1786
  have : CharZero (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).base := hVc.charZero
  have h_loc_6466 := projection_locally_of_finite_type h_loc_6437 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep)
    hVc (IdealSheafTowerWithProjections.compatible_tower_of_centers (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep)))
    (IdealSheafTowerWithProjections.compatible_tower_of_centers
      (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep))).length (le_refl _)
  have h_loc_6960 := smooth_tower_stages h_loc_6437 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep)
    hVc (IdealSheafTowerWithProjections.compatible_tower_of_centers (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep)))
    (IdealSheafTowerWithProjections.compatible_tower_of_centers
      (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep))).length (le_refl _)
  have h_loc_13952 := proper_center_boundary_compatibility h_loc_6437
    (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep) hVc h_loc_15764 Hc h_loc_4516
    (IdealSheafTowerWithProjections.compatible_tower_of_centers (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep)))
    (IdealSheafTowerWithProjections.compatible_tower_of_centers
      (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep))).length (le_refl _)
  have h_subset_40 := @order_condition_locus
    (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).base _ _ _
    ((IdealSheafTowerWithProjections.compatible_tower_of_centers (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep))).proj
        (IdealSheafTowerWithProjections.compatible_tower_of_centers
          (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep))).length ≫
      (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).structure_morphism_to_spec) h_loc_6960 h_loc_6466
    ((IdealSheafTowerWithProjections.compatible_tower_of_centers (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep))).ideal
      (IdealSheafTowerWithProjections.compatible_tower_of_centers
        (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep))).length)
    (SchemeGeometry_1.iterated_ideal_transform
      (IdealSheafTowerWithProjections.compatible_tower_of_centers (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep))) Hc
      (IdealSheafTowerWithProjections.compatible_tower_of_centers
        (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep))).length)
    (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).mult hVc.one_le_mult h_loc_13952
  have h0 : Isr_100 0 = Hc.comap (IdealSheafTowerWithProjections.compatible_tower_of_centers
      (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep))).toSchemeTowerOver.isoZero.hom := by
    rw [finite_group_eq]
    rfl
  have exists_square_parameter_configuration : ∀ tt : ℕ, tt < (IdealSheafTowerWithProjections.compatible_tower_of_centers
        (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep))).toSchemeTowerOver.length →
      Isr_100 (tt + 1) = transform_ideal_sheaf
               ((IdealSheafTowerWithProjections.compatible_tower_of_centers
                 (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep))).toSchemeTowerOver.map tt)
               ((IdealSheafTowerWithProjections.compatible_tower_of_centers
                 (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep))).toSchemeTowerOver.center tt) (Isr_100 tt) ∨
        Isr_100 (tt + 1) = (Isr_100 tt).comap
          ((IdealSheafTowerWithProjections.compatible_tower_of_centers
            (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep))).toSchemeTowerOver.map tt) := by
    intro tt h_loc_16547
    by_cases hb : bv = true ∧ tt = 0
    · obtain ⟨hb1, hb2⟩ := hb
      subst hb2
      exact Or.inr (submodule_geometry_eq hb1).2.2
    · exact Or.inl (submodule_geometry tt h_loc_16547 hb)
  have h_loc_22614 := SchemeTowerOver.square_parameters_at_initial_stage
    (IdealSheafTowerWithProjections.compatible_tower_of_centers
      (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep))).toSchemeTowerOver hN Hc Isr_100 h0 exists_square_parameter_configuration
    (IdealSheafTowerWithProjections.compatible_tower_of_centers
      (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep))).length (le_refl _)
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx2 := tower_support_order _ _ _ _ (h_subset_40 hx)
  have hmem : x ∈ order_at_least_locus (IdealBoundarySequence.boundary_product_ideal
        (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep)))
        (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep).mult ∩
      (((Isr_100 (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep)).length).support) :
        Set ↥((A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep)).extend_by_product
          (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [Hc] keep)).length)) :=
    ⟨hx, h_loc_22614 hx2⟩
  rw [h_le_2747] at hmem
  exact hmem

theorem height_data_boundary_transform (h_loc_6437 : ProperCenterCondition.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → scheme_parameter_type.{u})
    (B : scheme_parameter_type.{u}) (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T : SchemeOverField.{u}) (h : SchemeConstructions_1.CubicSplittingHeightData P T) :
    order_at_least_locus
        ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv (SchemeConstructions_1.specialization_by_dimension A T)).ideal
          (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (SchemeConstructions_1.specialization_by_dimension A T)).length)
        (SchemeAlgebra.boundary_length_1 T) = ∅ := by
  obtain ⟨hft, hVc, h_arg_2624, uniform_intermediate_valuation_condition_1, heq, hcs⟩ := splitting_height_specialization h_loc_6437 hinv P hmono A B hspec T h
  have h_loc_8276 : (SchemeAlgebra.scheme_transform T h.valid).theta_value_entry_nonvanishing := gap_ideal_center_admissibility h_loc_6437 P T h
  have h_loc_25098 := transform_order_le_mult h_loc_6437 P T h
  have h_loc_647 : AlgebraicGeometry.Smooth
      ((transformed_ideal_sheaf_tower T h.valid hinv A).proj (transformed_ideal_sheaf_tower T h.valid hinv A).length ≫
        (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec) :=
    smooth_tower_stages h_loc_6437 (SchemeAlgebra.scheme_transform T h.valid) h_loc_8276
      (transformed_ideal_sheaf_tower T h.valid hinv A) (transformed_ideal_sheaf_tower T h.valid hinv A).length (le_refl _)
  have h_loc_20785 : @ideal_sheaf_order_condition_1 (SchemeAlgebra.scheme_transform T h.valid).base _
      ((transformed_ideal_sheaf_tower T h.valid hinv A).obj (transformed_ideal_sheaf_tower T h.valid hinv A).length)
      ((transformed_ideal_sheaf_tower T h.valid hinv A).proj (transformed_ideal_sheaf_tower T h.valid hinv A).length ≫
        (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec) hft
      ((transformed_ideal_sheaf_tower T h.valid hinv A).ideal (transformed_ideal_sheaf_tower T h.valid hinv A).length)
      (SchemeAlgebra.scheme_transform T h.valid).mult
      (SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)) :=
    proper_center_boundary_compatibility h_loc_6437 (SchemeAlgebra.scheme_transform T h.valid) h_loc_8276 h_loc_25098
      (SchemeAlgebra.normalized_gap_ideal T h.valid) (gap_basis_membership h_loc_6437 P T h)
      (transformed_ideal_sheaf_tower T h.valid hinv A) (transformed_ideal_sheaf_tower T h.valid hinv A).length (le_refl _)
  have h_loc_4955 : ∀ i ≤ (IdealSheafTowerWithProjections.compatible_tower_of_centers
        (A 0 (finite_type_blowup_projection T h.valid hinv A hft))).toSchemeTowerOver.length,
      AlgebraicGeometry.IsLocallyNoetherian
        ((IdealSheafTowerWithProjections.compatible_tower_of_centers
          (A 0 (finite_type_blowup_projection T h.valid hinv A hft))).toSchemeTowerOver.obj i) := by
    intro i hi
    exact terminal_boundary_extension_1 h_loc_6437 (SchemeAlgebra.scheme_transform T h.valid) h_loc_8276
      (transformed_ideal_sheaf_tower T h.valid hinv A) hft
      [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)]
      (SchemeAlgebra.scheme_transform T h.valid).boundary.length hVc
      (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) i hi
  have hei_109 := specialization_of_order_bound h_loc_6437 P A B hspec
    (SchemeAlgebra.scheme_transform T h.valid) h_loc_8276 h_loc_8276.one_le_mult h_loc_25098
    (transformed_ideal_sheaf_tower T h.valid hinv A) hft h_loc_647
    (SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
      (SchemeAlgebra.normalized_gap_ideal T h.valid)) h_loc_20785
    (SchemeAlgebra.scheme_transform T h.valid).boundary.length hVc h_arg_2624 h_loc_4955
  rw [heq, ← SchemeAlgebra.scheme_transform_mult T h.valid]
  refine append_ideal_tower_compatibility (transformed_ideal_sheaf_tower T h.valid hinv A)
    (terminal_tower_data (SchemeAlgebra.scheme_transform T h.valid) (transformed_ideal_sheaf_tower T h.valid hinv A) hft
      [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)]
      (SchemeAlgebra.scheme_transform T h.valid).boundary.length
      (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) uniform_intermediate_valuation_condition_1) hinv
    (SchemeAlgebra.scheme_transform T h.valid).mult ?_ ?_
  · rintro i rfl
    refine Eq.trans (hcs (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1.length
      (le_refl _)) ?_
    rw [← SchemeAlgebra.tower_finite_type_reduction (SchemeAlgebra.scheme_transform T h.valid)
      (transformed_ideal_sheaf_tower T h.valid hinv A) hft
      [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)]
      (SchemeAlgebra.scheme_transform T h.valid).boundary.length]
    exact hei_109 _ rfl
  · intro hz i hi
    subst hi
    refine locus_empty_of_comap_iso
      (SchemeTowerOver.to_scheme_tower (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).isoZero
      _ _ ?_
    refine Eq.trans (hcs 0 (Nat.zero_le _)) ?_
    rw [← SchemeAlgebra.tower_finite_type_reduction (SchemeAlgebra.scheme_transform T h.valid)
      (transformed_ideal_sheaf_tower T h.valid hinv A) hft
      [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)]
      (SchemeAlgebra.scheme_transform T h.valid).boundary.length]
    exact hei_109 0 hz.symm

private theorem comap_ne_top_of_surjective_2 {X Y : Scheme.{u}} (f : Y ⟶ X)
    (hf : ∀ x : ↥X, ∃ y : ↥Y, f.base y = x) (J : X.IdealSheafData) (blo_104 : J ≠ ⊤) :
    J.comap f ≠ ⊤ := by
  intro htop
  refine blo_104 ((Scheme.IdealSheafData.eq_top_iff_support_empty J).2 ?_)
  have h0 : ((J.comap f).support : Set ↥Y) = ∅ :=
    (Scheme.IdealSheafData.eq_top_iff_support_empty (J.comap f)).1 htop
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨y, hy⟩ := hf x
  have h1 : (1 : ℕ∞) ≤ ideal_order_at J (f.base y) := by
    rw [hy]
    exact (one_le_ideal_order_iff_mem_support J x).2 hx
  have h2 : y ∈ ((J.comap f).support : Set ↥Y) :=
    (one_le_ideal_order_iff_mem_support (J.comap f) y).1
      (le_trans h1 (order_le_comap_order f J y))
  rw [h0] at h2
  exact (Set.mem_empty_iff_false y).1 h2

private theorem eq_to_hom_base_surjective {X Y : Scheme.{u}} (h : X = Y) (x : ↥Y) :
    ∃ y : ↥X, (CategoryTheory.eqToHom h).base y = x := by
  subst h
  refine ⟨x, ?_⟩
  simp

private theorem exists_inv_base_preimage {X Y : Scheme.{u}} (e : X ≅ Y) (x : ↥X) :
    ∃ y : ↥Y, e.inv.base y = x := by
  refine ⟨e.hom.base x, ?_⟩
  exact congrArg (fun f : X ⟶ X => f.base x) e.hom_inv_id

private theorem length_pos_of_cons {α : Type*} {L : List α} {a : α} {M : List α}
    (h : L = a :: M) : 0 < L.length := by
  subst h
  exact Nat.succ_pos _

private theorem extend_ideal_tower_condition {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : IdealSheafTowerWithProjections p I m E)
    (t : IdealSheafTowerWithProjections (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IdealSheafLocusInvariance.{u})
    (hs : ∀ i < s.length, s.center i ≠ ⊤)
    (ht : ∀ i < t.length, t.center i ≠ ⊤) :
    ∀ i < (s.append_reindexed_tower_maps t hinv).length, (s.append_reindexed_tower_maps t hinv).center i ≠ ⊤ := by
  intro i hi
  rw [IdealSheafTowerWithProjections.append_length] at hi
  rw [IdealSheafTowerWithProjections.append_underlying_tower]
  rcases lt_trichotomy i s.length with hlt | hmid | hgt
  · rw [IdealSheafTowerWithProjections.append_center_of_lt_length s t hlt]
    exact comap_ne_top_of_surjective_2 _ (eq_to_hom_base_surjective _) _ (hs i hlt)
  · subst hmid
    rw [IdealSheafTowerWithProjections.append_center_at_length_2 s t]
    refine comap_ne_top_of_surjective_2 _ (eq_to_hom_base_surjective _) _ ?_
    refine comap_ne_top_of_surjective_2 _ (exists_inv_base_preimage _) _ ?_
    exact ht 0 (by omega)
  · rw [IdealSheafTowerWithProjections.concat_center_of_length_lt s t hgt]
    exact comap_ne_top_of_surjective_2 _ (eq_to_hom_base_surjective _) _ (ht _ (by omega))

theorem boundary_compatibility_of_height_data (h_loc_6437 : ProperCenterCondition.{u}) (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → scheme_parameter_type.{u})
    (B : scheme_parameter_type.{u}) (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T : SchemeOverField.{u}) (h : SchemeConstructions_1.CubicSplittingHeightData P T) :
    ∀ i < (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (SchemeConstructions_1.specialization_by_dimension A T)).length,
      (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (SchemeConstructions_1.specialization_by_dimension A T)).center i
        ≠ ⊤ := by
  obtain ⟨hft, hVc, hP, uniform_intermediate_valuation_condition_1, heq, _⟩ :=
    splitting_height_specialization h_loc_6437 hinv P hmono A B hspec T h
  have hV : (SchemeAlgebra.scheme_transform T h.valid).theta_value_entry_nonvanishing := gap_ideal_center_admissibility h_loc_6437 P T h
  have hO := transform_order_le_mult h_loc_6437 P T h
  have h_mem_1786 : (finite_type_blowup_projection T h.valid hinv A hft).admissible_scheme_with_ideal :=
    SchemeConstructions.normalized_scheme_center h_loc_6437 (SchemeAlgebra.scheme_transform T h.valid) hV
      hV.one_le_mult hO (transformed_ideal_sheaf_tower T h.valid hinv A) hft
      [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)]
      (SchemeAlgebra.scheme_transform T h.valid).boundary.length hVc
  have h_loc_16078 : (finite_type_blowup_projection T h.valid hinv A hft).finite_type_ideal_condition hVc.membership_eq :=
    SchemeConstructions.boundary_sequence_finite_type_criterion h_loc_6437 (SchemeAlgebra.scheme_transform T h.valid) hV
      hV.one_le_mult hO (transformed_ideal_sheaf_tower T h.valid hinv A) hft
      [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)]
      (SchemeAlgebra.scheme_transform T h.valid).boundary.length hVc
  have hb : (finite_type_blowup_projection T h.valid hinv A hft).boundary =
      SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
          (SchemeAlgebra.normalized_gap_ideal T h.valid) ::
        ((transformed_ideal_sheaf_tower T h.valid hinv A).boundary
          (transformed_ideal_sheaf_tower T h.valid hinv A).length).drop
            (SchemeAlgebra.scheme_transform T h.valid).boundary.length :=
    SchemeAlgebra.terminal_boundary_bound (SchemeAlgebra.scheme_transform T h.valid)
      (transformed_ideal_sheaf_tower T h.valid hinv A) hft
      [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)]
      (SchemeAlgebra.scheme_transform T h.valid).boundary.length
  have noe_100 : 0 < (finite_type_blowup_projection T h.valid hinv A hft).boundary.length :=
    length_pos_of_cons hb
  have uniform_point_valuation_bound := (hspec 0).center_nonempty (finite_type_blowup_projection T h.valid hinv A hft) hVc hP h_mem_1786 h_loc_16078 noe_100
  have h_gt_5 := induction_of_splitting_height h_loc_6437 hinv P hmono A B hspec T h
    (SchemeAlgebra.scheme_transform T h.valid).boundary.length (le_refl _)
  rw [heq]
  refine extend_ideal_tower_condition _ _ _ (And.left (And.right h_gt_5)) ?_
  intro i hi htop
  have hi' : i < (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).length := hi
  exact (uniform_point_valuation_bound i hi').ne_empty
    ((Scheme.IdealSheafData.eq_top_iff_support_empty _).1 htop)

end BlowupSequence_2

end SchemeGeometry_7

end
