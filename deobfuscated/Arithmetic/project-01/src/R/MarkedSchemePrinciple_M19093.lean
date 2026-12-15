import Mathlib
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.SupportComapIso_M53566
import R.ExistsAlgebraicallyClosedLift_M67285
import R.MarkedIdealReductionOfTwoLe_M44920
import R.BoundaryIdealFactorization_M28420
import R.EventuallySiegelFamilyEstimate_M44529
import R.AdmissibleNonemptyCenter_M37079
import R.TransformBoundaryLength_M91976
import R.EventuallySiegelFamilyEstimate_M11996
import R.CubicSplittingHeightTransfer_M17238
import R.FiniteTypeSchemeReduction_M23214
import R.ProjectionLocallyOfFiniteType_M62783
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.EmptyOrderLocusComap_M47902
import R.ProperCenterCondition_M47130
import R.SchemeTowerOver_M88987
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

def marked_scheme_condition {k : Type u} [Field k] (D : MarkedScheme.{u} k) : Prop :=
  MarkedIdealReduction D.embedding_comparison_of_general_type D.structure_morphism_to_spec D.ideal 1 D.marked_scheme_locus D.center

theorem marked_scheme_principle (k : Type u) [Field k] :
    marked_scheme_property (fun D : MarkedScheme.{u} k => marked_scheme_condition D) := by
  intro D A e hD
  show MarkedIdealReduction (D.eventually_siegel_family_estimate e).embedding_comparison_of_general_type (D.eventually_siegel_family_estimate e).structure_morphism_to_spec (D.eventually_siegel_family_estimate e).ideal 1
      (D.eventually_siegel_family_estimate e).marked_scheme_locus (D.eventually_siegel_family_estimate e).center
  rw [MarkedScheme.transport_structure_morphism, MarkedScheme.transport_ideal_1, MarkedScheme.transport_center_eq_comap,
    MarkedScheme.transport_locus]
  exact MarkedIdealReduction.marked_transform_iso e hD

namespace BlowupSequence_2

def height_data_compatibility (hinv : IdealSheafLocusInvariance.{u}) (A : ℕ → scheme_parameter_type.{u}) (P : ℕ → Prop)
    (T : SchemeOverField.{u}) (h : SchemeConstructions_1.CubicSplittingHeightData P T) : Prop :=
  ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
      ((transformed_ideal_sheaf_tower T h.valid hinv A).proj (transformed_ideal_sheaf_tower T h.valid hinv A).length ≫
        (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec),
    ∀ uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.to_scheme_tower (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).SchemeTowerIdealConditions
        ((transformed_ideal_sheaf_tower T h.valid hinv A).proj (transformed_ideal_sheaf_tower T h.valid hinv A).length ≫
          (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec)
        ((transformed_ideal_sheaf_tower T h.valid hinv A).ideal (transformed_ideal_sheaf_tower T h.valid hinv A).length)
        (SchemeAlgebra.scheme_transform T h.valid).mult
        ((transformed_ideal_sheaf_tower T h.valid hinv A).boundary (transformed_ideal_sheaf_tower T h.valid hinv A).length),
      ∀ i < (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).length,
        marked_scheme_condition
          ((terminal_tower_data (SchemeAlgebra.scheme_transform T h.valid)
              (transformed_ideal_sheaf_tower T h.valid hinv A) hft
              [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
                (SchemeAlgebra.normalized_gap_ideal T h.valid)]
              (SchemeAlgebra.scheme_transform T h.valid).boundary.length
              (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) uniform_intermediate_valuation_condition_1).exp_bound_of_based_comparison i)

private theorem initial_boundary_member {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : IdealSheafTowerWithProjections p I m E) (D : (u.obj 0).IdealSheafData) (C : X.IdealSheafData)
    (hC : C ∈ E) (hD : D = C.comap u.toSchemeTowerOver.isoZero.hom) :
    D ∈ u.boundary 0 := by
  subst hD
  rw [u.boundary_zero]
  exact List.mem_map.2 ⟨C, hC, rfl⟩

private theorem tower_noetherian_stages {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : IdealSheafTowerWithProjections p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    {t : ℕ} (ht : t < u.length) (x : ↥(u.obj (t + 1)))
    (hx : ∃ J ∈ u.boundary t, (u.map t) x ∈ (J.support : Set ↥(u.obj t))) :
    ∃ J ∈ u.boundary (t + 1), x ∈ (J.support : Set ↥(u.obj (t + 1))) := by
  obtain ⟨J, blo_104, hJx⟩ := hx
  have h1 : x ∈ ⇑(u.map t) ⁻¹' (⋃ C ∈ u.boundary t, (C.support : Set ↥(u.obj t))) := by
    simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
    exact ⟨J, blo_104, hJx⟩
  have h2 := u.boundary_preimage_subset_union hN ht h1
  simp only [Set.mem_iUnion, exists_prop] at h2
  exact h2

private theorem noetherian_tower_boundary {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : IdealSheafTowerWithProjections p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    (D : ∀ t : ℕ, (u.obj t).IdealSheafData)
    (hD0 : D 0 ∈ u.boundary 0)
    (exists_square_parameter_configuration : ∀ t, t < u.length → ∀ x : ↥(u.obj (t + 1)),
      x ∈ ((D (t + 1)).support : Set ↥(u.obj (t + 1))) →
        (u.map t) x ∈ ((D t).support : Set ↥(u.obj t))) :
    ∀ t, t ≤ u.length → ∀ x : ↥(u.obj t), x ∈ ((D t).support : Set ↥(u.obj t)) →
      ∃ J ∈ u.boundary t, x ∈ (J.support : Set ↥(u.obj t)) := by
  intro t
  induction t with
  | zero =>
      intro _ x hx
      exact ⟨D 0, hD0, hx⟩
  | succ n ih =>
      intro hn x hx
      have hn' : n < u.length := hn
      exact tower_noetherian_stages u hN hn' x (ih (le_of_lt hn') _ (exists_square_parameter_configuration n hn' x hx))

private theorem noetherian_tower_centers {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : IdealSheafTowerWithProjections p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    (D : ∀ t : ℕ, (u.obj t).IdealSheafData)
    (hD0 : D 0 ∈ u.boundary 0)
    (exists_square_parameter_configuration : ∀ t, t < u.length → ∀ x : ↥(u.obj (t + 1)),
      x ∈ ((D (t + 1)).support : Set ↥(u.obj (t + 1))) →
        (u.map t) x ∈ ((D t).support : Set ↥(u.obj t)))
    (center_eq_comap_1 : ∀ t, t < u.length →
      ((u.center t).support : Set ↥(u.obj t)) ⊆ ((D t).support : Set ↥(u.obj t))) :
    ∀ i < u.length, marked_scheme_condition (u.exp_bound_of_based_comparison i) := by
  intro i hi
  refine MarkedIdealReduction.h_arg_5733 ?_
  intro x hx
  have hx' : x ∈ ((u.center i).support : Set ↥(u.obj i)) := hx
  obtain ⟨J, blo_104, hJx⟩ := noetherian_tower_boundary u hN D hD0 exists_square_parameter_configuration i (le_of_lt hi) x (center_eq_comap_1 i hi hx')
  exact (MarkedScheme.mem_boundary_iff_exists (u.exp_bound_of_based_comparison i) x).2 ⟨J, blo_104, hJx⟩

private theorem boundary_compatibility_dimension_bound (h_loc_6437 : ProperCenterCondition.{u}) (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → scheme_parameter_type.{u})
    (B : scheme_parameter_type.{u}) (j : ℕ) (hspec : BoundaryBaseChangeCompatibility P j (A j) B)
    (T S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing) (hdim : S.dim ≤ T.dim) (h_le_7061 : P T.dim)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hj : j < S.boundary.length)
    (hs : ∀ i < s.length, marked_scheme_condition (s.exp_bound_of_based_comparison i)) :
    ∀ i < (SchemeGeometry_1.extend_tower_with_ideals hinv T (SchemeConstructions_1.specialization_by_dimension A T) S s [] 0 j).length,
      marked_scheme_condition
        ((SchemeGeometry_1.extend_tower_with_ideals hinv T (SchemeConstructions_1.specialization_by_dimension A T) S s [] 0
          j).exp_bound_of_based_comparison i) := by
  have hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec) :=
    projection_locally_of_finite_type h_loc_6437 S hV s s.length le_rfl
  have h_loc_18869 : ideal_sheaves_over_field (s.proj s.length ≫ S.structure_morphism_to_spec) (s.boundary s.length) := by
    have h0 := (h_loc_6437.specialization_stage_condition S hV s.boundary_tower_of_maximal s.length le_rfl).scheme_compatibility
    rw [SchemeOverField.stage_structure_morphism_2, SchemeOverField.stage_boundary_1,
      IdealSheafTowerWithProjections.boundary_morphism_eq_proj_comp, IdealSheafTowerWithProjections.boundary_tower_of_maximal_boundary] at h0
    exact h0
  have h_loc_23664 : ideal_sheaves_over_field (s.proj s.length ≫ S.structure_morphism_to_spec)
      ([] ++ (s.boundary s.length).drop 0) := by
    rw [List.nil_append, List.drop_zero]
    exact h_loc_18869
  have hVc : (SchemeAlgebra.tower_terminal_scheme S s hft [] 0).theta_value_entry_nonvanishing :=
    tower_boundary_extension h_loc_6437 S hV s hft [] 0 h_loc_23664
  have h_le_7850 : (SchemeAlgebra.tower_terminal_scheme S s hft [] 0).dim ≤ T.dim :=
    h_loc_6437.terminal_boundary_extension_condition hV s hft [] 0 hdim
  have h_loc_13446 : P (SchemeAlgebra.tower_terminal_scheme S s hft [] 0).dim := hmono _ _ h_le_7850 h_le_7061
  have hbl : (s.boundary s.length).length = S.boundary.length + s.length :=
    IdealSheafTowerWithProjections.transform_boundary_length s s.length le_rfl
  have h_loc_8782 : j < ([] ++ (s.boundary s.length).drop 0).length := by
    simp only [List.nil_append, List.drop_zero, hbl]
    omega
  have hsep : ∀ C ∈ (s.boundary s.length).take 0,
      order_at_least_locus (s.ideal s.length) S.mult ∩ (C.support : Set ↥(s.obj s.length)) = ∅ := by
    intro C hC
    simp at hC
  have h_mem_1786 := SchemeConstructions.normalized_scheme_center h_loc_6437 S hV hV.one_le_mult hO s hft [] 0 hVc
  have h_loc_16078 := SchemeConstructions.boundary_sequence_finite_type_criterion h_loc_6437 S hV hV.one_le_mult hO s hft [] 0 hVc
  have h_mem_2158 : j < (SchemeAlgebra.tower_terminal_scheme S s hft [] 0).boundary.length := by
    rw [SchemeAlgebra.terminal_boundary_bound]
    exact h_loc_8782
  obtain ⟨Isr_100, bv, -, hD0, center_eq_comap_1, hbt, h_arg_13638, -, -⟩ :=
    hspec.shape (SchemeAlgebra.tower_terminal_scheme S s hft [] 0) hVc h_loc_13446 h_mem_1786 h_loc_16078 h_mem_2158
  obtain ⟨uniform_intermediate_valuation_condition_1, heq, -⟩ :=
    SchemeConstructions.specialization_by_dimension_induction h_loc_6437 hinv T P A B j hspec
      (SchemeConstructions_1.specialization_by_dimension A T) (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [] 0 hft
      h_le_7850 h_loc_13446 hVc h_loc_8782 hsep
  rw [heq]
  intro i hi
  refine IdealSheafTowerWithProjections.append_preserves_stage_property s _ hinv (fun DomainScaleBound => marked_scheme_condition DomainScaleBound)
    (marked_scheme_principle S.base) hs ?_ i hi
  have h_loc_3933 : (SchemeAlgebra.tower_terminal_scheme S s hft [] 0).boundary = s.boundary s.length := by
    rw [SchemeAlgebra.terminal_boundary_bound]
    simp
  have h_loc_12020 : (SchemeAlgebra.tower_terminal_scheme S s hft [] 0).boundary.get ⟨j, h_mem_2158⟩ ∈
      s.boundary s.length := by
    rw [← h_loc_3933]
    exact List.getElem_mem h_mem_2158
  refine noetherian_tower_centers _ ?_ Isr_100 ?_ ?_ ?_
  · intro n hn
    exact terminal_boundary_extension_1 h_loc_6437 S hV s hft [] 0 hVc
      (A j (SchemeAlgebra.tower_terminal_scheme S s hft [] 0)) n hn
  · exact initial_boundary_member
      ((SchemeTowerOver.to_scheme_tower (A j (SchemeAlgebra.tower_terminal_scheme S s hft [] 0)).toBlowupSequence_1).ideal_sheaf_tower_of_centers
        (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length) S.mult (s.boundary s.length) uniform_intermediate_valuation_condition_1)
      (Isr_100 0) ((SchemeAlgebra.tower_terminal_scheme S s hft [] 0).boundary.get ⟨j, h_mem_2158⟩) h_loc_12020 hD0
  · intro n hn x hx
    by_cases analytic_polynomial_condition_of_special_linear : bv = true ∧ n = 0
    · have h_loc_7992 : Isr_100 (n + 1) = (Isr_100 n).comap
          ((A j (SchemeAlgebra.tower_terminal_scheme S s hft [] 0)).transition_map n) := by
        obtain ⟨h_arg_12140, rfl⟩ := analytic_polynomial_condition_of_special_linear
        exact (hbt h_arg_12140).2.2
      rw [h_loc_7992] at hx
      have hx2 : x ∈ ((Isr_100 n).comap
          ((A j (SchemeAlgebra.tower_terminal_scheme S s hft [] 0)).transition_map n)).support := hx
      exact (mem_comap_support_iff _ _ x).1 hx2
    · rw [h_arg_13638 n hn analytic_polynomial_condition_of_special_linear] at hx
      exact transform_support_subset_preimage_1 _ _ _ hx
  · exact center_eq_comap_1

theorem proper_center_reduction (h_loc_6437 : ProperCenterCondition.{u}) (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → scheme_parameter_type.{u})
    (B : scheme_parameter_type.{u}) (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T : SchemeOverField.{u}) (h : SchemeConstructions_1.CubicSplittingHeightData P T)
    (h_loc_16015 : height_data_compatibility hinv A P T h) (h_arg_166 : T.mult = 1) (t : ℕ)
    (ht : t <
      (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (SchemeConstructions_1.specialization_by_dimension A T)).length) :
    MarkedIdealReduction
      ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv
        (SchemeConstructions_1.specialization_by_dimension A T)).boundary_tower_of_maximal.extend_by_product t)
      ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv
          (SchemeConstructions_1.specialization_by_dimension A T)).boundary_tower_of_maximal.structure_morphism_to_spec t ≫
        (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec)
      ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv
        (SchemeConstructions_1.specialization_by_dimension A T)).boundary_tower_of_maximal.ideal t) 1
      ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv
        (SchemeConstructions_1.specialization_by_dimension A T)).boundary_tower_of_maximal.product_extension_locus t)
      ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv
        (SchemeConstructions_1.specialization_by_dimension A T)).boundary_tower_of_maximal.center t) := by
  have hV : (SchemeAlgebra.scheme_transform T h.valid).theta_value_entry_nonvanishing := gap_ideal_center_admissibility h_loc_6437 P T h
  have hO := transform_order_le_mult h_loc_6437 P T h
  have h_loc_13833 : (SchemeAlgebra.scheme_transform T h.valid).dim ≤ T.dim :=
    h_loc_6437.transform_dim_le T h.valid
  have main : ∀ j : ℕ, j ≤ (SchemeAlgebra.scheme_transform T h.valid).boundary.length →
      ∀ i < (SchemeGeometry_1.iterated_ideal_tower hinv T (SchemeConstructions_1.specialization_by_dimension A T)
          (SchemeAlgebra.scheme_transform T h.valid) j).length,
        marked_scheme_condition ((SchemeGeometry_1.iterated_ideal_tower hinv T (SchemeConstructions_1.specialization_by_dimension A T)
          (SchemeAlgebra.scheme_transform T h.valid) j).exp_bound_of_based_comparison i) := by
    intro j
    induction j with
    | zero =>
        intro _ i hi
        rw [SchemeAlgebra.specialization_induction_step] at hi
        exact absurd hi (Nat.not_lt_zero i)
    | succ n ih =>
        intro hn
        have hnlt : n < (SchemeAlgebra.scheme_transform T h.valid).boundary.length := hn
        rw [SchemeAlgebra.boundary_specialization_induction_step]
        exact boundary_compatibility_dimension_bound h_loc_6437 hinv P hmono A B n (hspec n) T
          (SchemeAlgebra.scheme_transform T h.valid) hV h_loc_13833 h.dimension_condition hO _ hnlt
          (ih (le_of_lt hnlt))
  obtain ⟨hft, -, -, uniform_intermediate_valuation_condition_1, heq, -⟩ := splitting_height_specialization h_loc_6437 hinv P hmono A B hspec T h
  have key : ∀ i < (SchemeAlgebra.transformed_ideal_tower T h.valid hinv
      (SchemeConstructions_1.specialization_by_dimension A T)).length,
      marked_scheme_condition ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv
        (SchemeConstructions_1.specialization_by_dimension A T)).exp_bound_of_based_comparison i) := by
    rw [heq]
    intro i hi
    exact IdealSheafTowerWithProjections.append_preserves_stage_property _ _ hinv (fun DomainScaleBound => marked_scheme_condition DomainScaleBound)
      (marked_scheme_principle (SchemeAlgebra.scheme_transform T h.valid).base)
      (main _ le_rfl) (h_loc_16015 hft uniform_intermediate_valuation_condition_1) i hi
  have hk := key t ht
  unfold marked_scheme_condition at hk
  rw [IdealSheafTowerWithProjections.stage_locus_eq_product_locus] at hk
  rw [IdealSheafTowerWithProjections.boundary_tower_structure_map]
  exact hk

end BlowupSequence_2

end SchemeGeometry_7

end
