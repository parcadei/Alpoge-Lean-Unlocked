import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IrreducibleComponentNotSubsetSupport_M07676
import R.IsNoetherianOfIdealMorphism_M73586
import R.IdealSheafImageEqKernel_M61719
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.MapComapClosedImmersion_M18840
import R.StableUnderBaseChangedEndomorphism_M91027
import R.CoeIrreducibleClosedImage_M89387
import R.KrullDimensionLtTop_M30102
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.BoundaryIdealsEq_M76172
import R.SmoothPushforward_M01475
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem krull_dim_ne_bot_of_nonempty (X : Scheme.{u}) [Nonempty ↥X] :
    topologicalKrullDim ↥X ≠ ⊥ := by
  intro hb
  have hb' : Order.krullDim (IrreducibleCloseds ↥X) = ⊥ := hb
  have hE : IsEmpty (IrreducibleCloseds ↥X) := Order.krullDim_eq_bot_iff.mp hb'
  obtain ⟨x⟩ := ‹Nonempty ↥X›
  exact hE.false ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩

theorem one_le_complexity_of_nonempty (X : Scheme.{u}) [Nonempty ↥X] : 1 ≤ scheme_complexity X := by
  rw [scheme_complexity_eq]
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp (krull_dim_ne_bot_of_nonempty X)
  rw [← hn, succ_bound_coe]
  exact Nat.le_add_left 1 _

theorem complexity_eq_zero_of_empty (X : Scheme.{u}) [IsEmpty ↥X] : scheme_complexity X = 0 := by
  have hE : IsEmpty (IrreducibleCloseds ↥X) := by
    constructor
    intro C
    obtain ⟨x, -⟩ := C.2.1
    exact isEmptyElim x
  have h : topologicalKrullDim ↥X = ⊥ := Order.krullDim_eq_bot_iff.mpr hE
  rw [scheme_complexity_eq, h, dimension_index_bot]

private theorem subscheme_homeomorph_range {X : Scheme.{u}} (D : X.IdealSheafData) :
    Nonempty (↥D.subscheme ≃ₜ ↥(Set.range ⇑D.subschemeι)) :=
  ⟨(Scheme.Hom.isClosedEmbedding D.subschemeι).toIsEmbedding.toHomeomorph⟩

private theorem subscheme_range_closed {X : Scheme.{u}} (D : X.IdealSheafData) :
    IsClosed (Set.range ⇑D.subschemeι) :=
  (Scheme.Hom.isClosedEmbedding D.subschemeι).isClosed_range

theorem subscheme_complexity_lt (X : Scheme.{u}) [Nonempty ↥X]
    (hfin : topologicalKrullDim ↥X < ⊤) (D : X.IdealSheafData) (hD : ideal_sheaf_condition_3 D) :
    scheme_complexity D.subscheme < scheme_complexity X := by
  rcases isEmpty_or_nonempty ↥D.subscheme with hem | eva_108
  · have := hem
    rw [complexity_eq_zero_of_empty D.subscheme]
    exact lt_of_lt_of_le Nat.zero_lt_one (one_le_complexity_of_nonempty X)
  · have := eva_108
    obtain ⟨e⟩ := subscheme_homeomorph_range D
    have hrange : Set.range ⇑D.subschemeι = (D.support : Set ↥X) :=
      Scheme.IdealSheafData.range_subschemeι D
    refine krull_dim_lt_of_no_component X D.subscheme (Set.range ⇑D.subschemeι)
      (subscheme_range_closed D) ?_ ?_ hfin e
    · exact Set.range_nonempty _
    · intro C hC hsub
      rw [hrange] at hsub
      exact hD.irreducible_component_not_subset_support hC hsub

theorem is_open_component_subset {X : Type u} [TopologicalSpace X]
    [NoetherianSpace X] (P : Set X) : IsOpen {x : X | connectedComponent x ⊆ P} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨connectedComponent x, ?_, open_connected_component_noetherian X x,
    mem_connectedComponent⟩
  intro y hy
  show connectedComponent y ⊆ P
  rw [← connectedComponent_eq hy]
  exact hx

theorem is_open_component_locus (X : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian X] (D : X.IdealSheafData) (P : Set ↥X) :
    IsOpen {x : ↥D.subscheme | connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' P} := by
  have := SchemeGeometry_7.noetherian_space_subscheme D
  exact is_open_component_subset _

theorem compatible_tower_admissible (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (_hm : 1 ≤ T.mult)
    (s : T.UltrafilterSpecialization) : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower :=
  IdealBoundarySequence.compatible_tower_admissible_1 scheme_ideal_principle hV s

theorem is_open_boundary_component_order_locus (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' order_at_least_locus T.ideal T.mult} := by
  have := hV.is_noetherian_of_ideal_morphism
  have hN : NoetherianSpace ↥T.scheme := inferInstance
  obtain ⟨e⟩ := subscheme_homeomorph_range (T.boundary.get ⟨j, hj⟩)
  have : NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    noetherianSpace_of_surjective _ e.symm.continuous e.symm.surjective
  exact is_open_component_subset _

theorem boundary_component_subset_order (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length) :
    IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' order_at_least_locus T.ideal T.mult} :=
  is_open_component_locus T.scheme
    (T.boundary.get ⟨j, hj⟩) (order_at_least_locus T.ideal T.mult)

private theorem boundary_get_mem (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
  simp

theorem boundary_step_spec (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    (eva_108 : (order_at_least_locus T.ideal T.mult).Nonempty) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) :
    (SchemeGeometry.replace_boundary_data T j hj I₀ E₀).dim < T.dim := by
  obtain ⟨x, -⟩ := eva_108
  have : Nonempty ↥T.scheme := ⟨x⟩
  have module_condition_of_valuation_and_aut : ideal_sheaf_over_field_condition T.structure_morphism_to_spec (T.boundary.get ⟨j, hj⟩) :=
    hV.scheme_compatibility.1 _ (boundary_get_mem T j hj)
  have h_loc_21380 : ideal_sheaf_condition_3 (T.boundary.get ⟨j, hj⟩) := module_condition_of_valuation_and_aut.1
  have hlt := subscheme_complexity_lt T.scheme
    hV.krull_dimension_lt_top (T.boundary.get ⟨j, hj⟩) h_loc_21380
  exact hlt

structure BoundaryResolutionConditions (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) : Prop where
  exists_boundary_ideal : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → T.admissible_scheme_with_ideal →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ J : T.scheme.IdealSheafData,
        SchemeGeometry.boundary_ideal_sheaf T j hj ^ T.mult * J = T.ideal
  normalized_basis_local_condition : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤ → (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
        (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower),
        (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
            (SchemeGeometry.boundary_ideals T) s hpr).SchemeTowerIdealConditions
          T.structure_morphism_to_spec T.ideal T.mult T.boundary
  normalized_basis_ideal_condition : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤ →
      ∀ (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj)),
      (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
        (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower),
        (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
            (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
              (SchemeGeometry.boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
          T.structure_morphism_to_spec T.ideal T.mult T.boundary
  identity_boundary_condition : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj)
  normalized_gap_reduction : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤ → (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing
  normalized_gap_basis_criterion_1 : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤ → (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing
  normalized_basis_chart_condition : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤ → (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
        (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (i : ℕ),
        i ≤ s.length →
        ∀ x : ↥((SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
            (SchemeGeometry.boundary_ideals T) s hpr).obj i),
          ideal_order_at ((SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
            (SchemeGeometry.boundary_ideals T) s hpr).ideal_transform_tower T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  normalized_basis_boundary_condition : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤ →
      ∀ (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj)),
      (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
        (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (i : ℕ),
        i ≤ s.length + 1 →
        ∀ x : ↥((SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
            (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
              (SchemeGeometry.boundary_at_index T j hj) s hpr)).obj i),
          ideal_order_at ((SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
            (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
              (SchemeGeometry.boundary_at_index T j hj) s hpr)).ideal_transform_tower T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  boundary_specialization_of_resolution : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤ → (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
        (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower),
        order_at_least_locus (s.ideal s.length) T.mult = (∅ : Set ↥(s.extend_by_product s.length)) →
        (order_at_least_locus ((SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
              (SchemeGeometry.boundary_ideals T) s hpr).ideal_transform_tower T.ideal T.mult s.length) T.mult ∩
            ((Scheme.Hom.ker (SchemeGeometry.boundary_resolution_step hres hno T j hj
                (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T) s hpr
                s.length)).support :
              Set ↥((SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
                (SchemeGeometry.boundary_ideals T) s hpr).obj s.length))) = ∅
  boundary_identity_of_resolution : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤ →
      ∀ (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj)),
      (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
        (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower),
        order_at_least_locus (s.ideal s.length) T.mult = (∅ : Set ↥(s.extend_by_product s.length)) →
        (order_at_least_locus ((SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
                (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
                  (SchemeGeometry.boundary_at_index T j hj) s hpr)).ideal_transform_tower T.ideal T.mult
              (s.length + 1)) T.mult ∩
            ((Scheme.Hom.ker (SchemeGeometry.boundary_resolution_step hres hno T j hj
                (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s hpr
                s.length)).support :
              Set ↥((SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
                (SchemeGeometry.boundary_at_index T j hj) s hpr).obj s.length))) = ∅
  boundary_substitution_of_mult_one : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : SchemeTowerOver S) (d' : SchemeTowerOver S') (hc : d.admissible_scheme_tower)
        (hc' : d'.admissible_scheme_tower),
        compatible_blowup_sequences ψ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers →
        compatible_blowup_sequences φ (lift_closed_immersion_tower σ' d' hres hno hc').blowup_sequence_of_tower_with_centers
          (lift_closed_immersion_tower σ d hres hno hc).blowup_sequence_of_tower_with_centers
  scheme_morphism_compatibility : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : SchemeTowerOver S) (d' : SchemeTowerOver S') (hc : d.admissible_scheme_tower)
        (hc' : d'.admissible_scheme_tower),
        scheme_data_compatible ψ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers →
        scheme_data_compatible φ (lift_closed_immersion_tower σ' d' hres hno hc').blowup_sequence_of_tower_with_centers
          (lift_closed_immersion_tower σ d hres hno hc).blowup_sequence_of_tower_with_centers
  normalized_basis_order_condition : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤ → (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
        (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (i : ℕ),
        i ≤ s.length →
        ((SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
              (SchemeGeometry.boundary_ideals T) s hpr).ideal_transform_tower T.ideal T.mult i).comap
            (SchemeGeometry.boundary_resolution_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
              (SchemeGeometry.boundary_ideals T) s hpr i) = s.ideal i
  normalized_basis_global_condition : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤ →
      ∀ (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj)),
      (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
        (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (i : ℕ),
        i ≤ s.length →
        ((SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
              (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
                (SchemeGeometry.boundary_at_index T j hj) s hpr)).ideal_transform_tower T.ideal T.mult
              (i + 1)).comap
            (SchemeGeometry.boundary_resolution_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
              (SchemeGeometry.boundary_at_index T j hj) s hpr i) = s.ideal i
  of_normalized_gap_basis : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L), (T.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.stable_under_base_changed_endomorphism L f).boundary.length),
      SchemeGeometry.boundary_ideal_sheaf (T.stable_under_base_changed_endomorphism L f) j hj' =
        (SchemeGeometry.boundary_ideal_sheaf T j hj).comap
          (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
  normalized_gap_condition_2 : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
      (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.pullback_scheme_data Y q h).boundary.length),
      SchemeGeometry.boundary_ideal_sheaf (T.pullback_scheme_data Y q h) j hj' =
        (SchemeGeometry.boundary_ideal_sheaf T j hj).comap h
  boundary_ideal_sheaf_eq_top_of_mult_eq_one : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData), T.mult = 1 →
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).theta_value_entry_nonvanishing →
      T.ideal = ideal_sheaf_image_1 (T.boundary.get ⟨j, hj⟩).subschemeι J →
      SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤
  smooth_boundary_subscheme : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      AlgebraicGeometry.Smooth
        ((SchemeGeometry.boundary_ideal_sheaf T j hj).subschemeι ≫ T.structure_morphism_to_spec)
  boundary_condition_of_normalized_gap_basis : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      boundary_resolution_condition T.structure_morphism_to_spec (SchemeGeometry.boundary_ideal_sheaf T j hj) T.boundary
  boundary_support_subset_order_locus_1 : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      (((SchemeGeometry.boundary_ideal_sheaf T j hj).support : Set ↥T.scheme)) ⊆
        order_at_least_locus T.ideal T.mult

theorem BoundaryResolutionConditions.toWittCoordinateRelations {hres : scheme_resolution_property_3.{u}}
    {hno : noetherian_of_ideal_morphism_condition.{u}} (h : BoundaryResolutionConditions hres hno) :
    SchemeReductionPrinciples hres hno where
  exists_boundary_ideal := h.exists_boundary_ideal
  normalized_basis_local_condition := h.normalized_basis_local_condition
  normalized_basis_ideal_condition := h.normalized_basis_ideal_condition
  identity_boundary_condition := h.identity_boundary_condition
  boundary_step_spec := fun T hV eva_108 j hj I₀ E₀ => boundary_step_spec T hV eva_108 j hj I₀ E₀
  normalized_gap_reduction := h.normalized_gap_reduction
  normalized_gap_basis_criterion_1 := h.normalized_gap_basis_criterion_1
  normalized_basis_chart_condition := h.normalized_basis_chart_condition
  normalized_basis_boundary_condition := h.normalized_basis_boundary_condition
  boundary_specialization_of_resolution := h.boundary_specialization_of_resolution
  boundary_identity_of_resolution := h.boundary_identity_of_resolution
  order_bound_eq := fun T hV hm s => compatible_tower_admissible T hV hm s
  boundary_substitution_of_mult_one := h.boundary_substitution_of_mult_one
  scheme_morphism_compatibility := h.scheme_morphism_compatibility
  normalized_basis_order_condition := h.normalized_basis_order_condition
  normalized_basis_global_condition := h.normalized_basis_global_condition
  of_normalized_gap_basis := h.of_normalized_gap_basis
  normalized_gap_condition_2 := h.normalized_gap_condition_2
  boundary_ideal_sheaf_eq_top_of_mult_eq_one := h.boundary_ideal_sheaf_eq_top_of_mult_eq_one
  is_open_boundary_component_order_locus := fun T hV j hj => is_open_boundary_component_order_locus T hV j hj
  smooth_boundary_subscheme := h.smooth_boundary_subscheme
  boundary_condition_of_normalized_gap_basis := h.boundary_condition_of_normalized_gap_basis
  boundary_support_subset_order_locus_1 := h.boundary_support_subset_order_locus_1

end SchemeGeometry_7

end
