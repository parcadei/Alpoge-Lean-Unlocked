import Mathlib
import R.LiftUnique_M92452
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.BlowupChartCoordinateApply_M68617
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.ExistsAffineOpenNeighborhood_M95754
import R.ExistsAffineOpenNeighborhood_M21671
import R.ChartCoordinateConditionIff_M88869
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.KrullDimensionLtTop_M30102
import R.EventuallySiegelFamilyEstimate_M11996
import R.SurjectiveOfFiniteLocalIdeals_M69294
import R.IdealSpecializationAxioms_M37858
import R.CubicSplittingHeightTransfer_M17238
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeGeometry_4

private theorem open_immersion_of_pullback_square
    {P' X' Y' Z' : Scheme.{u}} {p₁ : P' ⟶ X'} {p₂ : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (hsq : IsPullback p₁ p₂ f' g') (hg : IsOpenImmersion g') : IsOpenImmersion p₁ :=
  MorphismProperty.of_isPullback hsq.flip hg

theorem morphism_condition_fst {P X Y Z : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hsq : IsPullback fst snd f g)
    (hg : SchemeConstructions_1.cubic_splitting_scheme_morphism_condition g) :
    SchemeConstructions_1.cubic_splitting_scheme_morphism_condition fst := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hg (snd.base x)
  refine ⟨_, ?_, open_immersion_of_pullback_square
    ((isPullback_morphismRestrict snd U).flip.paste_horiz hsq) hU⟩
  exact hxU

abbrev local_ideal_scheme (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) : Scheme.{u} :=
  (((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open i : T.scheme.Opens) : Scheme.{u})

abbrev transform_projection (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    local_ideal_scheme T wed_100 i ⟶ (SchemeAlgebra.scheme_transform T wed_100).scheme :=
  Sigma.ι (fun j : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx =>
    (((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open j : T.scheme.Opens) : Scheme.{u})) i

theorem open_immersion_transform_projection_1 (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    IsOpenImmersion (transform_projection T wed_100 i) := by
  have h : IsOpenImmersion (Sigma.ι (fun j : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx =>
      (((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open j : T.scheme.Opens) : Scheme.{u})) i) :=
    inferInstance
  exact h

instance open_immersion_transform_projection (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    IsOpenImmersion (transform_projection T wed_100 i) :=
  open_immersion_transform_projection_1 T wed_100 i

abbrev transform_chart_open (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    (SchemeAlgebra.scheme_transform T wed_100).scheme.Opens :=
  (transform_projection T wed_100 i).opensRange

abbrev transform_chart_scheme (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) : Scheme.{u} :=
  ((transform_chart_open T wed_100 i : (SchemeAlgebra.scheme_transform T wed_100).scheme.Opens) : Scheme.{u})

theorem transform_chart_range (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    Set.range (transform_projection T wed_100 i).base = Set.range (transform_chart_open T wed_100 i).ι.base :=
  ((transform_chart_open T wed_100 i).range_ι).symm

def chart_iso (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    local_ideal_scheme T wed_100 i ≅ transform_chart_scheme T wed_100 i :=
  IsOpenImmersion.isoOfRangeEq (transform_projection T wed_100 i) (transform_chart_open T wed_100 i).ι (transform_chart_range T wed_100 i)

theorem transform_open_inclusion (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    (chart_iso T wed_100 i).hom ≫ (transform_chart_open T wed_100 i).ι = transform_projection T wed_100 i :=
  IsOpenImmersion.lift_fac (transform_chart_open T wed_100 i).ι (transform_projection T wed_100 i)
    (le_of_eq (transform_chart_range T wed_100 i))

theorem exists_transform_chart (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (x : ↥(SchemeAlgebra.scheme_transform T wed_100).scheme) :
    ∃ i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx, x ∈ transform_chart_open T wed_100 i := by
  obtain ⟨⟨i, y⟩, hy⟩ := (AlgebraicGeometry.sigmaMk
    (fun j : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx =>
      (((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open j : T.scheme.Opens) : Scheme.{u}))).surjective x
  refine ⟨i, ?_⟩
  show x ∈ Set.range (Sigma.ι (fun j : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx =>
    (((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open j : T.scheme.Opens) : Scheme.{u})) i).base
  refine ⟨y, ?_⟩
  rw [← hy]
  simp

private theorem transform_chart_comp_projection (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    (chart_iso T wed_100 i).inv ≫ transform_projection T wed_100 i = (transform_chart_open T wed_100 i).ι := by
  apply AlgebraicGeometry.IsOpenImmersion.lift_fac

private theorem chart_iso_hom_projection (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    transform_projection T wed_100 i ≫ SchemeAlgebra.normalized_scheme_projection T wed_100 =
      ((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open i).ι := by
  rw [SchemeAlgebra.local_ideals_open_family]
  exact coproduct_inclusion_comp_open_family T.scheme (SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open i

theorem chart_iso_inv_comp_open (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    (transform_chart_open T wed_100 i).ι ≫ SchemeAlgebra.normalized_scheme_projection T wed_100 =
      (chart_iso T wed_100 i).inv ≫ ((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open i).ι := by
  have h := transform_chart_comp_projection T wed_100 i
  calc (transform_chart_open T wed_100 i).ι ≫ SchemeAlgebra.normalized_scheme_projection T wed_100
      = ((chart_iso T wed_100 i).inv ≫ transform_projection T wed_100 i) ≫ SchemeAlgebra.normalized_scheme_projection T wed_100 := by rw [h]
    _ = (chart_iso T wed_100 i).inv ≫ (transform_projection T wed_100 i ≫ SchemeAlgebra.normalized_scheme_projection T wed_100) :=
        Category.assoc _ _ _
    _ = (chart_iso T wed_100 i).inv ≫ ((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open i).ι := by
        rw [chart_iso_hom_projection T wed_100 i]

theorem chart_iso_comap_boundary (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx)
    (J : (SchemeAlgebra.scheme_transform T wed_100).scheme.IdealSheafData) :
    restrict_ideal_sheaf J (transform_chart_open T wed_100 i) = (J.comap (transform_projection T wed_100 i)).comap (chart_iso T wed_100 i).inv := by
  simp only [restrict_ideal_sheaf_eq_comap_1, ← transform_chart_comp_projection T wed_100 i,
    Scheme.IdealSheafData.comap_comp]

theorem normalized_projection_condition (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    SchemeConstructions_1.cubic_splitting_scheme_morphism_condition (SchemeAlgebra.normalized_scheme_projection T wed_100) := by
  intro x
  obtain ⟨i, hxi⟩ := exists_transform_chart T wed_100 x
  have hψ : IsOpenImmersion ((transform_chart_open T wed_100 i).ι ≫ SchemeAlgebra.normalized_scheme_projection T wed_100) := by
    rw [chart_iso_inv_comp_open T wed_100 i]
    infer_instance
  refine ⟨transform_chart_open T wed_100 i, hxi, ?_⟩
  exact hψ

private theorem chart_map_over_base (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) {n : ℕ}
    (c : EtaleCoordinateChart T.structure_morphism_to_spec ((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open i) n) :
    ((chart_iso T wed_100 i).inv ≫ c.map) ≫ structure_morphism T.base n =
      (transform_chart_open T wed_100 i).ι ≫ (SchemeAlgebra.normalized_scheme_projection T wed_100 ≫ T.structure_morphism_to_spec) := by
  have h1 : c.map ≫ structure_morphism T.base n =
      ((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open i).ι ≫ T.structure_morphism_to_spec := c.scheme_relation
  have h2 := chart_iso_inv_comp_open T wed_100 i
  calc ((chart_iso T wed_100 i).inv ≫ c.map) ≫ structure_morphism T.base n
      = (chart_iso T wed_100 i).inv ≫ (c.map ≫ structure_morphism T.base n) := Category.assoc _ _ _
    _ = (chart_iso T wed_100 i).inv ≫ (((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open i).ι ≫ T.structure_morphism_to_spec) := by
        rw [h1]
    _ = ((chart_iso T wed_100 i).inv ≫ ((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open i).ι) ≫ T.structure_morphism_to_spec :=
        (Category.assoc _ _ _).symm
    _ = ((transform_chart_open T wed_100 i).ι ≫ SchemeAlgebra.normalized_scheme_projection T wed_100) ≫ T.structure_morphism_to_spec := by rw [h2]
    _ = (transform_chart_open T wed_100 i).ι ≫ (SchemeAlgebra.normalized_scheme_projection T wed_100 ≫ T.structure_morphism_to_spec) :=
        Category.assoc _ _ _

private theorem etale_chart_iso_inv_comp (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) {n : ℕ}
    (c : EtaleCoordinateChart T.structure_morphism_to_spec ((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open i) n) :
    AlgebraicGeometry.Etale ((chart_iso T wed_100 i).inv ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.scheme_compatibility_2
  have : IsIso (chart_iso T wed_100 i).inv := inferInstance
  have : IsOpenImmersion (chart_iso T wed_100 i).inv := inferInstance
  have : AlgebraicGeometry.Etale (chart_iso T wed_100 i).inv := inferInstance
  infer_instance

def transform_etale_chart (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) {n : ℕ}
    (c : EtaleCoordinateChart T.structure_morphism_to_spec ((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open i) n) :
    EtaleCoordinateChart (SchemeAlgebra.normalized_scheme_projection T wed_100 ≫ T.structure_morphism_to_spec) (transform_chart_open T wed_100 i) n where
  map := (chart_iso T wed_100 i).inv ≫ c.map
  scheme_relation := chart_map_over_base T wed_100 i c
  scheme_compatibility_2 := etale_chart_iso_inv_comp T wed_100 i c

theorem chart_coordinate_stratum_eq (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) {n : ℕ}
    (c : EtaleCoordinateChart T.structure_morphism_to_spec ((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open i) n)
    (S : Finset (Fin n)) :
    (transform_etale_chart T wed_100 i c).coordinate_stratum_ideal_1 S = (c.coordinate_stratum_ideal_1 S).comap (chart_iso T wed_100 i).inv := by
  have key : (coordinate_ideal_sheaf T.base n S).comap ((chart_iso T wed_100 i).inv ≫ c.map)
      = ((coordinate_ideal_sheaf T.base n S).comap c.map).comap (chart_iso T wed_100 i).inv := by
    rw [Scheme.IdealSheafData.comap_comp]
  have h1 : (transform_etale_chart T wed_100 i c).coordinate_stratum_ideal_1 S
      = (coordinate_ideal_sheaf T.base n S).comap ((chart_iso T wed_100 i).inv ≫ c.map) :=
    EtaleCoordinateChart.coordinate_ideal_eq_comap (transform_etale_chart T wed_100 i c) S
  have h2 : (c.coordinate_stratum_ideal_1 S).comap (chart_iso T wed_100 i).inv
      = ((coordinate_ideal_sheaf T.base n S).comap c.map).comap (chart_iso T wed_100 i).inv :=
    congrArg (fun J => J.comap (chart_iso T wed_100 i).inv) (EtaleCoordinateChart.coordinate_ideal_eq_comap c S)
  exact h1.trans (key.trans h2.symm)

private theorem compact_of_quasi_compact_to_spec {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : X ⟶ Spec R) (hf : AlgebraicGeometry.QuasiCompact f) : CompactSpace ↥X := by
  have := hf
  exact QuasiCompact.compactSpace_of_compactSpace f

private theorem transform_order_bound (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec]
    (h : ∀ x : ↥T.scheme,
      ideal_order_at (SchemeAlgebra.gap_basis_ideal T wed_100) x ≤ ((SchemeAlgebra.boundary_length_1 T : ℕ) : ℕ∞))
    (x : ↥T.scheme) :
    ∃ (V : T.scheme.Opens) (J : (V : Scheme.{u}).IdealSheafData),
      x ∈ V ∧ AlgebraicGeometry.IsAffineOpen V ∧
        ((Disjoint (order_at_least_locus (SchemeAlgebra.gap_basis_ideal T wed_100) (SchemeAlgebra.boundary_length_1 T))
              (V : Set ↥T.scheme) ∧ J = ⊤) ∨
          ∃ (n : ℕ) (c : EtaleCoordinateChart T.structure_morphism_to_spec V n) (j : Fin n),
            J = c.coordinate_stratum_ideal_1 {j} ∧
              SchemeGeometry_1.etale_coordinate_condition T.base T.structure_morphism_to_spec
                (SchemeAlgebra.gap_basis_ideal T wed_100) (SchemeAlgebra.boundary_length_1 T) c j) := by
  classical
  have := wed_100.charZero
  have := wed_100.smooth
  have hm : 1 ≤ SchemeAlgebra.boundary_length_1 T := one_le_multiplicity_bound T.mult
  by_cases hx : x ∈ order_at_least_locus (SchemeAlgebra.gap_basis_ideal T wed_100) (SchemeAlgebra.boundary_length_1 T)
  · have h_loc_11950 : ideal_order_at (SchemeAlgebra.gap_basis_ideal T wed_100) x
        = ((SchemeAlgebra.boundary_length_1 T : ℕ) : ℕ∞) :=
      le_antisymm (h x) ((mem_order_at_least_locus _ _ _).1 hx)
    obtain ⟨V, h_loc_11180, hxV, n, c, j, parabolic_automorphism_and_mul_inv, -⟩ :=
      exists_coefficient_chart T.base T.structure_morphism_to_spec (SchemeAlgebra.gap_basis_ideal T wed_100) hm x h_loc_11950
    exact ⟨V, c.coordinate_stratum_ideal_1 {j}, hxV, h_loc_11180, Or.inr ⟨n, c, j, rfl, parabolic_automorphism_and_mul_inv⟩⟩
  · have nonvanishing_on_closed_ball_of_frequently : IsClosed
        (order_at_least_locus (SchemeAlgebra.gap_basis_ideal T wed_100) (SchemeAlgebra.boundary_length_1 T)) :=
      is_closed_order_at_least_locus T.base T.structure_morphism_to_spec _ _
    obtain ⟨V, n, hxV, hVW, h_loc_11180, -⟩ :=
      exists_affine_etale_chart_1 T.structure_morphism_to_spec x
        ⟨(order_at_least_locus (SchemeAlgebra.gap_basis_ideal T wed_100) (SchemeAlgebra.boundary_length_1 T))ᶜ,
          nonvanishing_on_closed_ball_of_frequently.isOpen_compl⟩ hx
    refine ⟨V, ⊤, hxV, h_loc_11180, Or.inl ⟨?_, rfl⟩⟩
    refine Set.disjoint_left.2 ?_
    intro y hyS hyV
    exact (hVW hyV) hyS

theorem gap_basis_ideal_cover (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (h : ∀ x : ↥T.scheme,
      ideal_order_at (SchemeAlgebra.gap_basis_ideal T wed_100) x ≤ ((SchemeAlgebra.boundary_length_1 T : ℕ) : ℕ∞)) :
    ∃ D : SchemeGeometry_1.FiniteLocalIdeals T,
      SchemeGeometry_1.AffineIdealCover T D wed_100.membership_eq (SchemeAlgebra.gap_basis_ideal T wed_100)
        (SchemeAlgebra.boundary_length_1 T) := by
  classical
  have := wed_100.membership_eq
  have : CompactSpace ↥T.scheme := compact_of_quasi_compact_to_spec T.structure_morphism_to_spec wed_100.quasi_compact
  choose V J hxV h_loc_11180 h_loc_9146 using transform_order_bound T wed_100 h
  have hcover : (Set.univ : Set ↥T.scheme) ⊆
      ⋃ x : ↥T.scheme, ((V x : T.scheme.Opens) : Set ↥T.scheme) := by
    intro y _
    exact Set.mem_iUnion.2 ⟨y, hxV y⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : ↥T.scheme => ((V x : T.scheme.Opens) : Set ↥T.scheme))
    (fun x => (V x).isOpen) hcover
  refine ⟨{ idx := {y : ↥T.scheme // y ∈ t},
            finite_index := inferInstance,
            domains_open := fun i => V i.1,
            binary_coordinate_ideal := fun i => J i.1 }, ?_, ?_, ?_⟩
  · refine le_antisymm le_top ?_
    intro y _
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hyi⟩
  · exact fun i => h_loc_11180 i.1
  · exact fun i => h_loc_9146 i.1

def normalized_scheme_with_ideal_1 (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) : SchemeOverField.{u} where
  base := T.base
  scheme := T.scheme
  structure_morphism_to_spec := T.structure_morphism_to_spec
  ideal := SchemeAlgebra.gap_basis_ideal T wed_100
  mult := SchemeAlgebra.boundary_length_1 T
  boundary := T.boundary

@[simp] theorem gap_model_base (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    (normalized_scheme_with_ideal_1 T wed_100).base = T.base := rfl

@[simp] theorem gap_model_scheme (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    (normalized_scheme_with_ideal_1 T wed_100).scheme = T.scheme := rfl

@[simp] theorem gap_model_structure (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    (normalized_scheme_with_ideal_1 T wed_100).structure_morphism_to_spec = T.structure_morphism_to_spec := rfl

@[simp] theorem gap_model_ideal (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    (normalized_scheme_with_ideal_1 T wed_100).ideal = SchemeAlgebra.gap_basis_ideal T wed_100 := rfl

@[simp] theorem gap_model_mult (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    (normalized_scheme_with_ideal_1 T wed_100).mult = SchemeAlgebra.boundary_length_1 T := rfl

@[simp] theorem gap_model_boundary (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    (normalized_scheme_with_ideal_1 T wed_100).boundary = T.boundary := rfl

theorem normalized_gap_basis_transform_1 (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (hnz : is_admissible_center (SchemeAlgebra.gap_basis_ideal T wed_100)) :
    (normalized_scheme_with_ideal_1 T wed_100).theta_value_entry_nonvanishing :=
  { charZero := wed_100.charZero
    membership_eq := wed_100.membership_eq
    sheaf_membership_identity := hnz
    one_le_mult := one_le_multiplicity_bound T.mult
    quasi_compact := wed_100.quasi_compact
    smooth := wed_100.smooth
    scheme_compatibility := wed_100.scheme_compatibility }

theorem normalized_projection_compatibility (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    SchemeAlgebra.scheme_transform T wed_100 =
      (normalized_scheme_with_ideal_1 T wed_100).pullback_scheme_data (SchemeAlgebra.finite_local_ideals_1 T wed_100).lie_word_functional_of_graph_condition
        (SchemeAlgebra.normalized_scheme_projection T wed_100 ≫ T.structure_morphism_to_spec) (SchemeAlgebra.normalized_scheme_projection T wed_100) :=
  rfl

theorem is_affine_scheme_transform (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (hlo_168 : SchemeGeometry_1.AffineIdealCover T (SchemeAlgebra.finite_local_ideals_1 T wed_100) wed_100.membership_eq
      (SchemeAlgebra.gap_basis_ideal T wed_100) (SchemeAlgebra.boundary_length_1 T)) :
    AlgebraicGeometry.IsAffine (SchemeAlgebra.scheme_transform T wed_100).scheme :=
  affine_open_family T.scheme (SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open hlo_168.is_affine_open_1

theorem quasi_compact_normalized_projection (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (hlo_168 : SchemeGeometry_1.AffineIdealCover T (SchemeAlgebra.finite_local_ideals_1 T wed_100) wed_100.membership_eq
      (SchemeAlgebra.gap_basis_ideal T wed_100) (SchemeAlgebra.boundary_length_1 T)) :
    AlgebraicGeometry.QuasiCompact (SchemeAlgebra.normalized_scheme_projection T wed_100 ≫ T.structure_morphism_to_spec) := by
  have : AlgebraicGeometry.IsAffine ((SchemeAlgebra.finite_local_ideals_1 T wed_100).lie_word_functional_of_graph_condition) :=
    is_affine_scheme_transform T wed_100 hlo_168
  have : AlgebraicGeometry.IsAffine (SchemeAlgebra.scheme_transform T wed_100).scheme :=
    is_affine_scheme_transform T wed_100 hlo_168
  have : Subsingleton ↥(AlgebraicGeometry.Spec (CommRingCat.of T.base)) := inferInstance
  constructor
  intro U h_arg_882 h_arg_14121
  by_cases h_mem_1269 : U = ∅
  · subst h_mem_1269
    rw [Set.preimage_empty]
    exact isCompact_empty
  · have hlo_105 : U = Set.univ := by
      obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr h_mem_1269
      refine Set.eq_univ_of_forall fun z => ?_
      rwa [Subsingleton.elim z u]
    subst hlo_105
    rw [Set.preimage_univ]
    exact isCompact_univ

theorem gap_ideal_center_admissibility (ci : SchemeMorphisms.IdealSpecializationAxioms.{u}) (T : SchemeOverField.{u})
    (wed_100 : T.theta_value_entry_nonvanishing)
    (hlo_168 : SchemeGeometry_1.AffineIdealCover T (SchemeAlgebra.finite_local_ideals_1 T wed_100) wed_100.membership_eq
      (SchemeAlgebra.gap_basis_ideal T wed_100) (SchemeAlgebra.boundary_length_1 T))
    (hnz : is_admissible_center (SchemeAlgebra.gap_basis_ideal T wed_100)) :
    (SchemeAlgebra.scheme_transform T wed_100).theta_value_entry_nonvanishing := by
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (SchemeAlgebra.normalized_scheme_projection T wed_100) :=
    SchemeAlgebra.normalized_projection_smooth T wed_100
  have hqc : AlgebraicGeometry.QuasiCompact (SchemeAlgebra.normalized_scheme_projection T wed_100 ≫ T.structure_morphism_to_spec) :=
    quasi_compact_normalized_projection T wed_100 hlo_168
  have key :=
    @SchemeMorphisms.IdealSpecializationAxioms.scheme_condition_of_normalized_gap ci (normalized_scheme_with_ideal_1 T wed_100)
      (normalized_gap_basis_transform_1 T wed_100 hnz) (SchemeAlgebra.finite_local_ideals_1 T wed_100).lie_word_functional_of_graph_condition
      (SchemeAlgebra.normalized_scheme_projection T wed_100 ≫ T.structure_morphism_to_spec) (SchemeAlgebra.normalized_scheme_projection T wed_100) eval2_smul_of_is_homogeneous hqc rfl
  exact key

private theorem irreducible_closeds_empty {C : Type u} [TopologicalSpace C] (h : IsEmpty C) :
    IsEmpty (TopologicalSpace.IrreducibleCloseds C) :=
  ⟨fun Z => h.elim Z.2.1.choose⟩

private theorem krull_dim_le_of_empty {C B : Type u} [TopologicalSpace C]
    [TopologicalSpace B] (h : IsEmpty C) :
    topologicalKrullDim C ≤ topologicalKrullDim B := by
  have := irreducible_closeds_empty h
  show Order.krullDim (TopologicalSpace.IrreducibleCloseds C)
      ≤ Order.krullDim (TopologicalSpace.IrreducibleCloseds B)
  exact Order.krullDim_le_of_strictMono
    (fun Z : TopologicalSpace.IrreducibleCloseds C => isEmptyElim Z)
    (fun a _ _ => isEmptyElim a)

private theorem krull_dim_ne_bot_of_point {B : Type u} [TopologicalSpace B] (b : B) :
    topologicalKrullDim B ≠ ⊥ := by
  intro hb
  have hb' : Order.krullDim (TopologicalSpace.IrreducibleCloseds B) = ⊥ := hb
  have hE : IsEmpty (TopologicalSpace.IrreducibleCloseds B) := Order.krullDim_eq_bot_iff.mp hb'
  exact hE.elim ⟨closure {b}, isIrreducible_singleton.closure, isClosed_closure⟩

private theorem krull_dim_le_of_open_immersion {P Q : Scheme.{u}} (f : P ⟶ Q)
    (h : IsOpenImmersion f) : topologicalKrullDim ↥P ≤ topologicalKrullDim ↥Q := by
  have := h
  exact f.isOpenEmbedding.isInducing.topologicalKrullDim_le

private theorem transform_krull_dim_le (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    topologicalKrullDim
        ↥(↑(transform_chart_open T wed_100 i) : Set ↥(SchemeAlgebra.scheme_transform T wed_100).scheme)
      ≤ topologicalKrullDim ↥T.scheme := by
  have hψ : IsOpenImmersion ((transform_chart_open T wed_100 i).ι ≫ SchemeAlgebra.normalized_scheme_projection T wed_100) := by
    rw [chart_iso_inv_comp_open T wed_100 i]
    infer_instance
  exact krull_dim_le_of_open_immersion
    ((transform_chart_open T wed_100 i).ι ≫ SchemeAlgebra.normalized_scheme_projection T wed_100) hψ

theorem transform_dim_le (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    scheme_complexity (SchemeAlgebra.scheme_transform T wed_100).scheme ≤ T.dim := by
  have hd : topologicalKrullDim ↥T.scheme < ⊤ := wed_100.krull_dimension_lt_top
  by_cases h_loc_17865 : IsEmpty ↥T.scheme
  · have hce : IsEmpty ↥(SchemeAlgebra.scheme_transform T wed_100).scheme :=
      ⟨fun x => h_loc_17865.elim ((SchemeAlgebra.normalized_scheme_projection T wed_100).base x)⟩
    exact scheme_complexity_mono _ _
      (krull_dim_le_of_empty hce) hd
  · obtain ⟨y⟩ : Nonempty ↥T.scheme := not_isEmpty_iff.mp h_loc_17865
    have hbot : topologicalKrullDim ↥T.scheme ≠ ⊥ := krull_dim_ne_bot_of_point y
    obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hbot
    have h_ne_213 : m ≠ ⊤ := by
      rintro rfl
      rw [WithBot.coe_top] at hm
      rw [← hm] at hd
      exact lt_irrefl _ hd
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h_ne_213
    have h_loc_18047 : topologicalKrullDim ↥T.scheme = ((k : ℕ) : WithBot ℕ∞) := by
      rw [← hm, ← hk]
      norm_cast
    refine scheme_complexity_mono _ _ ?_ hd
    rw [h_loc_18047]
    refine krull_dim_le_of_open_cover_1
      (fun i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx =>
        (↑(transform_chart_open T wed_100 i) : Set ↥(SchemeAlgebra.scheme_transform T wed_100).scheme))
      (fun i => (transform_chart_open T wed_100 i).isOpen) ?_ k ?_
    · refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨i, hi⟩ := exists_transform_chart T wed_100 x
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · intro i
      have h_loc_8839 := transform_krull_dim_le T wed_100 i
      rw [h_loc_18047] at h_loc_8839
      exact h_loc_8839

end SchemeGeometry_4

end SchemeGeometry_7

end
