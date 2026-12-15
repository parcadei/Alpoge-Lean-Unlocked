import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.MemOrderAtLeastLocus_M29553
import R.ExistsAffineOpenNeighborhood_M21671
import R.NonemptyOrderLocus_M10459
import R.BoundaryIdealFactorization_M28420
import R.CubicSplittingHeightTransfer_M17238
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

open scoped Classical

namespace SchemeGeometry_7

namespace SchemeAlgebra

noncomputable def gap_basis_ideal (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) : T.scheme.IdealSheafData :=
  @relative_ideal_filtration T.base _ _ T.scheme T.structure_morphism_to_spec wed_100.membership_eq T.ideal T.mult

abbrev boundary_length_1 (T : SchemeOverField.{u}) : ℕ := multiplicity_bound T.mult

noncomputable def finite_local_ideals_1 (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    SchemeGeometry_1.FiniteLocalIdeals T :=
  SchemeGeometry_1.finite_local_ideals_of_finite_type T wed_100.membership_eq (gap_basis_ideal T wed_100) (boundary_length_1 T)

theorem affine_ideal_cover (T : SchemeOverField.{u})
    (hft : LocallyOfFiniteType T.structure_morphism_to_spec) (W : T.scheme.IdealSheafData) (μ : ℕ)
    (h : ∃ D : SchemeGeometry_1.FiniteLocalIdeals T, SchemeGeometry_1.AffineIdealCover T D hft W μ) :
    SchemeGeometry_1.AffineIdealCover T (SchemeGeometry_1.finite_local_ideals_of_finite_type T hft W μ) hft W μ := by
  have he : SchemeGeometry_1.finite_local_ideals_of_finite_type T hft W μ = h.choose := dif_pos h
  rw [he]
  exact h.choose_spec

theorem gap_basis_ideal_compatibility (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (h : ∃ D : SchemeGeometry_1.FiniteLocalIdeals T,
      SchemeGeometry_1.AffineIdealCover T D wed_100.membership_eq (gap_basis_ideal T wed_100) (boundary_length_1 T)) :
    SchemeGeometry_1.AffineIdealCover T (finite_local_ideals_1 T wed_100) wed_100.membership_eq
      (gap_basis_ideal T wed_100) (boundary_length_1 T) :=
  affine_ideal_cover T wed_100.membership_eq (gap_basis_ideal T wed_100) (boundary_length_1 T) h

@[reducible] noncomputable def normalized_scheme_projection (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    (finite_local_ideals_1 T wed_100).lie_word_functional_of_graph_condition ⟶ T.scheme :=
  (finite_local_ideals_1 T wed_100).local_ideals_projection

theorem local_ideals_open_family (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    normalized_scheme_projection T wed_100 = open_family_morphism T.scheme (finite_local_ideals_1 T wed_100).domains_open := rfl

theorem etale_normalized_projection (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    Etale (normalized_scheme_projection T wed_100) := by
  rw [local_ideals_open_family]
  exact etale_open_family T.scheme (finite_local_ideals_1 T wed_100).domains_open

instance normalized_projection_etale (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    Etale (normalized_scheme_projection T wed_100) :=
  etale_normalized_projection T wed_100

theorem normalized_projection_smooth (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    AlgebraicGeometry.Smooth (normalized_scheme_projection T wed_100) := by
  have : Etale (normalized_scheme_projection T wed_100) := etale_normalized_projection T wed_100
  infer_instance

instance smooth_normalized_projection (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    AlgebraicGeometry.Smooth (normalized_scheme_projection T wed_100) :=
  normalized_projection_smooth T wed_100

theorem flat_normalized_projection_1 (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    AlgebraicGeometry.Flat (normalized_scheme_projection T wed_100) := by
  have : Etale (normalized_scheme_projection T wed_100) := etale_normalized_projection T wed_100
  infer_instance

instance normalized_projection_flat (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    AlgebraicGeometry.Flat (normalized_scheme_projection T wed_100) :=
  flat_normalized_projection_1 T wed_100

theorem normalized_projection_locally_finite_type (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    LocallyOfFiniteType (normalized_scheme_projection T wed_100) := by
  rw [local_ideals_open_family]
  exact open_family_locally_finite_type T.scheme (finite_local_ideals_1 T wed_100).domains_open

instance normalized_projection_locally_finite_type_1 (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    LocallyOfFiniteType (normalized_scheme_projection T wed_100) :=
  normalized_projection_locally_finite_type T wed_100

theorem normalized_projection_surjective_1 (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (h : SchemeGeometry_1.AffineIdealCover T (finite_local_ideals_1 T wed_100) wed_100.membership_eq
      (gap_basis_ideal T wed_100) (boundary_length_1 T)) :
    Surjective (normalized_scheme_projection T wed_100) := by
  rw [local_ideals_open_family]
  exact surjective_open_family_morphism T.scheme (finite_local_ideals_1 T wed_100).domains_open h.covers

@[reducible] noncomputable def normalized_gap_ideal (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    (finite_local_ideals_1 T wed_100).lie_word_functional_of_graph_condition.IdealSheafData :=
  (finite_local_ideals_1 T wed_100).local_ideal_sheaf

noncomputable def scheme_transform (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) : SchemeOverField.{u} :=
  (finite_local_ideals_1 T wed_100).exists_fixed_sl_triple (gap_basis_ideal T wed_100) (boundary_length_1 T)

@[simp] theorem transform_scheme (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    (scheme_transform T wed_100).scheme = (finite_local_ideals_1 T wed_100).lie_word_functional_of_graph_condition := rfl

@[simp] theorem transform_base (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    (scheme_transform T wed_100).base = T.base := rfl

@[simp] theorem normalized_structure_morphism (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    (scheme_transform T wed_100).structure_morphism_to_spec = normalized_scheme_projection T wed_100 ≫ T.structure_morphism_to_spec := rfl

@[simp] theorem normalized_projection_ideal (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    (scheme_transform T wed_100).ideal = (gap_basis_ideal T wed_100).comap (normalized_scheme_projection T wed_100) := rfl

@[simp] theorem scheme_transform_mult (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    (scheme_transform T wed_100).mult = boundary_length_1 T := rfl

@[simp] theorem normalized_projection_boundary (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    (scheme_transform T wed_100).boundary = T.boundary.map (fun D => D.comap (normalized_scheme_projection T wed_100)) := rfl

@[simp] theorem transform_dimension (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    (scheme_transform T wed_100).dim = scheme_complexity (finite_local_ideals_1 T wed_100).lie_word_functional_of_graph_condition := rfl

noncomputable def transformed_ideal_tower (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) (hinv : IdealSheafLocusInvariance.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization) :
    IdealSheafTowerWithProjections (scheme_transform T wed_100).structure_morphism_to_spec (scheme_transform T wed_100).ideal
      (scheme_transform T wed_100).mult (scheme_transform T wed_100).boundary :=
  SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T rc (scheme_transform T wed_100) (normalized_gap_ideal T wed_100)

theorem transform_ideal_condition (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) (hinv : IdealSheafLocusInvariance.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization) :
    transformed_ideal_tower T wed_100 hinv rc =
      SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T rc (scheme_transform T wed_100) (normalized_gap_ideal T wed_100) := rfl

theorem induced_tower_compatible {T S : SchemeOverField.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary) {d : SchemeTowerOver T.scheme}
    (hd : SchemeGeometry_1.ten_variable_degree_induction T S φ s = some d) :
    scheme_data_compatible φ s.toSchemeTowerOver.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers := by
  by_cases hex : ∃ e : SchemeTowerOver T.scheme, scheme_data_compatible φ s.toSchemeTowerOver.blowup_sequence_of_tower_with_centers e.blowup_sequence_of_tower_with_centers
  · have he : SchemeGeometry_1.ten_variable_degree_induction T S φ s = some hex.choose := dif_pos hex
    rw [he] at hd
    have h2 : hex.choose = d := Option.some.inj hd
    exact h2 ▸ hex.choose_spec
  · have he : SchemeGeometry_1.ten_variable_degree_induction T S φ s = none := dif_neg hex
    rw [he] at hd
    simp at hd

theorem exists_induced_tower {T S : SchemeOverField.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (h : ∃ d : SchemeTowerOver T.scheme, scheme_data_compatible φ s.toSchemeTowerOver.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) :
    ∃ d : SchemeTowerOver T.scheme, SchemeGeometry_1.ten_variable_degree_induction T S φ s = some d :=
  ⟨h.choose, dif_pos h⟩

theorem induction_eq_none_of_tower {T S : SchemeOverField.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (h : ¬ ∃ d : SchemeTowerOver T.scheme, scheme_data_compatible φ s.toSchemeTowerOver.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) :
    SchemeGeometry_1.ten_variable_degree_induction T S φ s = none :=
  dif_neg h

theorem maximal_boundary_tower_condition_1 (T : SchemeOverField.{u}) (d : SchemeTowerOver T.scheme)
    (h : d.SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    SchemeGeometry_1.tower_specialization T d =
      (d.ideal_sheaf_tower_of_centers T.structure_morphism_to_spec T.ideal T.mult T.boundary h).boundary_tower_of_maximal :=
  dif_pos h

theorem resolution_step_eq (T : SchemeOverField.{u}) (d : SchemeTowerOver T.scheme)
    (h : ¬ d.SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    SchemeGeometry_1.tower_specialization T d = SchemeGeometry_1.terminal_specialization T :=
  dif_neg h

theorem tower_of_centers_eq (T : SchemeOverField.{u}) (d : SchemeTowerOver T.scheme)
    (h : d.SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (SchemeGeometry_1.tower_specialization T d).toBlowupSequence_1 = d.blowup_sequence_of_tower_with_centers := by
  rw [maximal_boundary_tower_condition_1 T d h,
    SchemeTowerOver.associated_tower_eq]

theorem tower_of_normalized_boundary (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization) (wed_100 : T.theta_value_entry_nonvanishing)
    (eva_108 : order_at_least_locus T.ideal T.mult ≠ ∅)
    (h_loc_13147 : (SchemeGeometry_1.cubic_splitting_height_transfer T).theta_value_entry_nonvanishing) (d : SchemeTowerOver T.scheme)
    (hd : SchemeGeometry_1.ten_variable_degree_induction (SchemeGeometry_1.cubic_splitting_height_transfer T)
        (scheme_transform (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_13147)
        (normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_13147)
        (transformed_ideal_tower (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_13147 hinv rc) = some d) :
    SchemeGeometry_1.recursive_specialization hinv T rc = SchemeGeometry_1.tower_specialization T d := by
  have key : SchemeGeometry_1.specialization_of_normalized_gap hinv T rc wed_100 = SchemeGeometry_1.tower_specialization T d := by
    show (match SchemeGeometry_1.ten_variable_degree_induction (SchemeGeometry_1.cubic_splitting_height_transfer T)
            (scheme_transform (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_13147)
            (normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_13147)
            (transformed_ideal_tower (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_13147 hinv rc) with
          | some e => SchemeGeometry_1.tower_specialization T e
          | none => SchemeGeometry_1.terminal_specialization T) = SchemeGeometry_1.tower_specialization T d
    rw [hd]
  unfold SchemeGeometry_1.recursive_specialization
  rw [dif_pos wed_100, if_neg eva_108, key]

theorem normalized_tower_reduction (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization) (wed_100 : T.theta_value_entry_nonvanishing)
    (eva_108 : order_at_least_locus T.ideal T.mult ≠ ∅)
    (h_loc_13147 : (SchemeGeometry_1.cubic_splitting_height_transfer T).theta_value_entry_nonvanishing) (d : SchemeTowerOver T.scheme)
    (hd : SchemeGeometry_1.ten_variable_degree_induction (SchemeGeometry_1.cubic_splitting_height_transfer T)
        (scheme_transform (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_13147)
        (normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_13147)
        (transformed_ideal_tower (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_13147 hinv rc) = some d)
    (hm : d.SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    SchemeGeometry_1.recursive_specialization hinv T rc =
      (d.ideal_sheaf_tower_of_centers T.structure_morphism_to_spec T.ideal T.mult T.boundary hm).boundary_tower_of_maximal := by
  rw [tower_of_normalized_boundary hinv T rc wed_100 eva_108 h_loc_13147 d hd, maximal_boundary_tower_condition_1 T d hm]

theorem normalized_induction_step (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization) (wed_100 : T.theta_value_entry_nonvanishing)
    (eva_108 : order_at_least_locus T.ideal T.mult ≠ ∅)
    (h_loc_13147 : (SchemeGeometry_1.cubic_splitting_height_transfer T).theta_value_entry_nonvanishing)
    (hd : SchemeGeometry_1.ten_variable_degree_induction (SchemeGeometry_1.cubic_splitting_height_transfer T)
        (scheme_transform (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_13147)
        (normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_13147)
        (transformed_ideal_tower (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_13147 hinv rc) = none) :
    SchemeGeometry_1.recursive_specialization hinv T rc = SchemeGeometry_1.terminal_specialization T := by
  have key : SchemeGeometry_1.specialization_of_normalized_gap hinv T rc wed_100 = SchemeGeometry_1.terminal_specialization T := by
    show (match SchemeGeometry_1.ten_variable_degree_induction (SchemeGeometry_1.cubic_splitting_height_transfer T)
            (scheme_transform (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_13147)
            (normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_13147)
            (transformed_ideal_tower (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_13147 hinv rc) with
          | some e => SchemeGeometry_1.tower_specialization T e
          | none => SchemeGeometry_1.terminal_specialization T) = SchemeGeometry_1.terminal_specialization T
    rw [hd]
  unfold SchemeGeometry_1.recursive_specialization
  rw [dif_pos wed_100, if_neg eva_108, key]

@[simp] theorem empty_sequence_length (T : SchemeOverField.{u}) :
    (SchemeGeometry_1.terminal_specialization T).length = 0 :=
  maximal_boundary_tower_length_zero T.structure_morphism_to_spec T.ideal T.mult T.boundary

section Append

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem extend_tower_eq_some (s : IdealSheafTowerWithProjections p I m E) (d : SchemeTowerOver (s.obj s.length))
    (h : d.SchemeTowerIdealConditions (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    SchemeGeometry_1.next_ideal_tower s d =
      some (d.ideal_sheaf_tower_of_centers (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) h) :=
  dif_pos h

theorem extend_tower_eq_none (s : IdealSheafTowerWithProjections p I m E) (d : SchemeTowerOver (s.obj s.length))
    (h : ¬ d.SchemeTowerIdealConditions (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    SchemeGeometry_1.next_ideal_tower s d = none :=
  dif_neg h

theorem tower_extension_eq_append (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E)
    (d : SchemeTowerOver (s.obj s.length))
    (h : d.SchemeTowerIdealConditions (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    SchemeGeometry_1.extend_ideal_tower hinv s d =
      s.append_reindexed_tower_maps (d.ideal_sheaf_tower_of_centers (s.proj s.length ≫ p) (s.ideal s.length) m
        (s.boundary s.length) h) hinv := by
  have hr := extend_tower_eq_some s d h
  show (match SchemeGeometry_1.next_ideal_tower s d with
        | some t => s.append_reindexed_tower_maps t hinv
        | none => s) = _
  rw [hr]

theorem tower_extension_eq_self (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E)
    (d : SchemeTowerOver (s.obj s.length))
    (h : ¬ d.SchemeTowerIdealConditions (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    SchemeGeometry_1.extend_ideal_tower hinv s d = s := by
  have hr := extend_tower_eq_none s d h
  show (match SchemeGeometry_1.next_ideal_tower s d with
        | some t => s.append_reindexed_tower_maps t hinv
        | none => s) = _
  rw [hr]

end Append

noncomputable def tower_terminal_scheme (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : SchemeOverField.{u} :=
  SchemeGeometry_1.terminal_scheme_with_ideal S s hft extra keep

@[simp] theorem terminal_tower_underlying_scheme (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (tower_terminal_scheme S s hft extra keep).scheme = s.obj s.length := rfl

@[simp] theorem tower_finite_type_reduction (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (tower_terminal_scheme S s hft extra keep).mult = multiplicity_bound S.mult := rfl

@[simp] theorem terminal_boundary_bound (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (tower_terminal_scheme S s hft extra keep).boundary = extra ++ (s.boundary s.length).drop keep := rfl

theorem terminal_scheme_property (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (tower_terminal_scheme S s hft extra keep).structure_morphism_to_spec = s.proj s.length ≫ S.structure_morphism_to_spec := rfl

theorem terminal_boundary_condition (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization) (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (h_arg_7643 : ℕ)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (hdim : (tower_terminal_scheme S s hft extra keep).dim ≤ T.dim) :
    SchemeGeometry_1.extend_tower_with_ideals hinv T rc S s extra keep h_arg_7643 =
      SchemeGeometry_1.extend_ideal_tower hinv s
        (SchemeTowerOver.to_scheme_tower (rc (tower_terminal_scheme S s hft extra keep) hdim h_arg_7643).toBlowupSequence_1) := by
  unfold SchemeGeometry_1.extend_tower_with_ideals
  rw [dif_pos hft]
  exact dif_pos hdim

theorem tower_with_extra_boundary (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization) (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (h_arg_7643 : ℕ)
    (hft : ¬ LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec)) :
    SchemeGeometry_1.extend_tower_with_ideals hinv T rc S s extra keep h_arg_7643 = s := by
  unfold SchemeGeometry_1.extend_tower_with_ideals
  exact dif_neg hft

theorem tower_boundary_truncation (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization) (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (h_arg_7643 : ℕ)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (hdim : ¬ (tower_terminal_scheme S s hft extra keep).dim ≤ T.dim) :
    SchemeGeometry_1.extend_tower_with_ideals hinv T rc S s extra keep h_arg_7643 = s := by
  unfold SchemeGeometry_1.extend_tower_with_ideals
  rw [dif_pos hft]
  exact dif_neg hdim

@[simp] theorem specialization_induction_step (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization) (S : SchemeOverField.{u}) :
    SchemeGeometry_1.iterated_ideal_tower hinv T rc S 0 =
      ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary := rfl

theorem boundary_specialization_induction_step (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization) (S : SchemeOverField.{u}) (j : ℕ) :
    SchemeGeometry_1.iterated_ideal_tower hinv T rc S (j + 1) =
      SchemeGeometry_1.extend_tower_with_ideals hinv T rc S (SchemeGeometry_1.iterated_ideal_tower hinv T rc S j) [] 0 j := rfl

theorem invariant_tower_eq_extension (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization) (S : SchemeOverField.{u})
    (H : S.scheme.IdealSheafData) :
    SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T rc S H =
      SchemeGeometry_1.extend_tower_with_ideals hinv T rc S
        (SchemeGeometry_1.iterated_ideal_tower hinv T rc S S.boundary.length)
        [SchemeGeometry_1.terminal_transform (SchemeGeometry_1.iterated_ideal_tower hinv T rc S S.boundary.length) H]
        S.boundary.length 0 := rfl

end SchemeAlgebra

end SchemeGeometry_7
