import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.ExistsAffineOpenNeighborhood_M21671
import R.MatrixMeasureMulLe_M80962
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryIdealFactorization_M28420
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped Classical

noncomputable section

namespace SchemeGeometry_7

namespace SchemeGeometry_1

def terminal_specialization (T : SchemeOverField.{u}) : T.UltrafilterSpecialization :=
  (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary).boundary_tower_of_maximal

def etale_coordinate_condition (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) {U : X.Opens} {n : ℕ}
    (c : EtaleCoordinateChart p U n) (j : Fin n) : Prop :=
  c.coordinate_stratum_ideal_1 {j} ≤ restrict_ideal_sheaf (ideal_sheaf_transform k p I m) U

structure FiniteLocalIdeals (T : SchemeOverField.{u}) : Type (u + 1) where
  idx : Type u
  finite_index : Finite idx
  domains_open : idx → T.scheme.Opens
  binary_coordinate_ideal : (i : idx) → (domains_open i).toScheme.IdealSheafData

instance finite_local_ideal_indices {T : SchemeOverField.{u}} (D : FiniteLocalIdeals T) : Finite D.idx :=
  D.finite_index

structure AffineIdealCover (T : SchemeOverField.{u}) (D : FiniteLocalIdeals T)
    (hft : LocallyOfFiniteType T.structure_morphism_to_spec) (W : T.scheme.IdealSheafData) (μ : ℕ) : Prop where
  covers : iSup D.domains_open = ⊤
  is_affine_open_1 : ∀ i : D.idx, IsAffineOpen (D.domains_open i)
  dichotomy : ∀ i : D.idx,
    (Disjoint (order_at_least_locus W μ) ((D.domains_open i : T.scheme.Opens) : Set ↥T.scheme) ∧
      D.binary_coordinate_ideal i = ⊤) ∨
    (∃ (n : ℕ) (c : EtaleCoordinateChart T.structure_morphism_to_spec (D.domains_open i) n) (j : Fin n),
      D.binary_coordinate_ideal i = c.coordinate_stratum_ideal_1 {j} ∧
        @etale_coordinate_condition T.base _ T.scheme T.structure_morphism_to_spec hft W μ (D.domains_open i) n c j)

def canonical_finite_local_ideals (T : SchemeOverField.{u}) : FiniteLocalIdeals T where
  idx := PUnit.{u + 1}
  finite_index := inferInstance
  domains_open := fun _ => ⊤
  binary_coordinate_ideal := fun _ => ⊤

def finite_local_ideals_of_finite_type (T : SchemeOverField.{u}) (hft : LocallyOfFiniteType T.structure_morphism_to_spec)
    (W : T.scheme.IdealSheafData) (μ : ℕ) : FiniteLocalIdeals T :=
  if h : ∃ D : FiniteLocalIdeals T, AffineIdealCover T D hft W μ then h.choose else canonical_finite_local_ideals T

def FiniteLocalIdeals.lie_word_functional_of_graph_condition {T : SchemeOverField.{u}} (D : FiniteLocalIdeals T) : Scheme.{u} :=
  open_family_scheme T.scheme D.domains_open

def FiniteLocalIdeals.local_ideals_projection {T : SchemeOverField.{u}} (D : FiniteLocalIdeals T) : D.lie_word_functional_of_graph_condition ⟶ T.scheme :=
  open_family_morphism T.scheme D.domains_open

def FiniteLocalIdeals.ι {T : SchemeOverField.{u}} (D : FiniteLocalIdeals T) (i : D.idx) :
    (D.domains_open i).toScheme ⟶ D.lie_word_functional_of_graph_condition :=
  Sigma.ι (fun i => (D.domains_open i).toScheme) i

def FiniteLocalIdeals.local_ideal_sheaf {T : SchemeOverField.{u}} (D : FiniteLocalIdeals T) : D.lie_word_functional_of_graph_condition.IdealSheafData :=
  ⨅ i : D.idx, ideal_sheaf_image_1 (D.ι i) (D.binary_coordinate_ideal i)

def FiniteLocalIdeals.exists_fixed_sl_triple {T : SchemeOverField.{u}} (D : FiniteLocalIdeals T) (W : T.scheme.IdealSheafData)
    (μ : ℕ) : SchemeOverField.{u} where
  base := T.base
  instField := T.instField
  scheme := D.lie_word_functional_of_graph_condition
  structure_morphism_to_spec := D.local_ideals_projection ≫ T.structure_morphism_to_spec
  ideal := W.comap D.local_ideals_projection
  mult := μ
  boundary := T.boundary.map (fun Isr_100 => Isr_100.comap D.local_ideals_projection)

section subspace_condition

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def iterated_ideal_transform (s : IdealSheafTowerWithProjections p I m E) (H : X.IdealSheafData) :
    (i : ℕ) → (s.obj i).IdealSheafData
  | 0 => H.comap s.isoZero.hom
  | i + 1 => transform_ideal_sheaf (s.map i) (s.center i) (iterated_ideal_transform s H i)

theorem iterated_transform_zero_1 (s : IdealSheafTowerWithProjections p I m E) (H : X.IdealSheafData) :
    iterated_ideal_transform s H 0 = H.comap s.isoZero.hom := rfl

theorem iterated_transform_succ_1 (s : IdealSheafTowerWithProjections p I m E) (H : X.IdealSheafData) (i : ℕ) :
    iterated_ideal_transform s H (i + 1) =
      transform_ideal_sheaf (s.map i) (s.center i) (iterated_ideal_transform s H i) := rfl

def terminal_transform (s : IdealSheafTowerWithProjections p I m E) (H : X.IdealSheafData) :
    (s.obj s.length).IdealSheafData :=
  iterated_ideal_transform s H s.length

theorem terminal_transform_eq_iterate (s : IdealSheafTowerWithProjections p I m E) (H : X.IdealSheafData) :
    terminal_transform s H = iterated_ideal_transform s H s.length := rfl

def next_ideal_tower (s : IdealSheafTowerWithProjections p I m E) (d : SchemeTowerOver (s.obj s.length)) :
    Option (IdealSheafTowerWithProjections (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :=
  if h : d.SchemeTowerIdealConditions (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) then
    some (d.ideal_sheaf_tower_of_centers (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) h)
  else
    none

def extend_ideal_tower (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E)
    (d : SchemeTowerOver (s.obj s.length)) : IdealSheafTowerWithProjections p I m E :=
  match next_ideal_tower s d with
  | some t => s.append_reindexed_tower_maps t hinv
  | none => s

end subspace_condition

def finite_type_distinguished_ideal (S : SchemeOverField.{u}) (hft : LocallyOfFiniteType S.structure_morphism_to_spec) :
    S.scheme.IdealSheafData :=
  @relative_ideal_filtration S.base _ _ S.scheme S.structure_morphism_to_spec hft S.ideal S.mult

def terminal_scheme_with_ideal (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : SchemeOverField.{u} where
  base := S.base
  instField := S.instField
  scheme := s.obj s.length
  structure_morphism_to_spec := s.proj s.length ≫ S.structure_morphism_to_spec
  ideal :=
    @relative_ideal_filtration S.base _ _ (s.obj s.length) (s.proj s.length ≫ S.structure_morphism_to_spec) hft
      (s.ideal s.length) S.mult
  mult := multiplicity_bound S.mult
  boundary := extra ++ (s.boundary s.length).drop keep

def extend_tower_with_ideals (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization)
    (S : SchemeOverField.{u}) (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (h_arg_7643 : ℕ) :
    IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary :=
  if hft : LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec) then
    if hdim : (terminal_scheme_with_ideal S s hft extra keep).dim ≤ T.dim then
      extend_ideal_tower hinv s
        (SchemeTowerOver.to_scheme_tower (rc (terminal_scheme_with_ideal S s hft extra keep) hdim h_arg_7643).toBlowupSequence_1)
    else s
  else s

def iterated_ideal_tower (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization) (S : SchemeOverField.{u}) :
    ℕ → IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary
  | 0 => ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary
  | j + 1 => extend_tower_with_ideals hinv T rc S (iterated_ideal_tower hinv T rc S j) [] 0 j

def ideal_sheaf_tower_of_invariance (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization) (S : SchemeOverField.{u})
    (H : S.scheme.IdealSheafData) : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary :=
  extend_tower_with_ideals hinv T rc S (iterated_ideal_tower hinv T rc S S.boundary.length)
    [terminal_transform (iterated_ideal_tower hinv T rc S S.boundary.length) H] S.boundary.length 0

def ten_variable_degree_induction (T S : SchemeOverField.{u}) (φ : S.scheme ⟶ T.scheme)
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary) :
    Option (SchemeTowerOver T.scheme) :=
  if h : ∃ d : SchemeTowerOver T.scheme,
      scheme_data_compatible φ s.toSchemeTowerOver.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers then
    some h.choose
  else
    none

def tower_specialization (T : SchemeOverField.{u}) (d : SchemeTowerOver T.scheme) : T.UltrafilterSpecialization :=
  if h : d.SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary then
    (d.ideal_sheaf_tower_of_centers T.structure_morphism_to_spec T.ideal T.mult T.boundary h).boundary_tower_of_maximal
  else
    terminal_specialization T

def cubic_splitting_height_transfer (T : SchemeOverField.{u}) : SchemeOverField.{u} :=
  T.with_boundary (T.boundary.filter (fun D => decide (D ≠ ⊤)))

theorem normalize_boundary_eq_filter (T : SchemeOverField.{u}) :
    cubic_splitting_height_transfer T = T.with_boundary (T.boundary.filter (fun D => decide (D ≠ ⊤))) := rfl

@[simp] theorem transfer_base (T : SchemeOverField.{u}) : (cubic_splitting_height_transfer T).base = T.base := rfl

@[simp] theorem transfer_scheme (T : SchemeOverField.{u}) : (cubic_splitting_height_transfer T).scheme = T.scheme := rfl

@[simp] theorem transfer_structure_morphism (T : SchemeOverField.{u}) : (cubic_splitting_height_transfer T).structure_morphism_to_spec = T.structure_morphism_to_spec := rfl

@[simp] theorem transfer_ideal (T : SchemeOverField.{u}) : (cubic_splitting_height_transfer T).ideal = T.ideal := rfl

@[simp] theorem normalize_boundary_mult (T : SchemeOverField.{u}) : (cubic_splitting_height_transfer T).mult = T.mult := rfl

@[simp] theorem normalize_boundary_dim (T : SchemeOverField.{u}) : (cubic_splitting_height_transfer T).dim = T.dim := rfl

theorem reduced_boundary_eq_filter (T : SchemeOverField.{u}) :
    (cubic_splitting_height_transfer T).boundary = T.boundary.filter (fun D => decide (D ≠ ⊤)) := rfl

def specialization_of_normalized_gap (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization) (wed_100 : T.theta_value_entry_nonvanishing) : T.UltrafilterSpecialization :=
  have hft : LocallyOfFiniteType (cubic_splitting_height_transfer T).structure_morphism_to_spec := wed_100.membership_eq
  let W := finite_type_distinguished_ideal (cubic_splitting_height_transfer T) hft
  let μ := multiplicity_bound (cubic_splitting_height_transfer T).mult
  let D := finite_local_ideals_of_finite_type (cubic_splitting_height_transfer T) hft W μ
  let S := D.exists_fixed_sl_triple W μ
  match ten_variable_degree_induction (cubic_splitting_height_transfer T) S D.local_ideals_projection (ideal_sheaf_tower_of_invariance hinv (cubic_splitting_height_transfer T) rc S D.local_ideal_sheaf) with
  | some d => tower_specialization T d
  | none => terminal_specialization T

def recursive_specialization (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization) : T.UltrafilterSpecialization :=
  if wed_100 : T.theta_value_entry_nonvanishing then
    if order_at_least_locus T.ideal T.mult = ∅ then terminal_specialization T else specialization_of_normalized_gap hinv T rc wed_100
  else
    terminal_specialization T

theorem recursive_specialization_of_empty (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization) (wed_100 : T.theta_value_entry_nonvanishing)
    (h : order_at_least_locus T.ideal T.mult = ∅) : recursive_specialization hinv T rc = terminal_specialization T := by
  unfold recursive_specialization
  rw [dif_pos wed_100, if_pos h]

def specialization_of_dimension_induction (hinv : IdealSheafLocusInvariance.{u}) :
    ∀ T : SchemeOverField.{u}, (∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization) → T.UltrafilterSpecialization :=
  fun T rc => recursive_specialization hinv T rc

end SchemeGeometry_1

end SchemeGeometry_7

end
