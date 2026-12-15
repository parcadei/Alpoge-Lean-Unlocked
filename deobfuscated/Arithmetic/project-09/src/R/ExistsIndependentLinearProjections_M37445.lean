import Mathlib
import R.ExistsCommonNumberField_M94334
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.SemilinearDegreeTransfer_M95436
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

section Combinatorics

variable {Y : Scheme.{u}}

def indexed_ideal_product (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) : Y.IdealSheafData :=
  ⨆ j ∈ J, L.get j

@[simp]
theorem indexed_ideal_product_eq_sup (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) :
    indexed_ideal_product L J = ⨆ j ∈ J, L.get j := rfl

def exists_independent_linear_projections (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) : Set (Set ↥Y) :=
  {C | IsIrreducible C ∧ C ⊆ ((indexed_ideal_product L J).support : Set ↥Y) ∧
    ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ ((indexed_ideal_product L J).support : Set ↥Y) → C' = C}

open Classical in
def ideal_sheaf_order_on (I : Y.IdealSheafData) (C : Set ↥Y) : ℕ∞ :=
  if h : IsIrreducible C then ideal_order_at I h.genericPoint else 0

def ideal_stratum_condition (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) (r : ℕ)
    (J : Finset (Fin L.length)) (C : Set ↥Y) : Prop :=
  J.card = r ∧ C ∈ exists_independent_linear_projections L J ∧ (m : ℕ∞) ≤ ideal_sheaf_order_on I C

def boundary_order_index (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y), ideal_stratum_condition I m L r J C}

def marked_ideal_order (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ∞ :=
  ⨆ (J : Finset (Fin L.length)) (C : Set ↥Y)
    (_ : ideal_stratum_condition I m L (boundary_order_index I m L) J C), ideal_sheaf_order_on I C

def local_reconstruction_condition (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) : Prop :=
  ∃ C : Set ↥Y, ideal_stratum_condition I m L (boundary_order_index I m L) J C ∧ ideal_sheaf_order_on I C = marked_ideal_order I m L

def chart_index {n : ℕ} (J : Finset (Fin n)) : ℕ :=
  ∑ j ∈ J, 2 ^ (n - 1 - (j : ℕ))

def boundary_complexity (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ :=
  sSup {c : ℕ | ∃ J : Finset (Fin L.length), local_reconstruction_condition I m L J ∧ chart_index J = c}

open Classical in
def selected_ideal_indices (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) :
    Finset (Fin L.length) :=
  if h : ∃ J : Finset (Fin L.length), local_reconstruction_condition I m L J ∧ chart_index J = boundary_complexity I m L then
    h.choose
  else ∅

def boundary_center_locus (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : Set ↥Y :=
  ⋃₀ {C : Set ↥Y |
    ideal_stratum_condition I m L (boundary_order_index I m L) (selected_ideal_indices I m L) C ∧ ideal_sheaf_order_on I C = marked_ideal_order I m L}

def ideal_of_open_image {V : Scheme.{u}} (ι : V ⟶ Y) (S : Set ↥V) (hS : IsOpen S) : Y.IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (AlgebraicGeometry.Scheme.Opens.ι (X := V) ⟨S, hS⟩ ≫ ι)

open Classical in
def combine_ideal_sheaves_1 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : Y.IdealSheafData :=
  if h : boundary_order_index I m L ≠ 0 ∧
      IsOpen (⇑(indexed_ideal_product L (selected_ideal_indices I m L)).subschemeι.base ⁻¹' boundary_center_locus I m L) then
    ideal_of_open_image (indexed_ideal_product L (selected_ideal_indices I m L)).subschemeι
      (⇑(indexed_ideal_product L (selected_ideal_indices I m L)).subschemeι.base ⁻¹' boundary_center_locus I m L) h.2
  else ⊤

end Combinatorics

namespace IdealSheafTowerWithProjections

section h_arg_733

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def terminal_ideal_sheaf_2 (d : IdealSheafTowerWithProjections p I m E) : (d.obj d.length).IdealSheafData :=
  combine_ideal_sheaves_1 (d.ideal d.length) m (d.boundary d.length)

def tower_admissible (d : IdealSheafTowerWithProjections p I m E) : Prop :=
  terminal_ideal_sheaf_2 d ≠ ⊤ ∧
  AlgebraicGeometry.Smooth ((terminal_ideal_sheaf_2 d).subschemeι ≫ d.proj d.length ≫ p) ∧
  boundary_resolution_condition (d.proj d.length ≫ p) (terminal_ideal_sheaf_2 d) (d.boundary d.length) ∧
  (((terminal_ideal_sheaf_2 d).support : Set ↥(d.obj d.length)) ⊆ order_at_least_locus (d.ideal d.length) m) ∧
  (∃ B : (exists_extended_bound_model (terminal_ideal_sheaf_2 d)).IdealSheafData,
    ((terminal_ideal_sheaf_2 d).comap (exists_extended_bound_model.proj (terminal_ideal_sheaf_2 d))) ^ m * B =
      (d.ideal d.length).comap (exists_extended_bound_model.proj (terminal_ideal_sheaf_2 d)))

open Classical in
def transform_ideal_sheaf_tower (hinv : IdealSheafLocusInvariance.{u}) (d : IdealSheafTowerWithProjections p I m E) :
    IdealSheafTowerWithProjections p I m E :=
  if h : tower_admissible d then
    d.append_reindexed_tower_maps
      (smooth_center_tower (d.proj d.length ≫ p) (d.ideal d.length) m (d.boundary d.length)
        (terminal_ideal_sheaf_2 d) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) hinv
  else d

def iterate_ideal_sheaf_tower (hinv : IdealSheafLocusInvariance.{u}) (d : IdealSheafTowerWithProjections p I m E) :
    ℕ → IdealSheafTowerWithProjections p I m E
  | 0 => d
  | (n + 1) => transform_ideal_sheaf_tower hinv (iterate_ideal_sheaf_tower hinv d n)

theorem iterate_ideal_sheaf_tower_zero (hinv : IdealSheafLocusInvariance.{u}) (d : IdealSheafTowerWithProjections p I m E) :
    iterate_ideal_sheaf_tower hinv d 0 = d := rfl

theorem iterate_tower_succ (hinv : IdealSheafLocusInvariance.{u}) (d : IdealSheafTowerWithProjections p I m E) (n : ℕ) :
    iterate_ideal_sheaf_tower hinv d (n + 1) = transform_ideal_sheaf_tower hinv (iterate_ideal_sheaf_tower hinv d n) := rfl

def tower_locus_invariance (hinv : IdealSheafLocusInvariance.{u}) (d : IdealSheafTowerWithProjections p I m E) (n : ℕ) : Prop :=
  (iterate_ideal_sheaf_tower hinv d (n + 1)).length = (iterate_ideal_sheaf_tower hinv d n).length

end h_arg_733

end IdealSheafTowerWithProjections

section Seq

variable {k : Type u} [Field k] {X : Scheme.{u}}

def invariant_ideal_tower (hinv : IdealSheafLocusInvariance.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) : IdealSheafTowerWithProjections p I m E :=
  IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E)
    (sInf {n : ℕ | IdealSheafTowerWithProjections.tower_locus_invariance hinv (ideal_sheaf_tower p I m E) n})

end Seq

def invariant_ideal_sheaf_locus (hinv : IdealSheafLocusInvariance.{u}) : scheme_parameter_type.{u} :=
  fun T => (invariant_ideal_tower hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary).boundary_tower_of_maximal

theorem maximal_boundary_tower_eq (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u}) :
    invariant_ideal_sheaf_locus hinv T =
      (invariant_ideal_tower hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary).boundary_tower_of_maximal := rfl

end SchemeGeometry_7

end
