import Mathlib
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

structure SmoothCenterStep {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : Type (u + 1) where
  center : X.IdealSheafData
  smooth_boundary_strata : AlgebraicGeometry.Smooth (center.subschemeι ≫ p)
  boundary_open_subscheme_property : boundary_resolution_condition p center E
  center_admissible : ideal_sheaf_relation I center
  obj : Scheme.{u}
  map : obj ⟶ X
  boundary_lt_eq : ideal_morphism_condition map center
  ideal_sheaf : obj.IdealSheafData
  exceptional_mul_eq_comap : pullback_ideal_sheaf map center * ideal_sheaf = I.comap map

namespace SmoothCenterStep

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

def structure_morphism_to_spec (s : SmoothCenterStep p I E) : s.obj ⟶ Spec (CommRingCat.of k) := s.map ≫ p

theorem smooth_step_structure (s : SmoothCenterStep p I E) : s.structure_morphism_to_spec = s.map ≫ p := rfl

def exists_nonzero_poly_vanishing_on_exceptional (s : SmoothCenterStep p I E) : s.obj.IdealSheafData :=
  pullback_ideal_sheaf s.map s.center

theorem exceptional_ideal_eq_comap (s : SmoothCenterStep p I E) : s.exists_nonzero_poly_vanishing_on_exceptional = s.center.comap s.map := rfl

def boundary_1 (s : SmoothCenterStep p I E) : List s.obj.IdealSheafData :=
  E.map (transform_ideal_sheaf s.map s.center) ++ [s.exists_nonzero_poly_vanishing_on_exceptional]

theorem aeval_normalized_coordinates (s : SmoothCenterStep p I E) :
    s.boundary_1 = E.map (transform_ideal_sheaf s.map s.center) ++ [s.exists_nonzero_poly_vanishing_on_exceptional] := rfl

theorem smooth_step_transform (s : SmoothCenterStep p I E) :
    is_ideal_transform s.map s.center I s.ideal_sheaf := s.exceptional_mul_eq_comap

end SmoothCenterStep

structure MarkedBlowupSequence {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) extends BlowupSequence_1 X where
  ideal : ∀ i : ℕ, (toBlowupSequence_1.extend_by_product i).IdealSheafData
  boundary : ∀ i : ℕ, List (toBlowupSequence_1.extend_by_product i).IdealSheafData
  eq_zero_of_pderiv_closed : ideal 0 = I.comap (toBlowupSequence_1.structure_morphism_to_spec 0)
  boundary_zero : boundary 0 = E.map (fun D => D.comap (toBlowupSequence_1.structure_morphism_to_spec 0))
  smooth_boundary_strata : ∀ i, i < toBlowupSequence_1.length →
    AlgebraicGeometry.Smooth
      ((toBlowupSequence_1.center i).subschemeι ≫ toBlowupSequence_1.structure_morphism_to_spec i ≫ p)
  boundary_open_subscheme_property : ∀ i, i < toBlowupSequence_1.length →
    boundary_resolution_condition (toBlowupSequence_1.structure_morphism_to_spec i ≫ p) (toBlowupSequence_1.center i) (boundary i)
  center_admissible : ∀ i, i < toBlowupSequence_1.length →
    ideal_sheaf_relation (ideal i) (toBlowupSequence_1.center i)
  boundary_index_lt_1 : ∀ i, i < toBlowupSequence_1.length →
    pullback_ideal_sheaf (toBlowupSequence_1.transition_map i) (toBlowupSequence_1.center i) * ideal (i + 1) =
      (ideal i).comap (toBlowupSequence_1.transition_map i)
  local_index_lt : ∀ i, i < toBlowupSequence_1.length →
    boundary (i + 1) =
      (boundary i).map (transform_ideal_sheaf (toBlowupSequence_1.transition_map i) (toBlowupSequence_1.center i)) ++
        [pullback_ideal_sheaf (toBlowupSequence_1.transition_map i) (toBlowupSequence_1.center i)]

namespace MarkedBlowupSequence

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

def stage_structure_map (s : MarkedBlowupSequence p I E) (i : ℕ) :
    s.toBlowupSequence_1.extend_by_product i ⟶ Spec (CommRingCat.of k) :=
  s.toBlowupSequence_1.structure_morphism_to_spec i ≫ p

theorem structure_map_eq_comp (s : MarkedBlowupSequence p I E) (i : ℕ) :
    s.stage_structure_map i = s.toBlowupSequence_1.structure_morphism_to_spec i ≫ p := rfl

theorem smooth_tower_center (s : MarkedBlowupSequence p I E) (i : ℕ) (h : i < s.toBlowupSequence_1.length) :
    AlgebraicGeometry.Smooth ((s.toBlowupSequence_1.center i).subschemeι ≫ s.stage_structure_map i) :=
  s.smooth_boundary_strata i h

theorem tower_center_boundary_resolution (s : MarkedBlowupSequence p I E) (i : ℕ) (h : i < s.toBlowupSequence_1.length) :
    boundary_resolution_condition (s.stage_structure_map i) (s.toBlowupSequence_1.center i) (s.boundary i) :=
  s.boundary_open_subscheme_property i h

def exists_nonzero_poly_vanishing_on_exceptional (s : MarkedBlowupSequence p I E) (i : ℕ) : (s.toBlowupSequence_1.extend_by_product (i + 1)).IdealSheafData :=
  pullback_ideal_sheaf (s.toBlowupSequence_1.transition_map i) (s.toBlowupSequence_1.center i)

theorem exceptional_ideal_eq_comap (s : MarkedBlowupSequence p I E) (i : ℕ) :
    s.exists_nonzero_poly_vanishing_on_exceptional i = (s.toBlowupSequence_1.center i).comap (s.toBlowupSequence_1.transition_map i) := rfl

theorem tower_successor_transform (s : MarkedBlowupSequence p I E) (i : ℕ)
    (h : i < s.toBlowupSequence_1.length) :
    is_ideal_transform (s.toBlowupSequence_1.transition_map i) (s.toBlowupSequence_1.center i)
      (s.ideal i) (s.ideal (i + 1)) :=
  s.boundary_index_lt_1 i h

theorem affine_embedding_stage_property_2 (s : MarkedBlowupSequence p I E) (i : ℕ) (h : i < s.toBlowupSequence_1.length) :
    s.boundary (i + 1) =
      (s.boundary i).map
          (transform_ideal_sheaf (s.toBlowupSequence_1.transition_map i) (s.toBlowupSequence_1.center i)) ++
        [s.exists_nonzero_poly_vanishing_on_exceptional i] :=
  s.local_index_lt i h

def boundary_product_ideal (s : MarkedBlowupSequence p I E) :
    (s.toBlowupSequence_1.extend_by_product s.toBlowupSequence_1.length).IdealSheafData :=
  s.ideal s.toBlowupSequence_1.length

theorem terminal_ideal_eq (s : MarkedBlowupSequence p I E) :
    s.boundary_product_ideal = s.ideal s.toBlowupSequence_1.length := rfl

def terminal_product_ideal (s : MarkedBlowupSequence p I E) :
    List (s.toBlowupSequence_1.extend_by_product s.toBlowupSequence_1.length).IdealSheafData :=
  s.boundary s.toBlowupSequence_1.length

theorem terminal_boundary_eq (s : MarkedBlowupSequence p I E) :
    s.terminal_product_ideal = s.boundary s.toBlowupSequence_1.length := rfl

def boundary_sequence_admissible_1 (s : MarkedBlowupSequence p I E) : Prop := s.boundary_product_ideal = ⊤

theorem terminal_iff_order_locus_empty (s : MarkedBlowupSequence p I E) : s.boundary_sequence_admissible_1 ↔ s.boundary_product_ideal = ⊤ := Iff.rfl

end MarkedBlowupSequence

end SchemeGeometry_7
