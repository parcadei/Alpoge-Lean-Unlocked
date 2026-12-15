module
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Topology.KrullDimension
public import Mathlib.RingTheory.DedekindDomain.Basic

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.exists_smooth_place_preserved_by_endomorphism
open AlgebraicGeometry

def geometric_ideal_condition : Prop := ∀ (X : Scheme.{0}) (R : Type) [CommRing R] [IsNoetherianRing R] [Ring.DimensionLEOne R]
  (h : X ⟶ Spec (.of R)), LocallyOfFiniteType h → CompactSpace X → topologicalKrullDim X < ⊤

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.exists_smooth_place_preserved_by_endomorphism
