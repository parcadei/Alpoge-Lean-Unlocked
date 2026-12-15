module
public import P.WeightedLatticeBasis_M06334

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Polynomial

section Local
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def is_uniformizer (O : ValuationSubring K) (π : K) : Prop :=
  π ∈ O ∧ π ≠ 0 ∧ ∀ x ∈ O, O.valuation x < 1 ↔ ∃ y ∈ O, x = π * y

def DifferentialPointConfiguration (t : K) (P : k[X]) (O : ValuationSubring K) : Prop :=
  valuation_subring_condition_1 k K O ∧ t ∈ O ∧ O.valuation (aeval t P) < 1

def differential_regular_at (O : ValuationSubring K) (w : Ω[K⁄k]) : Prop :=
  w ∈ Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}

def valuation_fiber (t : K) (P : k[X]) : Set K := {x | ∀ O : ValuationSubring K, DifferentialPointConfiguration k K t P O → x ∈ O}

end Local

end w_arith.tower_pairing_criterion
