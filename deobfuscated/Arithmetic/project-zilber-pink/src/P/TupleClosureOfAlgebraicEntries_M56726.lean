import P.IntegralDifferentialHypothesis_M26789
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.LocalProductBound_M37438
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list
open Matrix MvPowerSeries RankedValueSpace
open Lie (ProductFieldAutomorphism)
def tuple_closure_of_algebraic_entries : Prop := local_product_bound (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 5)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {p} e r _ => ∀ m (R R' : Type) [CommRing R] [CommRing R'] (a : ScaledLaurentMonomialData _ m R) (a' : ScaledLaurentMonomialData _ m R') (U V : RingExtensionWithParameters p e.W m) N
  (I : CompatibleRingLift p e.H e.μ e.valuation_ring_endomorphism (4 * N + 1) a U) (I' : CompatibleRingLift p e.H e.μ e.valuation_ring_endomorphism (4 * N + 1) a V) π, ∀ x ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N,
  ∀ (y : R' →+* V.S) g G' (f : U.S →+* BasePointFreeForms 1 e.W) (F : V.S →+* r.O), a.AffineRelationSystem p e.H e.μ ⊤ → a'.AffineRelationSystem p e.H e.μ ⊤ → a'.WeightedIrreducibilityBounds p → I.ring_lift_compatible I' π →
    ProductFieldAutomorphism e.H.L g → RingBifiltration e.H e.μ g → (∀ d, differential_transform_compatible e.H I'.c a' d (RingHom.id _) y (g * x.map V.j)) → ControlledFiberMap p e.H a' I'.c.φ y G' →
    com_120 I'.c.φ I'.c.G G' (g * x.map V.j) → f.comp U.j = C → F.comp π = r.ι.comp f → laurent_series_compatible r.ρ (F.comp y) →
    (∀ i, IsAlgebraic r.ι.range (F (y (a'.t i)))) → (∀ i j, IsAlgebraic r.ι.range (F (g i j))) →
      TupleClosureAxioms π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})
end finite_scale_index.period_coordinate_list
