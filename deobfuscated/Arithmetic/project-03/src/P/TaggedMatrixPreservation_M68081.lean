import P.Core_M06462
import P.CommutingLefschetzData_M97962
import P.IndependentSumOfProductMap_M97660
import P.NonemptyComplexEmbedding_M79121
import P.ExistsCommonClosedExtension_M74934
import P.DedekindArithmeticCondition_M12958
import P.FiniteGeometricResult_M18569
import P.ExistsRingMapsWithNilpotentImages_M29018
import P.ComplexCoordinateRelation_M22594

namespace complex_coordinate_families_condition.TaylorCoefficient

open PairedCoreHypotheses Matrix Complex Filter Topology Polynomial
open TupleClosureAxioms (complex_coordinate_relation)
variable {ν ι A : Type} [Fintype ν] [Fintype ι] [AddCommGroup A]

structure TaggedMatrixPreservation (π : (ν → ℂ) →+ A) (f : (ν → ℂ) → ι → ℂ) : Prop where
  exists_theta_mem_mul_with_smul_identity : Function.Surjective π
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, complex_coordinate_relation (f z) (f w) ↔ π z = π w
  scalar_eq_zero_of_tangent_relation : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  exists_finite_valuation_cover_2 : ∃ K, IsCompact K ∧ ∀ z, ∃ w ∈ K, π z = π w

def stable_submodule (π : (ν → ℂ) →+ A) : Prop := ∀ᶠ z in 𝓝[≠] 0, π z ≠ 0

end complex_coordinate_families_condition.TaylorCoefficient
