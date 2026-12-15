module
public import P.NumberFieldBoundParameters_M94702
public import P.ModularTorsionCoordinate_M25666
public import P.ArithmeticDescentCondition_M28911
public import P.TripleIndices_M38574
public import P.NumberFieldCondition_M73365
public import P.DiscriminantBound_M84351
public import P.DedekindNumberFieldCondition_M71108

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



def finite_place_automorphism_condition {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L] (l : ℕ)
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[K] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x ^ l) < 1

structure KroneckerReductionHypotheses : Prop where
  kronecker : modular_coeff_expansion_prime_multiples
  polynomial_valuation_1 : polynomial_valuation_principle
  prime_residue : arithmetic_descent_condition_2
  prime_residue_condition_40 : number_field_bound_condition
  prime_polynomial_condition_31 : finite_place_height_condition
  symmetric : valuation_condition
  multivariate_condition : dedekind_domain_and_field_condition
  finite_ideal_condition_4 : number_field_condition
  separation : torsion_separation_and_pair_fourier_expansions
  linear : polynomial_evaluation_valuation_condition
  fiber_card_prod_le_card_fin : modular_discriminant_surj_and_orbit_fibers
  relation_of_nonmembership : valuation_bound_condition_7
  modular_value_1 : modular_value_eq_discriminant
  prime_residue_condition_116 : modular_torsion_coordinate_invariance
  prime_residue_condition_75 : torsion_coordinate_fourier_expansion
  prime_residue_spec : torsion_fourier_coeff_galois_action
  prime_reduction_spec : modular_torsion_square_and_cube

end Corollaries_1
