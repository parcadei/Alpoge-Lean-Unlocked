import P.ArithmeticFunctionFamilyOfIntertwining_M40825
import P.PrimeSpecializationOfUniformizer_M67456
import P.SumLogNormLe_M35075
import P.PrimeIdealCountLtPower_M45138
set_option autoImplicit false

theorem CanonicalHeights_1.P.canonical_height_integral_bound : CanonicalHeights_1.canonical_height_local_condition := by
  intro K L _ _ N le is_compatible_lie_extension h
  letI : Algebra K L := (IntermediateField.inclusion le).toAlgebra
  refine CanonicalHeights_1.P.NumberFieldDedekindDomain.prime_specialization_of_uniformizer K L is_compatible_lie_extension residue_matrix_condition_6.F.PrimePowerArithmetic.discriminant_multiplicity_le fun v c => IdealMatrices.ramification_index_one_of_trivial_inertia (fun _ => rfl) v ?_
  rintro g ⟨E, a⟩
  refine h _ (AlgEquiv.ofRingEquiv (f := g.1) fun q => map_ratCast g.1 q) (fun m => c ?_) (fun x => g.2 x x.2) ⟨E.p, E.prime, E.e, E.above, fun z l => ?_⟩
  · have k : algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) N ∈ v.asIdeal := m
    rwa [map_natCast] at k
  · have k := a z l
    rw [pow_one] at k
    exact k
