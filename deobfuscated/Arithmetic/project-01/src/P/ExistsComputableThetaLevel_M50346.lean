import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.MemRangeOfFiniteAutomorphismOrbit_M11823
import P.ExistsAlgClosedValuationExtension_M76893
import P.SubstitutionAdditionLaw_M29070
import P.ExistsBoundedReductionOfLocalBounds_M65448
import P.AutomorphismExOfIntegralMul_M07951
import P.ScalarExtensionSizeBound_M73695

open Module Matrix ComplexArithmetic.K is_dependent_over_set int_106
noncomputable section
namespace finite_place_sum.K.DifferentialGeneratingSystem

theorem exists_computable_theta_level : ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ) (σ : RingAut ℂ), Adj_101 Ω → c ≠ 0 →
    σ (ex (1 / R g ^ 2)) = ex (1 / R g ^ 2) →
    (∀ b : FiniteRelationWitnesses (Fin g) (R g), σ (EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b)) / c) = EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b)) / c) → ∀ N : ℕ, N ≠ 0 →
      ∃ U, DualLieFrames.ContinuousAutomorphismLift (fun t : ℚ => ex t) (fun a => EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a) / c) σ N U ∧
        ∀ l ∈ is_dependent_over_set.NondegenerateAdjointRepresentation (Fin g), ∃ l' ∈ is_dependent_over_set.NondegenerateAdjointRepresentation (Fin g), U l = l + 32 • l' :=
  exists_computable_projective_orbit_bound (scalar_extension_size_bound.imp fun _ h g r => h.2 g r ℂ)

end finite_place_sum.K.DifferentialGeneratingSystem

end
