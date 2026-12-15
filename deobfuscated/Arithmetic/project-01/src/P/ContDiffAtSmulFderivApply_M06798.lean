import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.ChainOfInjectiveReindexing_M50399
import P.ExistsUniformTraceBound_M06476
import P.WittCoordinateLift_M82723

set_option linter.unusedSectionVars false
open Module Matrix ComplexArithmetic.K is_dependent_over_set int_106
noncomputable section
namespace finite_place_sum.K.DifferentialGeneratingSystem

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def integral_field_realization_norm_of_coords (r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : FiniteRelationWitnesses (Fin g) r) : ℂ := EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b))

def relation_locus (g r : ℕ) : Set (FiniteRelationWitnesses (Fin g) r → ℂ) := {y | ∃ (Ω : _) (c : ℂ), Adj_101 Ω ∧ c ≠ 0 ∧ y = c • integral_field_realization_norm_of_coords r Ω}

structure MonomialPhaseOperator (M : End ℂ (FiniteRelationWitnesses (Fin g) r → ℂ)) : Prop where
  mon : ∃ (π : Equiv.Perm (FiniteRelationWitnesses (Fin g) r)) (ε : FiniteRelationWitnesses (Fin g) r → ℂ), (∀ b, ε b ^ (2 * r ^ 2) = 1) ∧
    (∀ b b', 4 • (exists_coordinate_slice_degree_lt_three b' - exists_coordinate_slice_degree_lt_three b) ∈ NondegenerateAdjointRepresentation _ → 4 • (exists_coordinate_slice_degree_lt_three (π b') - exists_coordinate_slice_degree_lt_three (π b)) ∈ NondegenerateAdjointRepresentation _) ∧
    ∀ y b, M y b = ε b * y (π b)
  map : ∀ y ∈ relation_locus g r, M y ∈ relation_locus g r

def ArithmeticCompatibility (K : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  Adj_101 Ω ∧ ∀ x : Fin g → ℝ, x ⬝ᵥ x ≤ K * x ⬝ᵥ Ω.map Complex.im *ᵥ x

def ReductionCompatible (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := ArithmeticCompatibility (2 * (g + 1) ^ g) Ω ∧ ∀ i j, |(Ω i j).re| ≤ 1

def compatible_derivation (r N : ℕ) (h : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∀ Ω, Adj_101 Ω → ∃ φ : ℂ → ℂ, DiffContOnCl ℂ φ (Metric.ball 0 1) ∧ ∀ t : ℂ, 0 ≤ t.im →
    h (Ω + t • 1) = ex (t / r ^ 2) ^ N * φ (ex (t / r ^ 2))

abbrev ZeroFreePolydisc (g : ℕ) : Type := ℂ × (Sym2 (Fin g) → ℂ)

def cont_diff_at_smul_fderiv_apply (u : ZeroFreePolydisc g) : Matrix (Fin g) (Fin g) ℂ := .of fun i j => u.2 s(i, j)

def common_zero_iff_of_span_eq (r : ℕ) (u : ZeroFreePolydisc g) : FiniteRelationWitnesses (Fin g) r → ℂ := Complex.exp u.1 • integral_field_realization_norm_of_coords r (cont_diff_at_smul_fderiv_apply u)

end finite_place_sum.K.DifferentialGeneratingSystem

end
