import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.ExistsUniformTraceBound_M06476
import P.WittCoordinateLift_M82723
import P.FieldRangeLeOfRatiosGenerate_M71913

namespace TupleClosureAxioms.H

open NumberField int_106 PairedCoreHypotheses Matrix Complex
open ComplexArithmetic.K (V FiniteRelationWitnesses Adj_101 EvenAutomorphicFunctionConditions trdeg_of_independent_coordinate_polynomials field_range_le_of_ratios_generate exists_kernel_vector_or_bounded_multiplier sym eve_101)

def valuation_two_family_condition (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ ∧ ∀ n, n < Φ n

def subgroup_growth_condition {E ι : Type} [AddCommGroup E] [Module ℂ E] (U : Set E) (g : E → ι → ℂ) (C : ℕ) : Prop :=
  ∀ (k r : ℕ) (P : Fin r → MvPolynomial ι ℂ), (∀ a, (P a).IsHomogeneous k) →
    LinearIndependent ℂ (fun a (u : U) => MvPolynomial.eval (g u) (P a)) →
      r ≤ (C * (k + 1)) ^ Module.finrank ℂ E

def ext {E ι : Type} (F : E → ℂ) (g : E → ι → ℂ) (u : E) (o : Option ι) : ℂ := o.elim (F u) (g u)

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure RationalSymplecticTransport (N : ℕ) (T : V ν →ₗ[ℝ] V ν) (Ω Ω' u : Matrix ν ν ℂ) : Prop where
  ne : N ≠ 0
  sym : ∀ a b, sym (T a) (T b) = sym a b
  eve_101 : ∀ a, eve_101 Ω' (T a) = u *ᵥ eve_101 Ω a
  int : ∀ l, ∃ l', (N : ℝ) • T (exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier l'

def One (m : ℕ) (T : V ν →ₗ[ℝ] V ν) : Prop := ∀ l, ∃ l', T (exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier l + (m : ℝ) • exists_kernel_vector_or_bounded_multiplier l'

def valuation_neighborhood_condition (m : ℕ) (a : V ν) : Prop := m ≠ 0 ∧ ∃ l, (m : ℝ) • a = exists_kernel_vector_or_bounded_multiplier l

end

variable {L : Equ_100} [NumberField L]
variable {r : ℕ} (ω ω' : Fin r → L)
end TupleClosureAxioms.H
