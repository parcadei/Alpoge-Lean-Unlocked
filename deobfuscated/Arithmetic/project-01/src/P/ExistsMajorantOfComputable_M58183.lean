import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.RationalSymplecticTransport_M56999

namespace TupleClosureAxioms.H

open NumberField int_106 PairedCoreHypotheses Matrix Complex
open ComplexArithmetic.K (V FiniteRelationWitnesses Adj_101 EvenAutomorphicFunctionConditions trdeg_of_independent_coordinate_polynomials field_range_le_of_ratios_generate exists_kernel_vector_or_bounded_multiplier sym eve_101 exi_110 ex DifferentiablePointGerm)

theorem exists_majorant_of_computable {Φ : ℕ → ℕ} (h : Computable Φ) : ∃ Ψ, valuation_two_family_condition Ψ ∧ ∀ m n, m ≤ n → Φ m ≤ Ψ n := by
  let Ψ (n : ℕ) : ℕ := Nat.rec (Φ 0 + 1) (fun n x => x + Φ (n + 1) + 1) n
  have s (n) : Ψ (n + 1) = Ψ n + Φ (n + 1) + 1 := rfl
  have m : Monotone Ψ := monotone_nat_of_le_succ fun n => by rw [s]; omega
  refine ⟨Ψ, ⟨Computable.nat_rec .id (.const _) (h := fun _ x => x.2 + Φ (x.1 + 1) + 1)
    (show Computable fun y : ℕ × ℕ × ℕ => y.2.2 + Φ (y.2.1 + 1) + 1 by fun_prop), m, fun n => ?_⟩,
    fun a n e => le_trans ?_ (m e)⟩
  · induction n with
    | zero => exact Nat.succ_pos _
    | succ n ih => rw [s]; omega
  · cases a
    · exact Nat.le_succ _
    · rw [s]; omega

end TupleClosureAxioms.H
