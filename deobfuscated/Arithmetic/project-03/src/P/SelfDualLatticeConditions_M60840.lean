import P.PadicComplexRealization_M04784
import P.PrimeQuotientSubstitutionRelations_M39144
import P.AlgebraicNumbers_M47248

open Module Matrix ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData
open int_106 hiding Alg_100
open NumberFieldTower_1 (Alg_100)
open scoped InnerProductSpace
noncomputable section
namespace finite_place_sum

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : Equ_100} [NumberField M] {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100}

structure Ab (M : Equ_100) (e : Alg_100 →+* ℂ) (ε : ℚ → Alg_100) (n : Type) [Fintype n] [DecidableEq n] where
  θ : auxiliary_index_type n → Alg_100
  Φ : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n ⧸ NondegenerateAdjointRepresentation n)
  Ω : Matrix n n ℂ
  c : ℂ
  measure_estimate_of_continuous_graph : TorsionActionCompatibility ε θ Φ
  dyadic_quadratic_valuation_bound : PadicComplexRealization e Ω c ε θ

omit [Fintype n] [DecidableEq n] in
theorem reindex_smul_2 (t : ℚ) (a : auxiliary_index_type n) : chain_of_injective_reindexing (t • a) = (t : ℝ) • chain_of_injective_reindexing a := by ext <;> simp [chain_of_injective_reindexing]

structure SelfDualLatticeConditions (Φ : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n ⧸ NondegenerateAdjointRepresentation n)) (l : ℕ) (L : AddSubgroup (auxiliary_index_type n)) :
    Prop where
  ne : l ≠ 0
  dual : ∀ a, a ∈ L ↔ ∀ b ∈ L, ∃ z : ℤ, auxiliary_polynomial_substitution_1 a b = z
  le : ∀ a ∈ L, l • a ∈ NondegenerateAdjointRepresentation n
  trace_span_of_paired_scalars : ∀ g (a a' : auxiliary_index_type n), Φ g a = a' → l • a ∈ L → l • a' ∈ L

end finite_place_sum

end
