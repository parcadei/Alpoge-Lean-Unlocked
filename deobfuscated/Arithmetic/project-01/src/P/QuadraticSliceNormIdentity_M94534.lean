import P.ChainOfInjectiveReindexing_M50399
import P.ExistsUniformTraceBound_M06476
import P.PrimeQuotientSubstitutionRelations_M39144
import P.Matrix_Complex_M39606

open Module Matrix ComplexArithmetic.K is_dependent_over_set
open int_106
open scoped InnerProductSpace
noncomputable section
namespace finite_place_sum

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : Equ_100} [NumberField M] {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100}

theorem quadratic_slice_norm_identity {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (b : FiniteRelationWitnesses (Fin g) 8) (h : Ω.IsSymm) :
    ComplexMatrix.null Ω b = ex ((exists_coordinate_slice_degree_lt_three b).1 ⬝ᵥ (exists_coordinate_slice_degree_lt_three b).2 : ℚ) * EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b)) := by
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun i => (b.1 i : ℂ) / 8 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin g → ℂ, y = fun i => (b.2 i : ℂ) / 8 := ⟨_, rfl⟩
  have a₁ : complex_of_rooted_direction_system (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b)).1 = x := funext fun i => by simp [hx, complex_of_rooted_direction_system, chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three]
  have a₂ : complex_of_rooted_direction_system (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b)).2 = y := funext fun i => by simp [hy, complex_of_rooted_direction_system, chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three]
  have a₃ : (((exists_coordinate_slice_degree_lt_three b).1 ⬝ᵥ (exists_coordinate_slice_degree_lt_three b).2 : ℚ) : ℂ) = x ⬝ᵥ y := by simp [hx, hy, exists_coordinate_slice_degree_lt_three, dotProduct]
  rw [EvenAutomorphicFunctionConditions, ComplexArithmetic.K.exists_aeval_compatible_specialization, eve_101, a₁, a₂, a₃, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  obtain ⟨z, hz⟩ : ∃ z : Fin g → ℂ, z = fun i => (l i : ℂ) := ⟨_, rfl⟩
  have c₁ : (fun i => l i + (b.1 i : ℂ) / 8) = z + x := by rw [hx, hz]; rfl
  have c₂ : (fun i => (b.2 i : ℂ) / 4) = 2 • y := funext fun i => by
    simp only [hy, Pi.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  have c₃ : x ⬝ᵥ Ω *ᵥ z = z ⬝ᵥ Ω *ᵥ x := by rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  rw [c₁, c₂, ← hz, ex, ex, ex, ← Complex.exp_add, ← Complex.exp_add]
  simp only [two_smul, mulVec_add, dotProduct_add, add_dotProduct, c₃]
  congr 1
  ring

end finite_place_sum

end
