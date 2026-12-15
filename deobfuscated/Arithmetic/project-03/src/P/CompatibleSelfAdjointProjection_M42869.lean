import P.ProjectiveTorusEmbedding_M12102
import P.ExistsLatticePreimageOfIntegralPairing_M65890

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix

variable {g c : ℕ}

structure CompatibleSelfAdjointProjection (Ω : Matrix (Fin g) (Fin g) ℂ) (e : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a, eve_101 Ω (e a) = N *ᵥ eve_101 Ω a
  adjoint : ∀ a b, sym (e a) b = sym a (e b)
  idempotent : ∀ a, e (e a) = e a

structure PeriodMapCompatibility (Ω : Matrix (Fin g) (Fin g) ℂ) (Ω' : Matrix (Fin c) (Fin c) ℂ) (T : V (Fin c) →ₗ[ℝ] V (Fin g)) :
    Prop where
  exi_130 : Adj_101 Ω'
  linear : ∃ A : Matrix (Fin g) (Fin c) ℂ, ∀ a, eve_101 Ω (T a) = A *ᵥ eve_101 Ω' a
  form : ∀ a b, sym (T a) (T b) = sym a b
  integral : ∀ a l, T a = exists_kernel_vector_or_bounded_multiplier l → ∃ l', a = exists_kernel_vector_or_bounded_multiplier l'

def finite_place_lattice (g : ℕ) : AddSubgroup (V (Fin g)) := (AddMonoidHom.mk' exists_kernel_vector_or_bounded_multiplier AdjointGeneratingTriple.weierstrass_p_add).range

def period_subgroup_transform (Λ : AddSubgroup (V (Fin g))) : AddSubgroup (V (Fin g)) where
  carrier := {b | derivation_coordinate_condition Λ b}
  add_mem' := derivation_coordinate_condition.add
  zero_mem' _ _ := ⟨0, by simp [sym]⟩
  neg_mem' h l hl := (h l hl).elim fun n e => ⟨-n, by rw [AdjointGeneratingTriple.sym_neg_left, e, Int.cast_neg]⟩

def integer_matrix_condition_5 : Prop := ∀ (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (H : AddSubgroup (V (Fin g)))
  (S : Set (V (Fin g) → ℂ)), Adj_101 Ω → Even N → N ≠ 0 → (∀ F ∈ S, Wei_100 N Ω 1 F) → (∀ x, x ∈ H ↔ ∀ F ∈ S, F x = 0) →
  ∃ e, CompatibleSelfAdjointProjection Ω e ∧ (∀ x, e x ∈ H) ∧
    ∀ x ∈ H, ∃ l, (polynomial_level_bound g N ^ 2).factorial • (x - e x) = (N : ℝ) • exists_kernel_vector_or_bounded_multiplier l

end NumberFieldEmbeddings_1
