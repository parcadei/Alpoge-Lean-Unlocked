import P.PrescribedLocalFactors_M75553

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure IntegralSymplecticAffineMap (ν : Type) [Fintype ν] where
  map : V ν ≃ₗ[ℝ] V ν
  mat_110 : (ν → ℤ) × (ν → ℤ)
  map_lattice : ∀ l, ∃ l', map (exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier l'
  symm_preserves_lattice : ∀ l, ∃ l', map.symm (exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier l'
  sym_map : ∀ a b, sym (map a) (map b) = sym a b

def IntegralSymplecticAffineMap.symplectic_period_relation (T : IntegralSymplecticAffineMap ν) (Ω W : Matrix ν ν ℂ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ (∃ A : Matrix ν ν ℂ, A.det ^ 4 = κ ^ 8 ∧ ∀ a, eve_101 W (T.map a) = A *ᵥ eve_101 Ω a) ∧
    ∀ a, EvenAutomorphicFunctionConditions Ω a = κ * trdeg_of_independent_coordinate_polynomials 1 (torsion_card_le_degree_pow 2 T.mat_110) (EvenAutomorphicFunctionConditions W) (T.map a)

end NumberFieldEmbeddings_1
