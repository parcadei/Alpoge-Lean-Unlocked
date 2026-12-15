module
public import P.MatrixSizeBound_M11694

@[expose] public section

open Polynomial

namespace w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1

def polynomial_degree_condition_16 : Prop := ∀ (b ρ s n : ℕ), n ≤ b → ρ ≤ b → s ≤ b →
  100 * n * ((ρ + 1) * matrix_size_bound_3 b ^ s) * (2000 * matrix_size_bound_3 b * s ^ 3) ^ s < 2 ^ (8 * (b + 2) ^ 2)

def projective_coordinate_condition_3 : Prop := ∀ (σ : Type) (P Q : MvPolynomial σ ℤ),
  ∑ a ∈ (P * Q).support, ((P * Q).coeff a).natAbs ≤
    (∑ a ∈ P.support, (P.coeff a).natAbs) * ∑ a ∈ Q.support, (Q.coeff a).natAbs

def polynomial_coefficient_condition : Prop := ∀ (f : ℂ[X]), f.Monic → ∀ z : ℂ, f.eval z = 0 →
  ‖z‖ ≤ 1 + ∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖

end w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1
