module
public import P.ExistsResidueSpecialization_M57832
public import P.WittCoordinateLift_M36453

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101

def exists_bounded_int_eval_ne_zero (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {n : ℕ} (z : WittCoordinateLift (ZMod (p ^ n))) : PolynomialElimination_2.WittCoordinateLift p (Fin 7) K :=
  PolynomialElimination_2.integer_witt_lift p K fun l => ((z l).val : ℤ)

def constraint_submodule_1 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (N : ℝ) :
    SevenIndexConstraint (WittCoordinateLift (ZMod (p ^ n))) → Submodule K (PolynomialElimination_2.height_parameter_space p (PolynomialElimination_2.seven_component_weight n) K N)
  | .t z T θ => PolynomialElimination_2.exists_bounded_integral_polynomial p (PolynomialElimination_2.seven_component_weight n) K N (PolynomialElimination_2.weight_filtration_submodule (PolynomialElimination_2.seven_component_weight n) K (exists_bounded_int_eval_ne_zero p K z) (PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ * N))
  | .c ω γ => PolynomialElimination_2.exists_bounded_integral_polynomial p (PolynomialElimination_2.seven_component_weight n) K N (PolynomialElimination_2.weight_filtration p (PolynomialElimination_2.seven_component_weight n) K (fun l => (ω l : ℝ)) (γ * N))

def subspace_distance_3 {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A B : Submodule K V) : ℝ :=
  (Module.finrank K ↥(A ⊔ B) : ℝ) - Module.finrank K B

def prime_residue_parameter : prime_residue_space := fun p _ n N x y =>
  subspace_distance_3 (x.eval (constraint_submodule_1 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n N)) (y.eval (constraint_submodule_1 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n N)) /
    Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (PolynomialElimination_2.height_parameter_space p (PolynomialElimination_2.seven_component_weight n) (PrimeLocalAnalysis.padic_matrix_set_transform p) N)

end Ari_102.Pri_101
