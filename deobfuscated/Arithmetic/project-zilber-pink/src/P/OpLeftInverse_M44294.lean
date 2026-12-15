module
public import P.ExistsAlgClosedValuationExtension_M10891

@[expose] public section

noncomputable section
open scoped ENNReal
namespace com_125.Field.PrimeIdealModel
open Ari_102
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem op_left_inverse (s : Matrix μ κ O) (t : Matrix κ ι O) (S : B.T.Sub ι) : B.frobenius_descent_of_stable s (B.frobenius_descent_of_stable t S) = B.frobenius_descent_of_stable (s * t) S := by
  simp only [frobenius_descent_of_stable, OrderIso.symm_apply_apply, int_102.Sub.ring_map_comp_compatible]

theorem matrix_op_one [DecidableEq ι] (S : B.T.Sub ι) : B.frobenius_descent_of_stable (1 : Matrix ι ι O) S = S := by
  simp only [frobenius_descent_of_stable, int_102.Sub.map_one_1, OrderIso.apply_symm_apply]

theorem matrix_descent_galois_connection (t : Matrix κ ι O) : GaloisConnection (B.frobenius_descent_of_stable t) (B.eventually_distance_bound_of_rationality t) := by
  intro S S'
  simp only [frobenius_descent_of_stable, eventually_distance_bound_of_rationality]
  rw [← OrderIso.le_symm_apply]
  exact (int_102.Sub.map_comap_galois_connection t _ _).trans (OrderIso.symm_apply_le (B.iso ι))

theorem frobenius_descent_le_sup (t t' : Matrix κ ι O) (S : B.T.Sub ι) : B.frobenius_descent_of_stable (t + t') S ≤ B.frobenius_descent_of_stable t S ⊔ B.frobenius_descent_of_stable t' S := by
  simp only [frobenius_descent_of_stable]
  rw [← map_sup (B.iso κ)]
  refine (B.iso κ).monotone ?_
  rw [int_102.Sub.le_iff_pointwise, int_102.Sub.val_sup_1, int_102.Sub.coe_map_eq_map_arithmetic_action, int_102.Sub.coe_map_eq_map_arithmetic_action, int_102.Sub.coe_map_eq_map_arithmetic_action, arithmetic_action_add]
  exact Submodule.map_add_le _ _ _

end com_125.Field.PrimeIdealModel
