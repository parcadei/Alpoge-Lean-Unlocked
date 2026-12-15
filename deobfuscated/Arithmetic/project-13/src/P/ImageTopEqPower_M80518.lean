import P.CastIntMatrixMul_M33068

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace matrix_map_submodule_inclusion

variable (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem image_top_eq_power : A.B.disjoint_average_norm_dist_bounds ℓ (⊤ : A.M.Sub ι) = (A.exi_101 ℓ).T.o.pow ι :=
  polynomial_matrix_compatibility.principal_basis_unique (A.B.prime_congruence_1 ℓ ⊤).1 polynomial_matrix_compatibility.principal_part_basis_pow (A.B.prime_congruence_1 ℓ ⊤).1.2.1 (by
    rw [(A.B.prime_congruence_1 ℓ ⊤).2, polynomial_matrix_compatibility.rank_pow_eq_card, Fin_101.rank_top_eq_card, A.paired_integrals_eq_diagonal, mul_one])

theorem local_image_bot : A.B.disjoint_average_norm_dist_bounds ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (polynomial_matrix_compatibility.principal_basis_unique polynomial_matrix_compatibility.bot_basis_and_rank (A.B.prime_congruence_1 ℓ ⊥).1 bot_le
    (by rw [(A.B.prime_congruence_1 ℓ ⊥).2, polynomial_matrix_compatibility.minor_rank_bot, Fin_101.bottom_weight_eq_zero])).symm

theorem map_inf_int_matrix_ker (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.B.disjoint_average_norm_dist_bounds ℓ (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F t) (⊥ : A.M.Sub κ)) =
        A.B.disjoint_average_norm_dist_bounds ℓ S ⊓ int_102.Sub.exi_108 t ⊥ := by
  rw [A.B.local_lattice_map_eq_inf, local_image_bot]

omit [Fintype ι] [Fintype κ] in
theorem integer_matrix_to_field_cast_int_matrix (t : Matrix κ ι ℤ) : integer_matrix_to_field (cast_int_matrix (𝓞 A.F) t) = cast_int_matrix A.F t := by
  ext k i
  simp [integer_matrix_to_field, cast_int_matrix]

theorem map_average_bound_le (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.disjoint_average_norm_dist_bounds ℓ S).map t ≤ A.B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix A.F t)) :=
  calc (A.B.disjoint_average_norm_dist_bounds ℓ S).map t = A.B.op ℓ (cast_int_matrix (𝓞 A.F) t) (A.B.disjoint_average_norm_dist_bounds ℓ S) := (A.B.matrix_identity_at_prime ℓ t _).symm
    _ ≤ A.B.disjoint_average_norm_dist_bounds ℓ (S.map (integer_matrix_to_field (cast_int_matrix (𝓞 A.F) t))) := A.B.matrix_bound ℓ _ S
    _ = A.B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix A.F t)) := by rw [integer_matrix_to_field_cast_int_matrix]

end matrix_map_submodule_inclusion

theorem arithmetic_prime_property : matrix_map_submodule_inclusion := fun A ℓ _ _ _ _ t S =>
  ⟨matrix_map_submodule_inclusion.image_top_eq_power A ℓ, matrix_map_submodule_inclusion.local_image_bot A ℓ, matrix_map_submodule_inclusion.map_inf_int_matrix_ker A ℓ t S,
      matrix_map_submodule_inclusion.map_average_bound_le A ℓ t S⟩

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
