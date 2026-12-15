import P.HilbertGrowthAndCardBound_M55593

open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets int_102 int_102.Sub

namespace local_pairing_int_smul
variable (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem relative_value_map_bound (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (exists_det_difference_representation : A.B.disjoint_average_norm_dist_bounds ℓ (S ⊓ exi_108 (cast_int_matrix A.F t) (⊥ : A.M.Sub κ)) = A.B.disjoint_average_norm_dist_bounds ℓ S ⊓ exi_108 t ⊥)
    {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.exi_101 ℓ).T.rel ((A.B.disjoint_average_norm_dist_bounds ℓ S).map t) ((A.exi_101 ℓ).T.exists_uniform_valuation_bound_of_is_algebraic ϑ ((A.B.disjoint_average_norm_dist_bounds ℓ S).map t)) =
      ENNReal.ofReal (ϑ * Fin_101.eta_100 (S.map (cast_int_matrix A.F t))) := by
  have e := polynomial_matrix_compatibility.matrix_kernel_intersection_measure t (A.B.prime_congruence_1 ℓ S).1 (exists_det_difference_representation ▸ (A.B.prime_congruence_1 ℓ _).1) h
  rw [← exists_det_difference_representation, (A.B.prime_congruence_1 ℓ S).2, (A.B.prime_congruence_1 ℓ _).2, Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix A.F t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (Fin_101.subspace_measure_nonneg_1 _)) (mul_nonneg h (Fin_101.subspace_measure_nonneg_1 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e

end local_pairing_int_smul

theorem local_pairing_int_smul_of_prime (disjoint_average_norm_dist_bounds : matrix_map_submodule_inclusion) : local_pairing_int_smul := by
  intro A ℓ ι κ _ _ q t S hq
  classical
  have e : cast_int_matrix A.F (q • t) = (q : A.F) • cast_int_matrix A.F t := by
    ext
    simp [cast_int_matrix]
  have hC := (A.exi_101 ℓ).T.matrix_mem_1 t _ (A.B.prime_congruence_1 ℓ S).1.1
  have e' : (A.B.disjoint_average_norm_dist_bounds ℓ S).map (q • t) = (A.exi_101 ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ q) ((A.B.disjoint_average_norm_dist_bounds ℓ S).map t) := by
    rw [← A.B.exists_monic_annihilator_of_commute ℓ _ hC q hq, Sub.ring_map_comp_compatible, Matrix.smul_mul, Matrix.one_mul]
  rw [PrimeLocalModels.local_matrix_error, e, map_unit_smul (Int.cast_ne_zero.2 hq).isUnit,
    (A.exi_101 ℓ).T.rel_add (map_smul_le q t _) (disjoint_average_norm_dist_bounds A ℓ t S).2.2.2, e',
    local_pairing_int_smul.relative_value_map_bound A ℓ t S (disjoint_average_norm_dist_bounds A ℓ t S).2.2.1 (Nat.cast_nonneg _), PrimeLocalModels.local_matrix_error]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
