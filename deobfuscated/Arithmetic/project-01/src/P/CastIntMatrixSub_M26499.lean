import P.HilbertGrowthAndCardBound_M55593

open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace is_inert_prime

theorem cast_int_matrix_sub (R : Type) [CommRing R] {ι κ : Type} (t t' : Matrix κ ι ℤ) :
    cast_int_matrix R (t - t') = cast_int_matrix R t - cast_int_matrix R t' :=
  Matrix.map_sub _ Int.cast_sub _ _

theorem disjoint_average_of_kernel_condition (disjoint_average_norm_dist_bounds : matrix_map_submodule_inclusion) (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    {t t' : Matrix κ ι ℤ} {S : A.M.Sub ι}
    (h : S ≤ int_102.Sub.exi_108 (cast_int_matrix A.F t - cast_int_matrix A.F t') (⊥ : A.M.Sub κ)) :
    A.B.disjoint_average_norm_dist_bounds ℓ S ≤ int_102.Sub.exi_108 (t - t') ⊥ := by
  rw [← cast_int_matrix_sub] at h
  have exists_det_difference_representation := (disjoint_average_norm_dist_bounds A ℓ (t - t') S).2.2.1
  rw [inf_eq_left.2 h] at exists_det_difference_representation
  rw [exists_det_difference_representation]
  exact inf_le_right

end is_inert_prime

theorem inert_prime_of_arithmetic_condition (disjoint_average_norm_dist_bounds : matrix_map_submodule_inclusion) : is_inert_prime := by
  intro A ℓ ι κ _ _ t t' S h
  rw [PrimeLocalModels.local_matrix_error, PrimeLocalModels.local_matrix_error, has_hilbert_growth.submodule_map_congr h,
    has_hilbert_growth.submodule_map_congr (is_inert_prime.disjoint_average_of_kernel_condition disjoint_average_norm_dist_bounds A ℓ h)]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
