import P.HilbertGrowthAndCardBound_M55593

open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace has_prescribed_residue_degree
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem cast_int_matrix_mul (R : Type) [CommRing R] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    cast_int_matrix R (s * t) = cast_int_matrix R s * cast_int_matrix R t :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem inf_matrix_kernel_composition (A : MaskedCoefficientBounds) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (s * t)) (⊥ : A.M.Sub μ)).map (cast_int_matrix A.F t) =
      S.map (cast_int_matrix A.F t) ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F s) ⊥ := by
  rw [cast_int_matrix_mul, ← int_102.Sub.matrix_pullback_comp, int_102.Sub.map_inf_comap]

end has_prescribed_residue_degree

open has_prescribed_residue_degree in
theorem prescribed_residue_degree_of_prime_condition (disjoint_average_norm_dist_bounds : matrix_map_submodule_inclusion) : has_prescribed_residue_degree := by
  intro A ℓ ι κ μ _ _ _ s t S
  have hXY := (disjoint_average_norm_dist_bounds A ℓ t S).2.2.2
  have hK : A.B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix A.F t)) ⊓ int_102.Sub.exi_108 s ⊥ ⊓ (A.B.disjoint_average_norm_dist_bounds ℓ S).map t =
      (A.B.disjoint_average_norm_dist_bounds ℓ S ⊓ int_102.Sub.exi_108 (s * t) ⊥).map t := by
    rw [← int_102.Sub.matrix_pullback_comp, int_102.Sub.map_inf_comap, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.B.local_matrix_error ℓ (s * t) S = A.B.local_matrix_error ℓ s (S.map (cast_int_matrix A.F t)) +
      (A.B.pl ℓ).T.rel ((A.B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix A.F t))).map s) (((A.B.disjoint_average_norm_dist_bounds ℓ S).map t).map s) := by
    rw [PrimeLocalModels.local_matrix_error, cast_int_matrix_mul, ← int_102.Sub.ring_map_comp_compatible, ← int_102.Sub.ring_map_comp_compatible]
    exact (A.B.pl ℓ).T.rel_add (int_102.Sub.map_monomial_1 s hXY) (disjoint_average_norm_dist_bounds A ℓ s (S.map (cast_int_matrix A.F t))).2.2.2
  have h₂ := (A.B.pl ℓ).T.rel_eq_map_add_kernel s hXY
  rw [← (A.B.pl ℓ).T.rel_inf_right (_ ⊓ _), hK] at h₂
  have h₃ : A.B.local_matrix_error ℓ t (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (s * t)) (⊥ : A.M.Sub μ)) =
      (A.B.pl ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix A.F t)) ⊓ int_102.Sub.exi_108 s ⊥)
        ((A.B.disjoint_average_norm_dist_bounds ℓ S ⊓ int_102.Sub.exi_108 (s * t) ⊥).map t) := by
    rw [PrimeLocalModels.local_matrix_error, inf_matrix_kernel_composition, (disjoint_average_norm_dist_bounds A ℓ s (S.map (cast_int_matrix A.F t))).2.2.1, (disjoint_average_norm_dist_bounds A ℓ (s * t) S).2.2.1]
  rw [h₁, h₃, add_assoc, ← h₂]
  rfl

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
