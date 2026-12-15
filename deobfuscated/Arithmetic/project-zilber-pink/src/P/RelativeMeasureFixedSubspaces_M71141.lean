module
public import P.NumberFieldScalarExtension_M03944
public import P.RelTriangle_M51352

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field.PrimeMatrix
open Ari_102

theorem relative_measure_fixed_subspaces {A : DenseRationalPlaceSystem} {ι : Type} [Fintype ι] [DecidableEq ι] (ℓ : Nat.Primes)
    {t : Matrix ι ι ℤ} (ht : (cast_int_matrix ℚ t).det ≠ 0) {X Y : A.M.Sub ι} (hXY : X ≤ Y)
    (hX : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t X = X) (hY : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t Y = Y) : A.local_matrix_error ℓ t X ≤ A.local_matrix_error ℓ t Y := by
  have hu : IsUnit (cast_int_matrix ℚ t).det := isUnit_iff_ne_zero.mpr ht
  have h1 : cast_int_matrix ℚ t * (cast_int_matrix ℚ t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have h2 : (cast_int_matrix ℚ t)⁻¹ * cast_int_matrix ℚ t = 1 := Matrix.nonsing_inv_mul _ hu
  have hX' : X.map (cast_int_matrix ℚ t) = X := hX
  have hY' : Y.map (cast_int_matrix ℚ t) = Y := hY
  have hc : X.exi_108 (cast_int_matrix ℚ t) = X := by
    have e : X.map (cast_int_matrix ℚ t) = X.exi_108 (cast_int_matrix ℚ t)⁻¹ := int_102.Sub.map_eq_comap_of_inverse_2 h1 h2 X
    calc X.exi_108 (cast_int_matrix ℚ t) = (X.exi_108 (cast_int_matrix ℚ t)⁻¹).exi_108 (cast_int_matrix ℚ t) := by rw [← e, hX']
      _ = X.exi_108 ((cast_int_matrix ℚ t)⁻¹ * cast_int_matrix ℚ t) := int_102.Sub.matrix_pullback_comp _ _ _
      _ = X := by rw [h2, int_102.Sub.comap_valuation_eq_one_iff_3]
  have hb : A.disjoint_average_norm_dist_bounds ℓ X = A.disjoint_average_norm_dist_bounds ℓ Y ⊓ (A.disjoint_average_norm_dist_bounds ℓ X).exi_108 t := by
    have h := A.local_lattice_map_eq_inf ℓ t Y X
    rwa [hc, inf_eq_right.mpr hXY] at h
  have hm : (A.disjoint_average_norm_dist_bounds ℓ X).map t = (A.disjoint_average_norm_dist_bounds ℓ Y).map t ⊓ A.disjoint_average_norm_dist_bounds ℓ X := by
    conv_lhs => rw [hb]
    exact int_102.Sub.map_inf_comap _ _ _
  unfold DenseRationalPlaceSystem.local_matrix_error
  rw [hX', hY', hm]
  calc (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ X) ((A.disjoint_average_norm_dist_bounds ℓ Y).map t ⊓ A.disjoint_average_norm_dist_bounds ℓ X)
      = (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ X) ((A.disjoint_average_norm_dist_bounds ℓ Y).map t) :=
        MatrixSubspaces_1.rel_eq_of_inf_eq _ (by rw [inf_comm _ (A.disjoint_average_norm_dist_bounds ℓ X), ← inf_assoc, inf_idem])
    _ ≤ (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ Y) ((A.disjoint_average_norm_dist_bounds ℓ Y).map t) :=
        MatrixSubspaces_1.rel_monotone_left _ ((A.disjoint_average_norm_dist_bounds ℓ).mono hXY) _

end com_125.Field.PrimeMatrix
