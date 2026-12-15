module

public import P.WeightedLatticeFiltration_M87319
public import P.SymmetricPowerSubspaceMap_M18564

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone PrimeLocalAnalysis

theorem comap_unimodular_submodule_succ {A : DenseRationalPlaceSystem} {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (v : Fin k) (a : ℤ) (e : ℕ) :
    int_102.Sub.exi_108 (weighted_atlas_transform.linear_form_mul_matrix (E.g v 0 0) (E.g v 0 1) e) (unimodular_coordinate_submodule E v (a + 1) (e + 1)) = unimodular_coordinate_submodule E v a e := by
  have hg := E.det v
  have hu : E.g v * (E.g v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg)
  have h_loc_19828 : E.g v 0 0 * (E.g v)⁻¹ 0 0 + E.g v 0 1 * (E.g v)⁻¹ 1 0 = 1 := by
    have := congrFun (congrFun hu 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hei_103 : E.g v 0 0 * (E.g v)⁻¹ 0 1 + E.g v 0 1 * (E.g v)⁻¹ 1 1 = 0 := by
    have := congrFun (congrFun hu 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  show int_102.Sub.exi_108 _ (int_102.Sub.map (weighted_atlas_transform.symmetric_power_matrix (E.g v) (e + 1)) (scalar_orbit_submodule (E.z v) (a + 1) (e + 1))) =
    int_102.Sub.map (weighted_atlas_transform.symmetric_power_matrix (E.g v) e) (scalar_orbit_submodule (E.z v) a e)
  rw [symmetric_power_subspace_map hg, h_loc_19828, hei_103, map_scalar_orbit_shift]

theorem map_coordinate_submodule_succ {A : DenseRationalPlaceSystem} {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (v : Fin k) (a : ℤ) (e : ℕ) {α β : ℚ}
    (h : α * E.g v 0 1 ≠ β * E.g v 0 0) :
    int_102.Sub.exi_108 (weighted_atlas_transform.linear_form_mul_matrix α β e) (unimodular_coordinate_submodule E v a (e + 1)) = unimodular_coordinate_submodule E v a e := by
  have hg := E.det v
  have hb : α * (E.g v)⁻¹ 0 1 + β * (E.g v)⁻¹ 1 1 ≠ 0 := by
    have e1 : (E.g v)⁻¹ 0 1 = (E.g v).det⁻¹ * -E.g v 0 1 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    have e2 : (E.g v)⁻¹ 1 1 = (E.g v).det⁻¹ * E.g v 0 0 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    rw [e1, e2]
    have spe_100 : α * ((E.g v).det⁻¹ * -E.g v 0 1) + β * ((E.g v).det⁻¹ * E.g v 0 0) =
        (E.g v).det⁻¹ * (β * E.g v 0 0 - α * E.g v 0 1) := by ring
    rw [spe_100]
    exact mul_ne_zero (inv_ne_zero hg) (sub_ne_zero.mpr (Ne.symm h))
  show int_102.Sub.exi_108 _ (int_102.Sub.map (weighted_atlas_transform.symmetric_power_matrix (E.g v) (e + 1)) (scalar_orbit_submodule (E.z v) a (e + 1))) =
    int_102.Sub.map (weighted_atlas_transform.symmetric_power_matrix (E.g v) e) (scalar_orbit_submodule (E.z v) a e)
  rw [symmetric_power_subspace_map hg, map_scalar_orbit_succ _ _ _ _ hb]

theorem map_unimodular_submodule_le_succ {A : DenseRationalPlaceSystem} {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (v : Fin k) (a : ℤ) (e : ℕ) (α β : ℚ) :
    int_102.Sub.map (weighted_atlas_transform.linear_form_mul_matrix α β e) (unimodular_coordinate_submodule E v a e) ≤ unimodular_coordinate_submodule E v a (e + 1) := by
  have hg := E.det v
  rw [int_102.Sub.map_le_iff_le_comap_2]
  show int_102.Sub.map (weighted_atlas_transform.symmetric_power_matrix (E.g v) e) (scalar_orbit_submodule (E.z v) a e) ≤
    int_102.Sub.exi_108 _ (int_102.Sub.map (weighted_atlas_transform.symmetric_power_matrix (E.g v) (e + 1)) (scalar_orbit_submodule (E.z v) a (e + 1)))
  rw [symmetric_power_subspace_map hg]
  exact int_102.Sub.map_monomial_1 _ (linear_form_matrix_preserves_orbit _ _ _ _ _)

end com_125
