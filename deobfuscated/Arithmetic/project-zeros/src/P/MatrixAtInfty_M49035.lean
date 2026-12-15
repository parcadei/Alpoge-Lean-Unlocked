module
public import P.ExistsAlgClosedValuationExtension_M10891

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102

theorem map_symmetric_power_adjugate {O K : Type} [CommRing O] [Field K] (φ : O →+* K) {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) (q e : ℕ) :
    weighted_atlas_transform.induced_rectangular_matrix (g.map φ) q e = (weighted_atlas_transform.trunc O q e * weighted_atlas_transform.symmetric_power_matrix g.adjugate e).map φ := by
  have hinv : (weighted_atlas_transform.symmetric_power_matrix (g.map φ) e)⁻¹ = (weighted_atlas_transform.symmetric_power_matrix g.adjugate e).map φ := by
    apply Matrix.inv_eq_right_inv
    rw [← weighted_atlas_transform.map_symmetric_power_matrix, ← Matrix.map_mul, ← weighted_atlas_transform.symmetric_power_matrix_mul, Matrix.adjugate_mul, hg, one_smul,
      weighted_atlas_transform.symmetric_power_matrix_one, Matrix.map_one φ φ.map_zero φ.map_one]
  unfold weighted_atlas_transform.induced_rectangular_matrix
  rw [hinv, Matrix.map_mul]
  congr 1
  ext i j
  simp [weighted_atlas_transform.trunc, apply_ite φ]

theorem induced_matrix_det_one {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) (q e : ℕ) :
    weighted_atlas_transform.induced_rectangular_matrix (toF (𝔽 := 𝔽) g) q e = toF (weighted_atlas_transform.trunc O q e * weighted_atlas_transform.symmetric_power_matrix g.adjugate e) := map_symmetric_power_adjugate (algebraMap O 𝔽) hg q e

theorem projective_point_matrix_map {O K : Type} [CommRing O] [Field K] (φ : O →+* K) (u : O) :
    (!![1, -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map φ = weighted_atlas_transform.projective_point_matrix ((φ u : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weighted_atlas_transform.projective_point_matrix, OnePoint.elim_some]

theorem matrix_at_infty {K : Type} [Field K] :
    weighted_atlas_transform.projective_point_matrix (OnePoint.infty : OnePoint K) = (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weighted_atlas_transform.projective_point_matrix, OnePoint.elim_infty]

end com_125.Field
