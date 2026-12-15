module
public import P.ExistsChartForParameterFiber_M49694
import P.ValLeVal_M50206

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace Ari_102
namespace weighted_atlas_transform
namespace PolynomialMatrixAction
open int_102.Sub Fin_101
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : Fin_101.{0} K} (𝔟 : SaturatedSiegelFamilyData M)
  {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (q : Fin k → ℕ)

def confluent_evaluation_matrix (e : ℕ) : Matrix (Σ v, Fin (q v)) (Fin e) K := fun i j => induced_rectangular_matrix (g i.1) (q i.1) e i.2 j

abbrev sigma_submodule (Λ : ∀ v, M.Sub (Fin (q v))) : M.Sub (Σ v, Fin (q v)) := assemble_subobjects (fun v => Sigma.mk v) Λ

theorem rank_direct_sum (Λ : ∀ v, M.Sub (Fin (q v))) : eta_100 (sigma_submodule q Λ) = ∑ v, eta_100 (Λ v) :=
  product_measure_eq_sum (f := fun v => Sigma.mk v) ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩ Λ

theorem induced_matrix_bound (Λ : ∀ v, M.Sub (Fin (q v))) (e : ℕ) :
    (sigma_submodule q Λ).exi_108 (confluent_evaluation_matrix g q e) = ⨅ v, (Λ v).exi_108 (induced_rectangular_matrix (g v) (q v) e) := by
  rw [sigma_submodule, assemble_subobjects, Fin_101.comap_finite_infimum]
  refine iInf_congr fun v => ?_
  rw [int_102.Sub.matrix_pullback_comp]
  congr 1
  ext i j
  simp [complexity_select_option, confluent_evaluation_matrix, Matrix.mul_apply]

variable {g} (hg : ∀ v, (g v).det ≠ 0)
include hg

theorem glued_residue_degree_le (e : ℕ) : (𝔟.b e).map (confluent_evaluation_matrix g q e) ≤ sigma_submodule q fun v => 𝔟.exists_glued_residue_data (g v) (q v) := by
  refine map_le_assemble_subobjects _ fun v => ?_
  change (𝔟.b e).map (induced_rectangular_matrix (g v) (q v) e) ≤ _
  rw [map_induced_rectangular_matrix (hg v)]
  exact le_iSup (fun e => ((𝔟.b e).exi_108 (symmetric_power_matrix (g v) e)).map (trunc K (q v) e)) e

private theorem reindexed_difference_ne_zero (v : Fin k) : (g v 0 0, g v 0 1) ≠ 0 :=
  fun h => hg v (by simp_all [Prod.ext_iff, Matrix.det_fin_two])

theorem row_polynomial_product_comap_compatibility : PolynomialComapCompatibility 𝔟.b (∏ v, matrix_row_polynomial (g v) 0 ^ q v) (∑ v, q v) :=
  PolynomialComapCompatibility.witt_filtration_finset_prod _ fun v => PolynomialComapCompatibility.pow (PolynomialComapCompatibility.polynomial_expression_bound_map_of_monomials 𝔟.sat (reindexed_difference_ne_zero hg v)) (q v)

theorem product_ne_zero : ∏ v, matrix_row_polynomial (g v) 0 ^ q v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h => reindexed_difference_ne_zero hg v <| by
    simpa [matrix_row_polynomial, Prod.ext_iff] using And.intro (congrArg (coeff · 1) h) (congrArg (coeff · 0) h)

variable (exists_uniform_weight_relation : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0)
include exists_uniform_weight_relation

theorem eventually_bounded_ratio_of_matrix_family (e : ℕ) (T : M.Sub (Σ v, Fin (q v))) :
    eta_100 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ T.exi_108 (confluent_evaluation_matrix g q _)) - eta_100 (𝔟.b e) =
      eta_100 (M := M) ((𝔟.b (e + ∑ v, q v)).map (confluent_evaluation_matrix g q _) ⊓ T) := by
  have hP := row_polynomial_product_comap_compatibility 𝔟 q hg
  have exists_det_difference_representation : int_102.Sub.exi_108 (M := M.toint_102) (confluent_evaluation_matrix g q (e + ∑ v, q v)) ⊥ =
      int_102.Sub.map (rectangular_polynomial_matrix (∏ v, matrix_row_polynomial (g v) 0 ^ q v) e _) ⊤ := (distinct_transform_block_matrix g hg exists_uniform_weight_relation q e).2
  have hlen := ratio_multiplier_invariant (polynomial_matrix_map_bound (product_ne_zero q hg) e _ hP.deg) exists_det_difference_representation
    (𝔟.b (e + ∑ v, q v) ⊓ T.exi_108 (confluent_evaluation_matrix g q _))
  have htop : (T.exi_108 (confluent_evaluation_matrix g q (e + ∑ v, q v))).exi_108 (rectangular_polynomial_matrix (∏ v, matrix_row_polynomial (g v) 0 ^ q v) e _) = ⊤ :=
    top_unique (int_102.Sub.map_le_iff_le_comap_2.1 (exists_det_difference_representation ▸ int_102.Sub.monotone_setoid_comap _ bot_le))
  rw [int_102.Sub.map_inf_comap, int_102.Sub.comap_inf_1, htop, inf_top_eq, hP.comap_eq e _ rfl] at hlen
  linarith

theorem tendsto_finite_rank_measure_1 (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => eta_100 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).exi_108 (induced_rectangular_matrix (g v) (q v) _)) -
      eta_100 (𝔟.b e)) atTop (𝓝 (∑ v, eta_100 (M := M) (𝔟.exists_glued_residue_data (g v) (q v) ⊓ Λ v))) := by
  set S := sigma_submodule q fun v => 𝔟.exists_glued_residue_data (g v) (q v)
  set A := fun e => (𝔟.b (e + ∑ v, q v)).map (confluent_evaluation_matrix g q _)
  have hA : ∀ e, eta_100 (A e) = eta_100 (𝔟.b (e + ∑ v, q v)) - eta_100 (𝔟.b e) := fun e => by
    simpa [A] using (eventually_bounded_ratio_of_matrix_family 𝔟 q hg exists_uniform_weight_relation e ⊤).symm
  have hS : eta_100 S = ((∑ v, q v : ℕ) : ℝ) * 𝔟.exi_111 := by simp [S, rank_direct_sum, rank_glued_eq_mul 𝔟 (hg _), Finset.sum_mul]
  have h1 : Tendsto (fun e => eta_100 S - eta_100 (A e)) atTop (𝓝 0) := by
    simp_rw [hA, hS, ← sub_self (((∑ v, q v : ℕ) : ℝ) * 𝔟.exi_111)]
    exact tendsto_const_nhds.sub (tendsto_matrix_multiplier 𝔟 _)
  have hlim : ∑ v, eta_100 (M := M) (𝔟.exists_glued_residue_data (g v) (q v) ⊓ Λ v) = eta_100 (S ⊓ sigma_submodule q Λ) := by
    rw [← rank_direct_sum]
    exact (congrArg eta_100 (assemble_inf _ _ _)).symm
  simp_rw [← induced_matrix_bound, eventually_bounded_ratio_of_matrix_family 𝔟 q hg exists_uniform_weight_relation, hlim]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun e => eta_100 (S ⊓ sigma_submodule q Λ) - (eta_100 S - eta_100 (A e)))
    (by simpa using tendsto_const_nhds.sub h1) tendsto_const_nhds (fun e => ?_) (fun e => ?_)
  · have : eta_100 (S ⊓ sigma_submodule q Λ) - eta_100 (A e ⊓ sigma_submodule q Λ) ≤ eta_100 S - eta_100 (A e) := by
      simpa only [Fin_101.val_eq_ratio_multiplier, inf_comm (sigma_submodule q Λ)] using
        Con_101.inf_val_sub_le (sigma_submodule q Λ) (glued_residue_degree_le 𝔟 q hg (e + ∑ v, q v))
    linarith
  · exact subspace_measure_strict_mono.monotone (inf_le_inf_right _ (glued_residue_degree_le 𝔟 q hg (e + ∑ v, q v)))

end PolynomialMatrixAction
end weighted_atlas_transform
end Ari_102
