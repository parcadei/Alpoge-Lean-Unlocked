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
  product_measure_eq_sum Function.bijective_id Λ

theorem induced_matrix_bound (Λ : ∀ v, M.Sub (Fin (q v))) (e : ℕ) :
    (sigma_submodule q Λ).exi_108 (confluent_evaluation_matrix g q e) = ⨅ v, (Λ v).exi_108 (induced_rectangular_matrix (g v) (q v) e) :=
  ext_apply_of_mem fun _ => (mem_matrix_preimage_iff.trans (mem_coordinate_pullback_iff _)).trans (Iff.symm mem_iinf_iff)

variable {g} (hg : ∀ v, (g v).det ≠ 0)
include hg

theorem glued_residue_degree_le (e : ℕ) : (𝔟.b e).map (confluent_evaluation_matrix g q e) ≤ sigma_submodule q fun v => 𝔟.exists_glued_residue_data (g v) (q v) :=
  map_le_assemble_subobjects _ fun v => (map_induced_rectangular_matrix (hg v) (q v) _).trans_le
    (le_iSup (fun e => ((𝔟.b e).exi_108 (symmetric_power_matrix (g v) e)).map (trunc K (q v) e)) e)

theorem row_polynomial_product_comap_compatibility : PolynomialComapCompatibility 𝔟.b (∏ v, matrix_row_polynomial (g v) 0 ^ q v) (∑ v, q v) :=
  PolynomialComapCompatibility.witt_filtration_finset_prod _ fun v => (PolynomialComapCompatibility.polynomial_expression_bound_map_of_monomials 𝔟.sat fun h => hg v <| by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁]).pow (q v)

theorem product_ne_zero : ∏ v, matrix_row_polynomial (g v) 0 ^ q v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h => hg v <| by
    have h₀ := congrArg (coeff · 1) h
    have h₁ := congrArg (coeff · 0) h
    simp only [matrix_row_polynomial, coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at h₀ h₁
    simp_all [Matrix.det_fin_two]

variable (exists_uniform_weight_relation : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0)
include exists_uniform_weight_relation

theorem eventually_bounded_ratio_of_matrix_family (e : ℕ) (T : M.Sub (Σ v, Fin (q v))) :
    eta_100 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ T.exi_108 (confluent_evaluation_matrix g q _)) - eta_100 (𝔟.b e) =
      eta_100 (M := M) ((𝔟.b (e + ∑ v, q v)).map (confluent_evaluation_matrix g q _) ⊓ T) := by
  have h_exists_135 := row_polynomial_product_comap_compatibility 𝔟 q hg
  have exists_det_difference_representation : exi_108 (confluent_evaluation_matrix g q (e + ∑ v, q v)) (⊥ : M.Sub _) = _ := (distinct_transform_block_matrix g hg exists_uniform_weight_relation q e).2
  have htop : (T.exi_108 (confluent_evaluation_matrix g q (e + ∑ v, q v))).exi_108 (rectangular_polynomial_matrix (∏ v, matrix_row_polynomial (g v) 0 ^ q v) e _) = ⊤ :=
    top_unique (map_le_iff_le_comap_2.1 (exists_det_difference_representation.ge.trans (monotone_setoid_comap _ bot_le)))
  rw [ratio_multiplier_invariant (polynomial_matrix_map_bound (product_ne_zero q hg) e _ h_exists_135.deg) exists_det_difference_representation, map_inf_comap, comap_inf_1, htop,
    inf_top_eq, h_exists_135.comap_eq e _ rfl, add_sub_cancel_right]

theorem tendsto_finite_rank_measure_1 (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => eta_100 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).exi_108 (induced_rectangular_matrix (g v) (q v) _)) -
      eta_100 (𝔟.b e)) atTop (𝓝 (∑ v, eta_100 (M := M) (𝔟.exists_glued_residue_data (g v) (q v) ⊓ Λ v))) := by
  set T := sigma_submodule q fun v => 𝔟.exists_glued_residue_data (g v) (q v) with hT
  set I : ℕ → M.Sub (Σ v, Fin (q v)) := fun e => (𝔟.b (e + ∑ v, q v)).map (confluent_evaluation_matrix g q _) with hI
  have hle : ∀ e, I e ≤ T := fun e => glued_residue_degree_le 𝔟 q hg _
  have hlim : Tendsto (fun e => eta_100 (I e)) atTop (𝓝 (eta_100 T)) := by
    have h := tendsto_matrix_multiplier 𝔟 (∑ v, q v)
    simp only [hT, rank_direct_sum, rank_glued_eq_mul _ (hg _), ← Finset.sum_mul, ← Nat.cast_sum]
    refine h.congr fun e => ?_
    simpa using eventually_bounded_ratio_of_matrix_family 𝔟 q hg exists_uniform_weight_relation e ⊤
  simp only [← induced_matrix_bound, eventually_bounded_ratio_of_matrix_family 𝔟 q hg exists_uniform_weight_relation]
  rw [← rank_direct_sum, show (sigma_submodule q fun v => 𝔟.exists_glued_residue_data (g v) (q v) ⊓ Λ v) = T ⊓ sigma_submodule q Λ from
    (assemble_inf _ _ _).symm]
  have hei_109 : Tendsto (fun e => eta_100 (M := M) (T ⊓ sigma_submodule q Λ) - (eta_100 T - eta_100 (I e))) atTop
      (𝓝 (eta_100 (M := M) (T ⊓ sigma_submodule q Λ))) := by
    simpa using (hlim.const_sub (eta_100 T)).const_sub (eta_100 (M := M) (T ⊓ sigma_submodule q Λ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hei_109 tendsto_const_nhds (fun e => ?_) fun e =>
    ratio_multiplier_mono (inf_le_inf_right _ (hle e))
  have h := Con_101.inf_val_sub_le (L := M.Sub _) (sigma_submodule q Λ) (hle e)
  rw [inf_comm _ T, inf_comm _ (I e)] at h
  exact sub_le_comm.1 h

end PolynomialMatrixAction
end weighted_atlas_transform
end Ari_102
