module

public import P.MemProductFiltrationIff_M15783
public import P.TransformSubmoduleBot_M50951
import P.ExistsMarkedCurveFamily_M13905

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone
namespace weighted_atlas_transform
namespace PolynomialMatrix_10
open int_102 int_102.Sub
variable {K : Type} [Field K] {M N : Fin_101.{0} K} {k k' : ℕ}

theorem model_bound_of_reindex {D : Data_1 M k} {D' : Data_1 M k'} {e : Fin k ↪ Fin k'} {q : Fin k → ℤ}
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).represents_ultralimit_scalar_action (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (hR : ∀ v, (D'.R (e v) : ℤ) = D.R v + q v)
    (hlo_118 : ∀ w ∉ Set.range e, D'.R w = 0) (n : ℕ) : D'.map_111 n = D.map_111 n := by
  have node : ∀ v, valuation_bound_of_derivation_stability (D'.g (e v)) (scaled_pair_sum D' (e v)) n = valuation_bound_of_derivation_stability (D.g v) (scaled_pair_sum D v) n := fun v => by
    obtain ⟨c, hc⟩ := hg v
    have cast : (D'.R (e v) : ℝ) = D.R v + q v := by exact_mod_cast hR v
    have steps : scaled_pair_sum D' (e v) = scaled_pair_sum D v := funext fun j => by
      rw [scaled_pair_sum, scaled_pair_sum, hz, Mri_100.shift_step, cast, sub_right_comm, add_sub_cancel_right]
    rw [steps, derivation_bound_congr (D.det v) (D'.det _) hc (monotone_scaled_pair_sum D v)]
  have free : ∀ w ∉ Set.range e, valuation_bound_of_derivation_stability (D'.g w) (scaled_pair_sum D' w) n = ⊤ := fun w hw =>
    valuation_bound_top_1 (D'.det w) (fun j => by rw [scaled_pair_sum, h0 w hw, hlo_118 w hw]; exact Mri_100.const_step_eq_top (by simp)) n
  refine le_antisymm (le_iInf fun v => iInf_le_of_le (e v) (node v).le) (le_iInf fun w => ?_)
  by_cases hw : w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    exact iInf_le_of_le v (node v).ge
  · exact le_top.trans (free w hw).ge

theorem filtration_map_symmetric_power {D D' : Data_1 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (n : ℕ) : D'.map_111 n = (D.map_111 n).map (symmetric_power_matrix (γ : Matrix (Fin 2) (Fin 2) K) n) := by
  rw [MatrixPolynomials.symmetric_power_inverse_action, Data_1.map_111, Data_1.map_111, Fin_101.comap_finite_infimum]
  refine iInf_congr fun v => ?_
  rw [← MatrixPolynomials.symmetric_power_inverse_action, Sub.ring_map_comp_compatible, hg, hz, hR, symmetric_power_matrix_mul]

theorem product_bound_of_measure_preserving {φ : M.toint_102.Hom N.toint_102} (hφ : Fin_101.is_measure_preserving φ) {D : Data_1 M k} {D' : Data_1 N k} (hg : D'.g = D.g)
    (hz : ∀ v a, (D'.z v).step a = φ.app Unit ((D.z v).step a)) (hR : D'.R = D.R) (e e' : ℕ) :
    D'.map_product_le_add_degree_1 e e' = φ.app _ (D.map_product_le_add_degree_1 e e') := by
  have recursive_weight_bound : ∀ n, D'.map_111 n = φ.app _ (D.map_111 n) := fun n => by
    rw [Data_1.map_111, Data_1.map_111, hφ.map_indexed_infimum]
    refine iInf_congr fun v => ?_
    rw [φ.map_polynomial_action, hg, hR, deriv_eq_sum_of_weighted_sum, deriv_eq_sum_of_weighted_sum, hφ.map_indexed_infimum]
    exact congrArg _ (iInf_congr fun j => by rw [hz]; exact (φ.matrix_identity_2 _ _).symm)
  have h_loc_2634 : ∀ n n', D'.map_product_le_add_degree n n' = φ.app _ (D.map_product_le_add_degree n n') := fun n n' => by
    rw [Data_1.map_product_le_add_degree, Data_1.map_product_le_add_degree, hφ.app_finite_sup]
    exact iSup_congr fun i => by rw [φ.map_polynomial_action, recursive_weight_bound]
  have range : D'.arithmetic_compatibility_of_three_comparisons = D.arithmetic_compatibility_of_three_comparisons := by rw [Data_1.arithmetic_compatibility_of_three_comparisons, hR, Data_1.arithmetic_compatibility_of_three_comparisons]
  have composite_factor_eq_mul : D'.composite_factor_eq_mul = D.composite_factor_eq_mul := by rw [Data_1.composite_factor_eq_mul, hg, hR, Data_1.composite_factor_eq_mul]
  rw [Data_1.map_product_le_add_degree_1, Data_1.map_product_le_add_degree_1, φ.matrix_identity_2, ← h_loc_2634, range, composite_factor_eq_mul]

theorem transform_product_filtration_le {f : M.toint_102.admissible_endomorphisms} {D D' : Data_1 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).transform_submodule f ≤ (D'.z v).step a) (n : ℕ) : (D.map_111 n).transform_submodule f ≤ D'.map_111 n := by
  refine transform_submodule_le_iff.2 fun x hx => mem_product_filtration_iff.2 fun v => ?_
  obtain ⟨y, hy, rfl⟩ := mem_product_filtration_iff.1 hx v
  refine ⟨fun j => f.1 (y j), (mem_coordinate_product_iff _ _).2 fun j => ?_, by rw [hg, arithmetic_action_map]⟩
  rw [scaled_pair_sum, hR]
  exact hz v _ ⟨_, (mem_coordinate_product_iff _ _).1 hy j, rfl⟩

def transform_model (f : M.toint_102.admissible_endomorphisms) (𝔟 : SaturatedSiegelFamilyData M) : SaturatedSiegelFamilyData M :=
  ⟨fun e => (𝔟.b e).transform_submodule_2 f, fun α β e h => Sub.ext fun x => by
    rw [mem_matrix_preimage_iff, mem_transform_iff, mem_transform_iff, ← 𝔟.sat α β e h, mem_matrix_preimage_iff, arithmetic_action_map]⟩

theorem transform_exceptional_fiber_le {f : M.toint_102.admissible_endomorphisms} {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (h : ∀ e, (𝔟.b e).transform_submodule f ≤ h_loc_9128.b e) (p : K × K) :
    (𝔟.exi_113 p).transform_submodule f ≤ h_loc_9128.exi_113 p := by
  rw [SaturatedSiegelFamilyData.exi_113, Fin_101.transform_i_sup]
  exact iSup_mono fun e => (transform_submodule_map f _ _).trans_le (Sub.map_monomial_1 _ (h e))

theorem transform_le_iff_le_inverse (γ : GL (Fin 2) K) {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} : 𝔟.exists_polynomial_mobius_transform γ ≤ h_loc_9128 ↔ 𝔟 ≤ h_loc_9128.exists_polynomial_mobius_transform γ⁻¹ :=
  forall_congr' fun e => map_le_iff_le_comap_2.trans (by
    change _ ↔ _ ≤ (h_loc_9128.b e).map _
    rw [MatrixPolynomials.symmetric_power_inverse_action, inv_inv])

variable [Infinite K]

theorem step_add_period {D : Data_1 M k} {D' : Data_1 M k'} {q : ℤ} (hG : ∀ n, D'.map_111 n = D.map_111 n)
    (hR : (D'.arithmetic_compatibility_of_three_comparisons : ℤ) = D.arithmetic_compatibility_of_three_comparisons + q) (a : ℝ) : D'.exi_107.step (a + q) = D.exi_107.step a := by
  have idx : D'.exists_common_coordinate_indexing (a + q) = D.exists_common_coordinate_indexing a := by
    rw [Data_1.exists_common_coordinate_indexing, Data_1.exists_common_coordinate_indexing, hR, Int.ceil_add_intCast, add_sub_add_right_eq_sub]
  change D'.model_at_level (D'.exists_common_coordinate_indexing (a + q)) = D.model_at_level (D.exists_common_coordinate_indexing a)
  rw [idx, model_at_level_congr (hG _)]

theorem model_at_level_transform {D D' : Data_1 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (e : ℕ) : D'.model_at_level e = (D.model_at_level e).exists_polynomial_mobius_transform γ := by
  refine eq_of_forall_ge_iff fun 𝔟 => ?_
  rw [transform_le_iff_le_inverse, model_at_level_le_iff, model_at_level_le_iff, filtration_map_symmetric_power γ hg hz hR, map_le_iff_le_comap_2]
  change _ ↔ _ ≤ (𝔟.b e).map _
  rw [MatrixPolynomials.symmetric_power_inverse_action, inv_inv]

theorem transform_add_degree_le {f : M.toint_102.admissible_endomorphisms} {D D' : Data_1 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).transform_submodule f ≤ (D'.z v).step a) (e e' : ℕ) :
    (D.map_product_le_add_degree_1 e e').transform_submodule f ≤ D'.map_product_le_add_degree_1 e e' :=
  (transform_submodule_galois_connection f).l_le (D.model_at_level_le (𝔟 := transform_model f (D'.model_at_level e))
    ((transform_submodule_galois_connection f).le_u ((transform_product_filtration_le hg hR hz e).trans (D'.degree_piece_le_of_le le_rfl))) e')

theorem map_step_le_step {f : M.toint_102.admissible_endomorphisms} {D D' : Data_1 M k} (hg : D'.g = D.g)
    (hz : ∀ v a, ((D.z v).step a).transform_submodule f ≤ (D'.z v).step a) (a : ℝ) (e : ℕ) :
    ((D.exi_107.step a).b e).transform_submodule f ≤ (D'.exi_107.step a).b e := by
  obtain ⟨R, h, h'⟩ := exists_common_filtration_bound D D'
  rw [← replace_filtration_step_eq D R h, ← replace_filtration_step_eq D' R h']
  exact transform_add_degree_le (D := replace_filtration_bounds D R h) (D' := replace_filtration_bounds D' R h') hg rfl hz _ e

end PolynomialMatrix_10
end weighted_atlas_transform
end Ari_102
