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

private theorem transform_submodule_le {f : M.toint_102.admissible_endomorphisms} {J : Type} [Fintype J] {A B : J → M.Sub Unit}
    (h : ∀ j, (A j).transform_submodule f ≤ B j) : (deriv_eq_sum_of_weighted_sum A).transform_submodule f ≤ deriv_eq_sum_of_weighted_sum B :=
  transform_submodule_le_iff.2 fun x hx =>
    (mem_coordinate_product_iff _ _).2 fun j => transform_submodule_le_iff.1 (h j) (fun _ => x j) ((mem_coordinate_product_iff _ _).1 hx j)

private theorem map_weighted_derivative_sum {φ : M.toint_102.Hom N.toint_102} (hφ : Fin_101.is_measure_preserving φ) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (deriv_eq_sum_of_weighted_sum A) = deriv_eq_sum_of_weighted_sum fun j => φ.app Unit (A j) := by
  unfold deriv_eq_sum_of_weighted_sum; rw [hφ.map_indexed_infimum]; exact iInf_congr fun j => φ.matrix_identity_2 _ _

theorem model_bound_of_reindex {D : Data_1 M k} {D' : Data_1 M k'} {e : Fin k ↪ Fin k'} {q : Fin k → ℤ}
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).represents_ultralimit_scalar_action (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (hR : ∀ v, (D'.R (e v) : ℤ) = D.R v + q v)
    (hlo_118 : ∀ w ∉ Set.range e, D'.R w = 0) (n : ℕ) : D'.map_111 n = D.map_111 n := by
  have wed_100 : ∀ v, valuation_bound_of_derivation_stability (D'.g (e v)) (scaled_pair_sum D' (e v)) n = valuation_bound_of_derivation_stability (D.g v) (scaled_pair_sum D v) n := fun v => by
    obtain ⟨c, hc⟩ := hg v
    have hl : scaled_pair_sum D' (e v) = scaled_pair_sum D v := funext fun j => by
      have : (D'.R (e v) : ℝ) = D.R v + q v := by exact_mod_cast hR v
      simp only [scaled_pair_sum, hz, Mri_100.shift_step, this]; congr 1; ring
    rw [derivation_bound_congr (D.det v) (D'.det _) hc (monotone_scaled_pair_sum D' _), hl]
  ext x
  simp only [mem_product_filtration_iff]
  refine ⟨fun h v => wed_100 v ▸ h (e v), fun h w => ?_⟩
  by_cases hw : w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    exact (wed_100 v).symm ▸ h v
  · rw [valuation_bound_top_1 (D'.det w) fun j => by simp [scaled_pair_sum, h0 w hw, hlo_118 w hw, Mri_100.zero_step]]
    trivial

theorem filtration_map_symmetric_power {D D' : Data_1 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (n : ℕ) : D'.map_111 n = (D.map_111 n).map (symmetric_power_matrix (γ : Matrix (Fin 2) (Fin 2) K) n) := by
  simp only [Data_1.map_111, hg, hz, hR, symmetric_power_matrix_mul, ← Sub.ring_map_comp_compatible, MatrixPolynomials.symmetric_power_inverse_action γ,
      Fin_101.comap_finite_infimum]

theorem product_bound_of_measure_preserving {φ : M.toint_102.Hom N.toint_102} (hφ : Fin_101.is_measure_preserving φ) {D : Data_1 M k} {D' : Data_1 N k} (hg : D'.g = D.g)
    (hz : ∀ v a, (D'.z v).step a = φ.app Unit ((D.z v).step a)) (hR : D'.R = D.R) (e e' : ℕ) :
    D'.map_product_le_add_degree_1 e e' = φ.app _ (D.map_product_le_add_degree_1 e e') := by
  have hG : ∀ n, D'.map_111 n = φ.app _ (D.map_111 n) := fun n => by
    simp only [Data_1.map_111, hφ.map_indexed_infimum, φ.map_polynomial_action, map_weighted_derivative_sum hφ, hz, hg, hR]
  have h_loc_4634 : D'.arithmetic_compatibility_of_three_comparisons = D.arithmetic_compatibility_of_three_comparisons := by simp only [Data_1.arithmetic_compatibility_of_three_comparisons, hR]
  have hl : D'.composite_factor_eq_mul = D.composite_factor_eq_mul := by simp only [Data_1.composite_factor_eq_mul, hg, hR]
  simp only [Data_1.map_product_le_add_degree_1]
  rw [h_loc_4634, hl]
  simp only [Data_1.map_product_le_add_degree, hG, φ.matrix_identity_2, hφ.app_finite_sup, φ.map_polynomial_action]

theorem transform_product_filtration_le {f : M.toint_102.admissible_endomorphisms} {D D' : Data_1 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).transform_submodule f ≤ (D'.z v).step a) (n : ℕ) : (D.map_111 n).transform_submodule f ≤ D'.map_111 n := by
  simp only [Data_1.map_111, hg, hR]
  exact le_iInf fun v => (Sub.transform_submodule_mono f (iInf_le _ v)).trans <| by
    rw [transform_submodule_map]; exact map_monomial_1 _ (transform_submodule_le fun j => hz v _)

def transform_model (f : M.toint_102.admissible_endomorphisms) (𝔟 : SaturatedSiegelFamilyData M) : SaturatedSiegelFamilyData M :=
  ⟨fun e => (𝔟.b e).transform_submodule_2 f, fun α β e h => Sub.ext fun x => by
    show (fun i => f.1 (arithmeticAction_1 _ (linear_form_mul_matrix α β e) x i)) ∈ (𝔟.b (e + 1)).1 ↔ (fun i => f.1 (x i)) ∈ (𝔟.b e).1
    rw [← arithmetic_action_map, ← 𝔟.sat α β e h]; rfl⟩

theorem transform_exceptional_fiber_le {f : M.toint_102.admissible_endomorphisms} {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (h : ∀ e, (𝔟.b e).transform_submodule f ≤ h_loc_9128.b e) (p : K × K) :
    (𝔟.exi_113 p).transform_submodule f ≤ h_loc_9128.exi_113 p := by
  simp only [SaturatedSiegelFamilyData.exi_113, Fin_101.transform_i_sup]
  exact iSup_mono fun e => (transform_submodule_map f _ _).trans_le (map_monomial_1 _ (h e))

theorem transform_le_iff_le_inverse (γ : GL (Fin 2) K) {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} : 𝔟.exists_polynomial_mobius_transform γ ≤ h_loc_9128 ↔ 𝔟 ≤ h_loc_9128.exists_polynomial_mobius_transform γ⁻¹ := by
  rw [SaturatedSiegelFamilyData.le_iff_pointwise, SaturatedSiegelFamilyData.le_iff_pointwise]
  refine forall_congr' fun e => ?_
  change (𝔟.b e).map _ ≤ _ ↔ _ ≤ (h_loc_9128.b e).map _
  rw [map_le_iff_le_comap_2, MatrixPolynomials.symmetric_power_inverse_action γ⁻¹, inv_inv]

variable [Infinite K]

theorem step_add_period {D : Data_1 M k} {D' : Data_1 M k'} {q : ℤ} (hG : ∀ n, D'.map_111 n = D.map_111 n)
    (hR : (D'.arithmetic_compatibility_of_three_comparisons : ℤ) = D.arithmetic_compatibility_of_three_comparisons + q) (a : ℝ) : D'.exi_107.step (a + q) = D.exi_107.step a := by
  show D'.model_at_level (D'.exists_common_coordinate_indexing (a + q)) = D.model_at_level (D.exists_common_coordinate_indexing a)
  have : D'.exists_common_coordinate_indexing (a + q) = D.exists_common_coordinate_indexing a := by
    simp only [Data_1.exists_common_coordinate_indexing, Int.ceil_add_intCast, hR]; congr 1; ring
  rw [this]; exact model_at_level_congr (hG _)

theorem model_at_level_transform {D D' : Data_1 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (e : ℕ) : D'.model_at_level e = (D.model_at_level e).exists_polynomial_mobius_transform γ := by
  refine le_antisymm (model_at_level_le_iff.2 ?_) ((transform_le_iff_le_inverse γ).2 (model_at_level_le_iff.2 ?_))
  · rw [filtration_map_symmetric_power γ hg hz hR]; exact map_monomial_1 _ (D.degree_piece_le_of_le le_rfl)
  · rw [filtration_map_symmetric_power (D := D') (D' := D) γ⁻¹ (fun v => by rw [hg, mul_assoc, Units.mul_inv,
      mul_one]) hz.symm hR.symm]
    exact map_monomial_1 _ (D'.degree_piece_le_of_le le_rfl)

theorem transform_add_degree_le {f : M.toint_102.admissible_endomorphisms} {D D' : Data_1 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).transform_submodule f ≤ (D'.z v).step a) (e e' : ℕ) :
    (D.map_product_le_add_degree_1 e e').transform_submodule f ≤ D'.map_product_le_add_degree_1 e e' := by
  have h : D.model_at_level e ≤ transform_model f (D'.model_at_level e) :=
    model_at_level_le_iff.2 ((transform_submodule_galois_connection f _ _).1 ((transform_product_filtration_le hg hR hz e).trans (D'.degree_piece_le_of_le le_rfl)))
  exact (transform_submodule_galois_connection f _ _).2 (SaturatedSiegelFamilyData.le_iff_pointwise.1 h e')

theorem map_step_le_step {f : M.toint_102.admissible_endomorphisms} {D D' : Data_1 M k} (hg : D'.g = D.g)
    (hz : ∀ v a, ((D.z v).step a).transform_submodule f ≤ (D'.z v).step a) (a : ℝ) (e : ℕ) :
    ((D.exi_107.step a).b e).transform_submodule f ≤ (D'.exi_107.step a).b e := by
  obtain ⟨R, h, h'⟩ := exists_common_filtration_bound D D'
  rw [← replace_filtration_step_eq D R h, ← replace_filtration_step_eq D' R h']
  exact transform_add_degree_le (D := replace_filtration_bounds D R h) (D' := replace_filtration_bounds D' R h') hg rfl hz _ e

end PolynomialMatrix_10
end weighted_atlas_transform
end Ari_102
