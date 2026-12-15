module
public import P.AnalyticCoordinateData_M38815

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
namespace PolynomialGluing
open MetricCone Had_100 weighted_atlas_transform int_102.Sub Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K}

abbrev analytic_coordinate_submodule_1 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R q : ℕ) : M.Sub (AnalyticCoordinateData q) :=
  eventually_filtration_succ_eq q (NumberFieldGenerationBounds.exists_unimodular_of_eval_independent g fun j => z.step (R - j))

theorem coordinate_weight_eq_sum_differences {e : ℕ} {A : M.Sub (Fin e)} {a : ℕ → ℝ} (h : eta_100 A = ∑ j ∈ Finset.range e, a j) :
    prime_coordinate_weight_1 A = ∑ j ∈ Finset.range e, (M.paired_integrals_eq_diagonal - a j) := by
  rw [prime_coordinate_weight_1, h, rank_top_eq_card, Fintype.card_fin, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

theorem dot_product_difference_formula {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) {q : ℕ}
    (hq : 2 * R ≤ q) : prime_coordinate_weight_1 (analytic_coordinate_submodule_1 g z R q) = q * exists_separating_dot_product z R - sum_prod_dot_product z R := by
  refine (coordinate_weight_eq_sum _ _).trans ((Finset.sum_congr rfl fun d _ => coordinate_weight_eq_sum_differences ?_).trans (frame_bound_of_auxiliary_bounds hz hq))
  rw [NumberFieldGenerationBounds.exists_unimodular_of_eval_independent, PolynomialMatrixAction.subspace_bound_of_trivial_kernel (PolynomialMatrixAction.invertible_matrix_map_bot (det_symmetric_power_ne_zero hg _)), rank_direct_sum_eq_sum,
    Fin.sum_univ_eq_sum_range (fun j => eta_100 (z.step (R - j)))]

variable [Infinite K]

theorem separating_dot_product_of_large_scale {k : ℕ} (D : Data_1 M k) {s : K × K} (hs : s ≠ 0) {q : ℕ} (hq : 2 * D.arithmetic_compatibility_of_three_comparisons ≤ q) :
    ∑ v, prime_coordinate_weight_1 (analytic_coordinate_submodule_1 (D.g v) (D.z v) (D.R v) q) - prime_coordinate_weight_1 (⨅ v, analytic_coordinate_submodule_1 (D.g v) (D.z v) (D.R v) q) =
      sum_prod_dot_product (D.exi_107.exi_113 s) D.arithmetic_compatibility_of_three_comparisons - ∑ v, sum_prod_dot_product (D.z v) (D.R v) := by
  have hR v : 2 * D.R v ≤ q :=
    (Nat.mul_le_mul_left 2 (Finset.single_le_sum (by simp) (Finset.mem_univ v))).trans hq
  rw [Finset.sum_congr rfl fun v _ => dot_product_difference_formula (D.det v) (D.int v) (hR v), inf_filtration_eq_filtration_inf, coordinate_weight_eq_sum]
  simp only [show ∀ e, (⨅ v, NumberFieldGenerationBounds.exists_unimodular_of_eval_independent (D.g v) (fun j => (D.z v).step (D.R v - j)) e) = D.map_111 e from fun _ => rfl]
  rw [Finset.sum_congr rfl fun d _ => coordinate_weight_eq_sum_differences (D.finite_fiber_of_ne_zero hs (d + 1)), frame_bound_of_auxiliary_bounds (D.integral_filtration_at_infty hs) hq]
  rw [show exists_separating_dot_product (D.exi_107.exi_113 s) D.arithmetic_compatibility_of_three_comparisons = ∑ v, exists_separating_dot_product (D.z v) (D.R v) by simp only [exists_separating_dot_product, D.projection_weight_eq_sum_1 hs, Data_1.arithmetic_compatibility_of_three_comparisons,
    Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_mul], Finset.sum_sub_distrib, Finset.mul_sum]
  ring

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

omit [Infinite K] in
theorem card_one_point_zmod : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])

theorem projective_frame_comparison {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, is_bounded_integral_filtration (y t) R) {q : ℕ}
    (hq : 2 * ((p + 1) * R) ≤ q) :
    ∑ t, prime_coordinate_weight_1 (analytic_coordinate_submodule_1 (projective_point_matrix (exists_intermediate_field_with_indep_generators p t)) (y t) R q) - prime_coordinate_weight_1 (⨅ t, analytic_coordinate_submodule_1 (projective_point_matrix (exists_intermediate_field_with_indep_generators p t)) (y t) R q) =
      sum_prod_dot_product (filtered_interpolant (prime_field_projective_points p K) (lift_projective_values p y) R OnePoint.infty) ((p + 1) * R) - ∑ t, sum_prod_dot_product (y t) R := by
  classical
  let σ : OnePoint (ZMod p) ≃ ↥(prime_field_projective_points p K) := Equiv.ofBijective
    (fun t => ⟨exists_intermediate_field_with_indep_generators p t, Finset.mem_map_of_mem _ (Finset.mem_univ t)⟩)
    ⟨fun t t' h => (exists_intermediate_field_with_indep_generators p).injective (congrArg Subtype.val h), fun w => by
      obtain ⟨t, -, ht⟩ := Finset.mem_map.1 w.2
      exact ⟨t, Subtype.ext ht⟩⟩
  let e : Fin (prime_field_projective_points p K).card ≃ OnePoint (ZMod p) := (prime_field_projective_points p K).equivFin.symm.trans σ.symm
  have he v : ((prime_field_projective_points p K).equivFin.symm v).1 = exists_intermediate_field_with_indep_generators p (e v) := (congrArg Subtype.val (σ.apply_symm_apply _)).symm
  set D := projective_filtration_data (prime_field_projective_points p K) (lift_projective_values p y) R with hD
  have hg v : D.g v = projective_point_matrix (exists_intermediate_field_with_indep_generators p (e v)) := by simp only [D, projective_filtration_data, he]
  have hz v : D.z v = y (e v) := by
    simp only [D, projective_filtration_data, he, lift_projective_values, Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective (e v), (hy (e v)).filtration_eq_self_of_bounded]
  have hR v : D.R v = R := rfl
  have h_loc_4634 : D.arithmetic_compatibility_of_three_comparisons = (p + 1) * R := by
    change ∑ _ : Fin (prime_field_projective_points p K).card, R = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, prime_field_projective_points, Finset.card_map, Finset.card_univ,
      card_one_point_zmod]
  have key := separating_dot_product_of_large_scale D (one_point_factor_ne_zero (OnePoint.infty : OnePoint K)) (q := q) (by rw [h_loc_4634]; exact hq)
  simp only [hg, hz, hR, h_loc_4634] at key
  rw [filtered_interpolant, ← hD]
  convert key using 2 <;> try exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  · exact congrArg prime_coordinate_weight_1 (e.iInf_comp (g := fun t => analytic_coordinate_submodule_1 (projective_point_matrix (exists_intermediate_field_with_indep_generators p t)) (y t) R q)).symm
  · push_cast; ring

end PolynomialGluing
end Ari_102.PrimeLocalAnalysis
