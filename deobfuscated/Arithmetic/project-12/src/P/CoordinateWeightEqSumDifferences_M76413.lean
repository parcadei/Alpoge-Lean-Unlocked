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
  simp [prime_coordinate_weight_1, h, rank_top_eq_card]

theorem dot_product_difference_formula {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) {q : ℕ}
    (hq : 2 * R ≤ q) : prime_coordinate_weight_1 (analytic_coordinate_submodule_1 g z R q) = q * exists_separating_dot_product z R - sum_prod_dot_product z R := by
  rw [coordinate_weight_eq_sum, ← frame_bound_of_auxiliary_bounds hz hq]
  refine Finset.sum_congr rfl fun d _ => coordinate_weight_eq_sum_differences ?_
  rw [NumberFieldGenerationBounds.exists_unimodular_of_eval_independent, PolynomialMatrixAction.subspace_bound_of_trivial_kernel (PolynomialMatrixAction.invertible_matrix_map_bot (det_symmetric_power_ne_zero hg _)), rank_direct_sum_eq_sum,
    Finset.sum_range fun j => eta_100 (z.step (R - j))]

variable [Infinite K]

theorem separating_dot_product_of_large_scale {k : ℕ} (D : Data_1 M k) {s : K × K} (hs : s ≠ 0) {q : ℕ} (hq : 2 * D.arithmetic_compatibility_of_three_comparisons ≤ q) :
    ∑ v, prime_coordinate_weight_1 (analytic_coordinate_submodule_1 (D.g v) (D.z v) (D.R v) q) - prime_coordinate_weight_1 (⨅ v, analytic_coordinate_submodule_1 (D.g v) (D.z v) (D.R v) q) =
      sum_prod_dot_product (D.exi_107.exi_113 s) D.arithmetic_compatibility_of_three_comparisons - ∑ v, sum_prod_dot_product (D.z v) (D.R v) := by
  have hR : ∀ v, 2 * D.R v ≤ q := fun v =>
    (Nat.mul_le_mul_left 2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))).trans hq
  have h₁ : prime_coordinate_weight_1 (⨅ v, analytic_coordinate_submodule_1 (D.g v) (D.z v) (D.R v) q) =
      q * exists_separating_dot_product (D.exi_107.exi_113 s) D.arithmetic_compatibility_of_three_comparisons - sum_prod_dot_product (D.exi_107.exi_113 s) D.arithmetic_compatibility_of_three_comparisons := by
    rw [inf_filtration_eq_filtration_inf, coordinate_weight_eq_sum, ← frame_bound_of_auxiliary_bounds (D.integral_filtration_at_infty hs) hq]
    exact Finset.sum_congr rfl fun d _ => coordinate_weight_eq_sum_differences (D.finite_fiber_of_ne_zero hs (d + 1))
  have h₂ : exists_separating_dot_product (D.exi_107.exi_113 s) D.arithmetic_compatibility_of_three_comparisons = ∑ v, exists_separating_dot_product (D.z v) (D.R v) := by
    simp only [exists_separating_dot_product, D.projection_weight_eq_sum_1 hs, Data_1.arithmetic_compatibility_of_three_comparisons, Nat.cast_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [h₁, h₂, Finset.sum_congr rfl fun v _ => dot_product_difference_formula (D.det v) (D.int v) (hR v), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

omit [Infinite K] in
theorem card_one_point_zmod : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_congr (Equiv.refl (Option (ZMod p)))).trans (by simp)

theorem projective_frame_comparison {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, is_bounded_integral_filtration (y t) R) {q : ℕ}
    (hq : 2 * ((p + 1) * R) ≤ q) :
    ∑ t, prime_coordinate_weight_1 (analytic_coordinate_submodule_1 (projective_point_matrix (exists_intermediate_field_with_indep_generators p t)) (y t) R q) - prime_coordinate_weight_1 (⨅ t, analytic_coordinate_submodule_1 (projective_point_matrix (exists_intermediate_field_with_indep_generators p t)) (y t) R q) =
      sum_prod_dot_product (filtered_interpolant (prime_field_projective_points p K) (lift_projective_values p y) R OnePoint.infty) ((p + 1) * R) - ∑ t, sum_prod_dot_product (y t) R := by
  let e : OnePoint (ZMod p) ≃ Fin (prime_field_projective_points p K).card :=
    (Equiv.ofBijective (fun t => (⟨exists_intermediate_field_with_indep_generators p t, Finset.mem_map_of_mem _ (Finset.mem_univ t)⟩ : prime_field_projective_points p K))
      ⟨fun _ _ h => (exists_intermediate_field_with_indep_generators p).injective (congrArg Subtype.val h), fun v => by
        obtain ⟨t, -, ht⟩ := Finset.mem_map.1 v.2
        exact ⟨t, Subtype.ext ht⟩⟩).trans (prime_field_projective_points p K).equivFin
  let D := projective_filtration_data (prime_field_projective_points p K) (lift_projective_values p y) R
  have he : ∀ t, ((prime_field_projective_points p K).equivFin.symm (e t)).1 = exists_intermediate_field_with_indep_generators p t := fun t =>
    congrArg Subtype.val ((prime_field_projective_points p K).equivFin.symm_apply_apply _)
  have hg : ∀ t, D.g (e t) = projective_point_matrix (exists_intermediate_field_with_indep_generators p t) := fun t => congrArg projective_point_matrix (he t)
  have hz : ∀ t, D.z (e t) = y t := fun t => by
    simp only [D, projective_filtration_data, lift_projective_values, he, Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective t, (hy t).filtration_eq_self_of_bounded]
  have hR : D.arithmetic_compatibility_of_three_comparisons = (p + 1) * R := by
    rw [Data_1.arithmetic_compatibility_of_three_comparisons, ← e.sum_comp, ← card_one_point_zmod]
    simp [D, projective_filtration_data]
  have h := separating_dot_product_of_large_scale D (one_point_factor_ne_zero OnePoint.infty) (hR ▸ hq)
  rw [← e.sum_comp, ← e.sum_comp, ← e.iInf_comp, hR] at h
  simp only [hg, hz, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  exact h

end PolynomialGluing
end Ari_102.PrimeLocalAnalysis
