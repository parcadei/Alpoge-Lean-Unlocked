module

public import P.ExistsFiniteFiberOffExceptionalSet_M49581
import P.EvalMemComplexityFiltration_M64247
public import P.IsTranscendenceBasisSumElim_M56262
import P.SubspaceBoundOfTrivialKernel_M18360

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
namespace PolynomialIntegrals
variable {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ} (D : Data_1 M k)

theorem coordinate_index_sub_nat (j : ℕ) : D.exists_common_coordinate_indexing (D.arithmetic_compatibility_of_three_comparisons - j) = j + 1 := by
  rw [Data_1.exists_common_coordinate_indexing, Int.ceil_sub_natCast, Int.ceil_natCast]
  omega

theorem measure_coordinate_estimate (v : Fin k) : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
  rw [Prod.mk_eq_zero] at h
  rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])

theorem product_mem_degree_filtration (j : Fin k → ℕ) {w : M.W} (hw : ∀ v, (fun _ => w) ∈ ((D.z v).step (D.R v - j v)).1) :
    NumberFieldGenerationBounds.exi_110 (1 + ∑ v, j v) (∏ v, matrix_row_polynomial (D.g v) 0 ^ j v) w ∈ (D.map_111 (1 + ∑ v, j v)).1 := by
  refine Fin_101.mem_iinf_iff_1.2 fun v => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  refine NumberFieldGenerationBounds.row_polynomial_reduction_mem (D.det v) (fun r => (D.z v).step (D.R v - r))
    (fun r hr => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 hr) _) (hw v)) (NumberFieldGenerationBounds.degree_lt_of_nat_degree_lt_1 ?_)
  have h₁ := (natDegree_prod_le _ _).trans
    (Finset.sum_le_sum fun u (_ : u ∈ Finset.univ.erase v) => NumberFieldGenerationBounds.nat_degree_row_pow_le (D.g u) 0 (j u))
  have h₂ := Finset.add_sum_erase _ j (Finset.mem_univ v)
  omega

variable [Infinite K]

theorem exists_between_not_mem : ∃ p, D.uniform_polynomial_criterion p := by
  obtain ⟨s, hs⟩ := (eventually_all.2 fun v => MatrixPolynomials.ratio_linear_combination_ne_zero (measure_coordinate_estimate D v)).exists
  exact ⟨field_range_le_of_ratios_generate s, one_point_factor_ne_zero s, hs⟩

theorem model_zero_eq_bot : D.model_at_level 0 = SaturatedSiegelFamilyData.const ⊥ := SaturatedSiegelFamilyData.ext (funext fun e => (D.filtered_piece_zero_eq_bot e).trans (SaturatedSiegelFamilyData.const_bot_apply e).symm)
theorem model_eq_top_of_large_level {e : ℕ} (he : 2 * D.arithmetic_compatibility_of_three_comparisons < e) : D.model_at_level e = SaturatedSiegelFamilyData.const ⊤ :=
  SaturatedSiegelFamilyData.ext (funext fun e' => (D.degree_map_eq_top he e').trans (SaturatedSiegelFamilyData.const_top_apply e').symm)
theorem model_at_level_mono {e e' : ℕ} (h : e ≤ e') : D.model_at_level e ≤ D.model_at_level e' := D.degree_bound_monotone_1 h

theorem model_at_level_ratio_bound (𝔟 : SaturatedSiegelFamilyData M) (e : ℕ) : Fin_101.eta_100 (M := M) (𝔟.b (e + 1) ⊓ D.map_111 (e + 1)) ≤
    Fin_101.eta_100 (M := M) (𝔟.b e ⊓ D.map_111 e) + (𝔟.log_quadratic_bound (D.model_at_level (e + 1))).exi_111 := by
  obtain ⟨s, hs⟩ := exists_between_not_mem D
  have hs' : D.uniform_polynomial_criterion (-s.1, -s.2) := ⟨fun h => hs.1 (neg_eq_zero.1 h), fun v h => hs.2 v (by
    simp only [Data_1.polynomial_expression_bound_map_of_monomials] at h ⊢
    linear_combination -h)⟩
  rw [MatrixPolynomials.bounded_multiplier_invariant hs.1, int_102.Sub.comap_inf_1, 𝔟.sat _ _ e (MatrixPolynomials.rotated_pair_ne_zero hs.1), D.pullback_degree_filtration_eq hs', add_comm,
    ← SaturatedSiegelFamilyData.fiber_rank_eq _ hs.1]
  refine add_le_add le_rfl (Fin_101.subspace_measure_strict_mono.monotone
    (le_iSup_of_le (α := M.Sub Unit) (e + 1) (int_102.Sub.map_monomial_1 _ ?_)))
  exact inf_le_inf_left _ (D.degree_piece_le_of_le le_rfl)

theorem model_rank_at_level (𝔟 : SaturatedSiegelFamilyData M) {p : K × K} (hp : p ≠ 0) (e : ℕ) : Fin_101.eta_100 (M := M) (𝔟.b e ⊓ D.map_111 e) ≤
    ∑ j ∈ Finset.range e, Fin_101.eta_100 (M := M) (𝔟.exi_113 p ⊓ (D.model_at_level (j + 1)).exi_113 p) := by
  induction e with
  | zero => simp [MatrixPolynomials.subspace_weight_empty_eq_zero]
  | succ e ih =>
    rw [Finset.sum_range_succ]
    exact (model_at_level_ratio_bound D 𝔟 e).trans (add_le_add ih (SaturatedSiegelFamilyData.paired_model_measure_bound _ _ hp))

theorem model_at_level_fiber_lower_bound (j : Fin k → ℕ) (p : K × K) :
    ⨅ v, (D.z v).step (D.R v - j v) ≤ (D.model_at_level (1 + ∑ v, j v)).exi_113 p := by
  intro x hx
  have sat := PolynomialMatrixAction.PolynomialComapCompatibility.witt_filtration_finset_prod (a := D.map_product_le_add_degree_1 (1 + ∑ v, j v)) Finset.univ fun v =>
    (PolynomialMatrixAction.PolynomialComapCompatibility.polynomial_expression_bound_map_of_monomials (D.degree_filtration_saturated _) (measure_coordinate_estimate D v)).pow (j v)
  have mem : (fun _ => x ()) ∈ (D.map_product_le_add_degree_1 (1 + ∑ v, j v) 1).1 := by
    rw [← sat.comap_eq 1 _ rfl, int_102.Sub.mem_matrix_preimage_iff]
    convert D.degree_piece_le_of_le le_rfl (product_mem_degree_filtration D j (w := x ()) (Fin_101.mem_iinf_iff_1.1 hx)) using 1
    funext r
    simp [binary_map_apply_eq_sum, rectangular_polynomial_matrix, NumberFieldGenerationBounds.exi_110, matrix_row_polynomial]
  refine le_iSup (α := M.Sub Unit) (fun e => ((D.model_at_level (1 + ∑ v, j v)).b e).map (binary_monomial_row p e)) 1 ⟨_, mem, ?_⟩
  funext u
  simp [binary_map_apply_eq_sum, binary_monomial_row]

theorem sum_step_le_step_sum (a : Fin k → ℝ) (p : K × K) : ⨅ v, (D.z v).step (a v) ≤ (D.exi_107.exi_113 p).step (∑ v, a v) := by
  by_cases h : ∀ v, ⌈a v⌉ ≤ D.R v
  · choose j hj using fun v => Int.le.dest (h v)
    have norm_kronecker_eq_mul : ∀ v, (D.R v - j v : ℝ) = ⌈a v⌉ := fun v => by exact_mod_cast sub_eq_of_eq_add (hj v).symm
    have le : ∑ v, a v ≤ D.arithmetic_compatibility_of_three_comparisons - (∑ v, j v : ℕ) := by
      rw [Data_1.arithmetic_compatibility_of_three_comparisons, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun v _ => norm_kronecker_eq_mul v ▸ Int.le_ceil _
    refine le_trans ?_ ((D.exi_107.exi_113 p).anti le)
    change _ ≤ (D.model_at_level (D.exists_common_coordinate_indexing _)).exi_113 p
    rw [coordinate_index_sub_nat, add_comm]
    exact (iInf_mono fun v => by rw [norm_kronecker_eq_mul, ← (D.int v).1]).trans (model_at_level_fiber_lower_bound D j p)
  · obtain ⟨v, wed_100⟩ := not_forall.1 h
    have le : (D.R v + 1 : ℝ) ≤ ⌈a v⌉ := by exact_mod_cast Int.add_one_le_iff.2 (not_le.1 wed_100)
    refine (iInf_le _ v).trans (le_trans ?_ bot_le)
    rw [(D.int v).1]
    exact ((D.z v).anti le).trans (D.int v).2.2.le

end PolynomialIntegrals
end weighted_atlas_transform
end Ari_102
