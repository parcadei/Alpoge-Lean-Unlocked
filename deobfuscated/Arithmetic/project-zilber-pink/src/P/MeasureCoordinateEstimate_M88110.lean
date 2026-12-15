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
  simp [Data_1.exists_common_coordinate_indexing]

theorem measure_coordinate_estimate (v : Fin k) : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h =>
  D.det v (by simp_all [Prod.ext_iff, Matrix.det_fin_two])

private theorem linear_factor_product_pow {α β : K} (h : (α, β) ≠ 0) (n : ℕ) :
    MatrixPolynomials.LinearFactorProduct ((C α * X + C β) ^ n) n := by
  induction n with
  | zero => exact MatrixPolynomials.LinearFactorProduct.one
  | succ n ih => exact pow_succ' (C α * X + C β) n ▸ MatrixPolynomials.LinearFactorProduct.cons h ih

private theorem map_coeff_matrix_of_split {a : Inv_100 M} (ha : a.IsSaturated_1) {q : K[X]} {m : ℕ} (hq : MatrixPolynomials.LinearFactorProduct q m)
    (n : ℕ) : (a (n + m)).exi_108 (rectangular_polynomial_matrix q n (n + m)) = a n := by
  induction hq with
  | one =>
    show (a n).exi_108 (rectangular_polynomial_matrix 1 n n) = a n
    rw [NumberFieldGenerationBounds.coefficient_matrix_eq_mul_left, LinearMap.mulLeft_one, NumberFieldGenerationBounds.truncated_matrix_id, int_102.Sub.comap_valuation_eq_one_iff_3]
  | @cons α β h q m hq ih =>
    have hmul : rectangular_polynomial_matrix ((C α * X + C β) * q) n (n + m + 1) = linear_form_mul_matrix α β (n + m) * rectangular_polynomial_matrix q n (n + m) := by
      rw [affine_matrix_eq_coeff_matrix, NumberFieldGenerationBounds.coefficient_matrix_eq_mul_left, NumberFieldGenerationBounds.coefficient_matrix_eq_mul_left, NumberFieldGenerationBounds.coefficient_matrix_eq_mul_left,
        NumberFieldGenerationBounds.truncated_matrix_mul _ _ _ fun i hi => NumberFieldGenerationBounds.degree_mul_lt hq.minpoly_nat_degree_le_of_size (NumberFieldGenerationBounds.degree_x_pow_lt hi) le_rfl, LinearMap.mulLeft_mul]
    show (a (n + m + 1)).exi_108 (rectangular_polynomial_matrix ((C α * X + C β) * q) n (n + m + 1)) = a n
    rw [hmul, ← int_102.Sub.matrix_pullback_comp, ha _ _ _ h, ih]

theorem product_mem_degree_filtration (j : Fin k → ℕ) {w : M.W} (hw : ∀ v, (fun _ => w) ∈ ((D.z v).step (D.R v - j v)).1) :
    NumberFieldGenerationBounds.exi_110 (1 + ∑ v, j v) (∏ v, matrix_row_polynomial (D.g v) 0 ^ j v) w ∈ (D.map_111 (1 + ∑ v, j v)).1 := by
  unfold Data_1.map_111
  refine Fin_101.mem_iinf_iff_1.2 fun v => ?_
  have hS := Finset.add_sum_erase Finset.univ j (Finset.mem_univ v)
  rw [← Finset.mul_prod_erase Finset.univ (fun u => matrix_row_polynomial (D.g u) 0 ^ j u) (Finset.mem_univ v)]
  refine NumberFieldGenerationBounds.row_polynomial_reduction_mem (D.det v) (fun i : ℕ => (D.z v).step (D.R v - i)) (fun r hr => ?_) (NumberFieldGenerationBounds.degree_lt_of_nat_degree_lt_1 ?_)
  · exact int_102.Sub.le_iff_pointwise.1 ((D.z v).anti (by gcongr)) (hw v)
  · calc _ ≤ ∑ u ∈ Finset.univ.erase v, j u :=
          (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun u _ => NumberFieldGenerationBounds.nat_degree_row_pow_le _ _ _)
      _ < _ := by omega

variable [Infinite K]

theorem exists_between_not_mem : ∃ p, D.uniform_polynomial_criterion p := by
  classical
  have eva_108 : ∀ v, matrix_row_polynomial (D.g v) 0 ≠ 0 := fun v h => measure_coordinate_estimate D v <| by
    simpa [matrix_row_polynomial, Prod.ext_iff] using And.intro (congrArg (coeff · 1) h) (congrArg (coeff · 0) h)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (∏ v, matrix_row_polynomial (D.g v) 0).roots.toFinset
  simp [matrix_row_polynomial, eval_prod, Finset.prod_eq_zero_iff] at hs eva_108
  exact ⟨(s, 1), by simp, fun v => by simpa [Data_1.polynomial_expression_bound_map_of_monomials] using hs eva_108 v⟩

theorem model_zero_eq_bot : D.model_at_level 0 = SaturatedSiegelFamilyData.const ⊥ :=
  SaturatedSiegelFamilyData.ext <| funext fun e => (D.filtered_piece_zero_eq_bot e).trans (SaturatedSiegelFamilyData.const_bot_apply e).symm

theorem model_eq_top_of_large_level {e : ℕ} (he : 2 * D.arithmetic_compatibility_of_three_comparisons < e) : D.model_at_level e = SaturatedSiegelFamilyData.const ⊤ :=
  SaturatedSiegelFamilyData.ext <| funext fun e' => (D.degree_map_eq_top he e').trans (SaturatedSiegelFamilyData.const_top_apply e').symm

theorem model_at_level_mono {e e' : ℕ} (h : e ≤ e') : D.model_at_level e ≤ D.model_at_level e' :=
  SaturatedSiegelFamilyData.le_iff_pointwise.2 fun n => D.degree_bound_monotone_1 h n

theorem model_at_level_ratio_bound (𝔟 : SaturatedSiegelFamilyData M) (e : ℕ) : Fin_101.eta_100 (M := M) (𝔟.b (e + 1) ⊓ D.map_111 (e + 1)) ≤
    Fin_101.eta_100 (M := M) (𝔟.b e ⊓ D.map_111 e) + (𝔟.log_quadratic_bound (D.model_at_level (e + 1))).exi_111 := by
  obtain ⟨p, hp⟩ := exists_between_not_mem D
  have hq : ((-p.1, -p.2) : K × K) ≠ 0 := neg_ne_zero.2 hp.1
  have hoff : D.uniform_polynomial_criterion (-((-p.1, -p.2) : K × K).1, -((-p.1, -p.2) : K × K).2) := by simpa using hp
  have key := MatrixPolynomials.bounded_multiplier_invariant (M := M) hq (𝔟.b (e + 1) ⊓ D.map_111 (e + 1))
  rw [int_102.Sub.comap_inf_1, 𝔟.sat _ _ _ (MatrixPolynomials.rotated_pair_ne_zero hq), D.pullback_degree_filtration_eq hoff] at key
  have hlo_133 : _ ≤ (𝔟.log_quadratic_bound (D.model_at_level (e + 1))).exi_113 (-p.1, -p.2) :=
    (int_102.Sub.map_monomial_1 _ (inf_le_inf_left _ (D.degree_piece_le_of_le le_rfl))).trans (le_iSup_of_le (e + 1) le_rfl)
  linarith [(Fin_101.ratio_multiplier_mono hlo_133).trans_eq (SaturatedSiegelFamilyData.fiber_rank_eq _ hq)]

theorem model_rank_at_level (𝔟 : SaturatedSiegelFamilyData M) {p : K × K} (hp : p ≠ 0) (e : ℕ) : Fin_101.eta_100 (M := M) (𝔟.b e ⊓ D.map_111 e) ≤
    ∑ j ∈ Finset.range e, Fin_101.eta_100 (M := M) (𝔟.exi_113 p ⊓ (D.model_at_level (j + 1)).exi_113 p) := by
  induction e with
  | zero => exact (MatrixPolynomials.subspace_weight_empty_eq_zero _).le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [model_at_level_ratio_bound D 𝔟 n, SaturatedSiegelFamilyData.paired_model_measure_bound 𝔟 (D.model_at_level (n + 1)) hp]

theorem model_at_level_fiber_lower_bound (j : Fin k → ℕ) (p : K × K) :
    ⨅ v, (D.z v).step (D.R v - j v) ≤ (D.model_at_level (1 + ∑ v, j v)).exi_113 p := by
  have hF (s : Finset (Fin k)) :
      MatrixPolynomials.LinearFactorProduct (∏ v ∈ s, matrix_row_polynomial (D.g v) 0 ^ j v) (∑ v ∈ s, j v) := by
    induction s using Finset.induction_on with
    | empty => simpa using MatrixPolynomials.LinearFactorProduct.one
    | insert v s wed_100 ih =>
      rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100, add_comm]
      exact (linear_factor_product_pow (measure_coordinate_estimate D v) (j v)).mul ih
  intro x hx
  have h1 : (fun _ : Fin 1 => x ()) ∈ ((D.model_at_level (1 + ∑ v, j v)).b 1).1 := by
    rw [← map_coeff_matrix_of_split (D.model_at_level _).sat (hF Finset.univ) 1, int_102.Sub.mem_matrix_preimage_iff]
    convert int_102.Sub.le_iff_pointwise.1 (D.degree_piece_le_of_le le_rfl)
      (product_mem_degree_filtration D j (w := x ()) fun v => Fin_101.mem_iinf_iff_1.1 hx v) using 1
    · rfl
    funext r
    simp [binary_map_apply_eq_sum, rectangular_polynomial_matrix, NumberFieldGenerationBounds.exi_110]
  refine int_102.Sub.le_iff_pointwise.1 (le_iSup (fun n => ((D.model_at_level (1 + ∑ v, j v)).b n).map (binary_monomial_row p n)) 1) ⟨_, h1, ?_⟩
  funext u
  simp [binary_map_apply_eq_sum, binary_monomial_row]

theorem sum_step_le_step_sum (a : Fin k → ℝ) (p : K × K) : ⨅ v, (D.z v).step (a v) ≤ (D.exi_107.exi_113 p).step (∑ v, a v) := by
  by_cases h_loc_15676 : ∃ v, (D.R v : ℤ) < ⌈a v⌉
  · obtain ⟨v, wed_100⟩ := h_loc_15676
    refine (iInf_le _ v).trans ((le_of_le_of_eq ?_ (D.int v).2.2).trans bot_le)
    rw [(D.int v).1]
    exact (D.z v).anti (by exact_mod_cast wed_100)
  push Not at h_loc_15676
  set j : Fin k → ℕ := fun v => ((D.R v : ℤ) - ⌈a v⌉).toNat
  have h_loc_6635 : ∀ v, ((j v : ℕ) : ℤ) = (D.R v : ℤ) - ⌈a v⌉ := fun v => Int.toNat_of_nonneg (sub_nonneg.2 (h_loc_15676 v))
  have exists_square_parameter_configuration : ∀ v, (D.z v).step (a v) = (D.z v).step (D.R v - j v) := fun v => by
    rw [(D.int v).1, show ⌈a v⌉ = (D.R v : ℤ) - j v by have := h_loc_6635 v; omega]
    norm_cast
  have hceil : ⌈∑ v, a v⌉ ≤ ∑ v, ⌈a v⌉ := Int.ceil_le.2 (by push_cast; gcongr; apply Int.le_ceil)
  have hsum : ((∑ v, j v : ℕ) : ℤ) = D.arithmetic_compatibility_of_three_comparisons - ∑ v, ⌈a v⌉ := by simp [Data_1.arithmetic_compatibility_of_three_comparisons, h_loc_6635, Finset.sum_sub_distrib]
  have hidx : 1 + ∑ v, j v ≤ D.exists_common_coordinate_indexing (∑ v, a v) := by rw [Data_1.exists_common_coordinate_indexing]; omega
  rw [iInf_congr exists_square_parameter_configuration, FixedPairDecomposition.exi_113, IsCompleteFiltration.step_eq_1]
  exact (model_at_level_fiber_lower_bound D j p).trans (SaturatedSiegelFamilyData.fiber_bound_mono (model_at_level_mono D hidx) p)

end PolynomialIntegrals
end weighted_atlas_transform
end Ari_102
