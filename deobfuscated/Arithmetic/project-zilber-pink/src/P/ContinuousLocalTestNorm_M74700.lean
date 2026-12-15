module
public import P.WittMatrixEstimate_M47372

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.ContinuousPrimeMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M)

theorem continuous_local_test_norm : Continuous fun x : M.F => isi_100 x := by
  unfold isi_100
  exact continuous_id.dist continuous_const

theorem projective_profile_estimate (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) {y : OnePoint (ZMod p) → M.F}
    (d c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hd : ∀ v, measurable_bounded_on_fundamental_interval p (d v)) (hc : ∀ v, measurable_bounded_on_fundamental_interval p (c v))
    (scaled_product_le arithmetic_analytic_parametrization_base_change : ℕ → OnePoint (ZMod p) → ℝ → ℝ≥0) (hdk : ∀ k v, measurable_bounded_on_fundamental_interval p (scaled_product_le k v)) (h_loc_24255 : ∀ k v, measurable_bounded_on_fundamental_interval p (arithmetic_analytic_parametrization_base_change k v))
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (he1 : ∀ k, e k ≤ 1)
    (happ : ∀ k v, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(scaled_product_le k v μ : ℝ) - d v μ| ≤ e k ∧ |(arithmetic_analytic_parametrization_base_change k v μ : ℝ) - c v μ| ≤ e k)
    (hk : ∀ k, isi_100 (real_place_factor p N (fun v => (polynomial_expression_bound_map_of_monomials B (scaled_product_le k v) v ⊞₂ V B (arithmetic_analytic_parametrization_base_change k v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, projective_weight_sum_3 N (scaled_product_le k) (arithmetic_analytic_parametrization_base_change k) μ ∂B.m + isi_100 (real_place_factor p N y s) ^ 2) :
    isi_100 (real_place_factor p N (fun v => (polynomial_expression_bound_map_of_monomials B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, projective_weight_sum_3 N d c μ ∂B.m + isi_100 (real_place_factor p N y s) ^ 2 := by
  have h_ne_197 : (1 : ℝ) ∈ Set.Ico 1 (p : ℝ) := ⟨le_rfl, by exact_mod_cast (Fact.out : p.Prime).one_lt⟩
  have he0 : ∀ k, 0 ≤ e k := fun k => (abs_nonneg _).trans (happ k OnePoint.infty 1 h_ne_197).1
  set m := √(B.m.real Set.univ)
  have hdist : ∀ k, dist (real_place_factor p N (fun v => (polynomial_expression_bound_map_of_monomials B (scaled_product_le k v) v ⊞₂ V B (arithmetic_analytic_parametrization_base_change k v)) ⊞₂ y v) s)
      (real_place_factor p N (fun v => (polynomial_expression_bound_map_of_monomials B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ≤ N.card * (3 * (e k * m)) := by
    intro k
    refine (dist_place_factor_le_sum N s).trans ?_
    calc ∑ v ∈ N, dist ((polynomial_expression_bound_map_of_monomials B (scaled_product_le k v) v ⊞₂ V B (arithmetic_analytic_parametrization_base_change k v)) ⊞₂ y v) ((polynomial_expression_bound_map_of_monomials B (d v) v ⊞₂ V B (c v)) ⊞₂ y v)
        ≤ ∑ _v ∈ N, 3 * (e k * m) := Finset.sum_le_sum fun v _ => by
          refine (dist_translate_scaled_sum _ _ _ _).trans ?_
          rw [dist_self, add_zero]
          refine (dist_translate_scaled_sum _ _ _ _).trans ?_
          have h1 := dist_le_sqrt_inf_gaps B (hdk k v) (hd v) (basis_add_smul_ne_zero v) (he0 k) fun μ hμ => (happ k v μ hμ).1
          have h2 := dist_transform_le B (h_loc_24255 k v) (hc v) (he0 k) fun μ hμ => (happ k v μ hμ).2
          change dist (B.F (scaled_product_le k v) (projective_line_vector_1 v)) (B.F (d v) (projective_line_vector_1 v)) + dist (V B (arithmetic_analytic_parametrization_base_change k v)) (V B (c v)) ≤ _
          linarith
      _ = N.card * (3 * (e k * m)) := by simp
  have hL : Tendsto (fun k => isi_100 (real_place_factor p N (fun v => (polynomial_expression_bound_map_of_monomials B (scaled_product_le k v) v ⊞₂ V B (arithmetic_analytic_parametrization_base_change k v)) ⊞₂ y v) s) ^ 2) atTop
      (𝓝 (isi_100 (real_place_factor p N (fun v => (polynomial_expression_bound_map_of_monomials B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2)) := by
    have hb : Tendsto (fun k => (N.card : ℝ) * (3 * (e k * m))) atTop (𝓝 0) := by
      simpa using ((he.mul_const m).const_mul 3).const_mul (N.card : ℝ)
    have ht := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun k => dist_nonneg) hdist hb)
    exact ((continuous_local_test_norm.tendsto _).comp ht).pow 2
  choose DomainScaleBound h_le_2598 using fun v => (hd v).2
  choose has_scaled_derivative_denominators h_loc_4856 using fun v => (hc v).2
  set D := ∑ v ∈ N, (DomainScaleBound v : ℝ)
  set C := ∑ v ∈ N, (has_scaled_derivative_denominators v : ℝ)
  have hI : Tendsto (fun k => ∫ μ, projective_weight_sum_3 N (scaled_product_le k) (arithmetic_analytic_parametrization_base_change k) μ ∂B.m) atTop
      (𝓝 (∫ μ, projective_weight_sum_3 N d c μ ∂B.m)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => 2 * (N.card * ((D + 1) / 2 + (C + 1))) ^ 2 + (N.card * (D + 1)) ^ 2 / 2)
      (fun k => (measurable_projective_weight_sum N (fun v => (hdk k v).1) fun v => (h_loc_24255 k v).1).aestronglyMeasurable)
      (integrable_const _) (fun k => ?_) ?_
    · filter_upwards [aeval_mem_adjoin_of_coeff_mem B.measure_compl_ico_eq_zero] with μ hμ
      rw [Real.norm_of_nonneg (projective_weight_sum_nonneg _ _ _ _)]
      refine projective_weight_sum_le hμ (fun v wed_100 => ?_) (fun v wed_100 => ?_)
      · have h1 := le_abs_self ((scaled_product_le k v μ : ℝ) - d v μ)
        have h2 : (d v μ : ℝ) ≤ DomainScaleBound v := by exact_mod_cast h_le_2598 v ⟨μ, hμ, rfl⟩
        have h3 : (DomainScaleBound v : ℝ) ≤ D :=
          Finset.single_le_sum (f := fun v => (DomainScaleBound v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) wed_100
        linarith [(happ k v μ hμ).1, he1 k]
      · have h1 := le_abs_self ((arithmetic_analytic_parametrization_base_change k v μ : ℝ) - c v μ)
        have h2 : (c v μ : ℝ) ≤ has_scaled_derivative_denominators v := by exact_mod_cast h_loc_4856 v ⟨μ, hμ, rfl⟩
        have h3 : (has_scaled_derivative_denominators v : ℝ) ≤ C :=
          Finset.single_le_sum (f := fun v => (has_scaled_derivative_denominators v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) wed_100
        linarith [(happ k v μ hμ).2, he1 k]
    · filter_upwards [aeval_mem_adjoin_of_coeff_mem B.measure_compl_ico_eq_zero] with μ hμ
      have hx : Tendsto (fun k => fun v => scaled_product_le k v μ) atTop (𝓝 fun v => d v μ) := tendsto_pi_nhds.2 fun v => by
        rw [← NNReal.tendsto_coe]
        exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
          (fun k => by rw [Real.norm_eq_abs]; exact (happ k v μ hμ).1) he)
      have hz : Tendsto (fun k => fun v => arithmetic_analytic_parametrization_base_change k v μ) atTop (𝓝 fun v => c v μ) := tendsto_pi_nhds.2 fun v => by
        rw [← NNReal.tendsto_coe]
        exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
          (fun k => by rw [Real.norm_eq_abs]; exact (happ k v μ hμ).2) he)
      have hs : Continuous fun q : (OnePoint (ZMod p) → ℝ≥0) × (OnePoint (ZMod p) → ℝ≥0) =>
          (projective_weight_sum_2 N (fun v => q.1 v / μ.toNNReal) : ℝ) :=
        (continuous_projective_weight_sum N).comp (continuous_pi fun v => ((continuous_apply v).comp continuous_fst).div_const _)
      have hg : Continuous fun q : (OnePoint (ZMod p) → ℝ≥0) × (OnePoint (ZMod p) → ℝ≥0) =>
          2 * (∑ v ∈ N, ((q.1 v : ℝ) / 2 + q.2 v)) ^ 2 +
            ((μ.toNNReal : ℝ) * (projective_weight_sum_2 N (fun v => q.1 v / μ.toNNReal) : ℝ)) ^ 2 / 2 :=
        (continuous_const.mul ((continuous_finset_sum _ fun v _ =>
          ((NNReal.continuous_coe.comp ((continuous_apply v).comp continuous_fst)).div_const 2).add
            (NNReal.continuous_coe.comp ((continuous_apply v).comp continuous_snd))).pow 2)).add
          (((continuous_const.mul hs).pow 2).div_const 2)
      have := (hg.tendsto _).comp (hx.prodMk_nhds hz)
      unfold projective_weight_sum_3
      simp only [NNReal.coe_mul]
      exact this
  exact tendsto_nhds_unique hL ((hI.add_const (isi_100 (real_place_factor p N y s) ^ 2)).congr fun k => (hk k).symm)

theorem measurable_coordinate_comparison (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, measurable_bounded_on_fundamental_interval p (d v)) (hc : ∀ v, measurable_bounded_on_fundamental_interval p (c v)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, measurable_bounded_on_fundamental_interval p γ → AlgebraicCoordinateData B γ (y v)) (s : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p N (fun v => (polynomial_expression_bound_map_of_monomials B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, projective_weight_sum_3 N d c μ ∂B.m + isi_100 (real_place_factor p N y s) ^ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hδ : ∀ k : ℕ, (0 : ℝ≥0) < (((k : ℝ≥0) + 1) * p)⁻¹ := fun k => by
    have : (0 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  choose scaled_product_le arithmetic_analytic_parametrization_base_change hdk h_loc_24255 happ hk using fun k : ℕ => witt_matrix_estimate B N s hy d c hd hc (hδ k)
  have h_le_7055 : ∀ k : ℕ, (((((k : ℝ≥0) + 1) * p)⁻¹ : ℝ≥0) : ℝ) * p = 1 / ((k : ℝ) + 1) := fun k => by
    push_cast
    field_simp
  refine projective_profile_estimate B N s d c hd hc scaled_product_le arithmetic_analytic_parametrization_base_change hdk h_loc_24255 (fun k => 1 / ((k : ℝ) + 1))
    tendsto_one_div_add_atTop_nhds_zero_nat (fun k => ?_) (fun k v μ hμ => ?_) hk
  · rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · rw [← h_le_7055 k]
    exact happ k v μ hμ

end com_125.Cone.ContinuousPrimeMeasures
