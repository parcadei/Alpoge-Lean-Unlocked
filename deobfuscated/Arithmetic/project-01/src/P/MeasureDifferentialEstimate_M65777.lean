import P.MollifySupportAndFderiv_M91059

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector
open weighted_index_family

theorem measure_differential_estimate : DifferentialHypotheses → continuous_chart_condition_1 := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ blo_104
  have cont_diff_at_smul_fderiv_apply : ∀ l, is_regular_section (c l) := fun l => ((H.D1 n Z).1 _ (hp.integral_of_derivation_valuation_bounds l)).1
  have t1 : ∀ l, supported_on (A l) (supported_monomial_degree_bound V (χ l)) := fun l => supported_on_monomial (hp.test l)
  have total_degree_aeval_le_sq : ∀ l, supported_on (A l) (mollify_support_and_fderiv G (χ l)) := fun l => supported_on_mollify (hp.test l)
  choose C0 p0 h0 using fun l => H.complex_block_matrix n V G Z K (c l) (A l) _ _ (cont_diff_at_smul_fderiv_apply l) (hp.sub l) (t1 l) (t1 l)
  choose C1 p1 h1 using fun l => H.complex_block_matrix n V G Z K (c l) (A l) _ _ (cont_diff_at_smul_fderiv_apply l) (hp.sub l) (total_degree_aeval_le_sq l) (t1 l)
  choose card_common_zeros_le_of_not_dvd p2 h2 using fun l => H.complex_block_matrix n V G Z K (c l) (A l) _ _ (cont_diff_at_smul_fderiv_apply l) (hp.sub l) (t1 l) (total_degree_aeval_le_sq l)
  obtain ⟨C, h5⟩ := H.integral_polynomial_hypothesis.2 n V G κ hκ
  intro ε hε
  have ev : ∀ M : ℝ, ∀ᶠ k : ℕ in atTop, M * (1 / ((k : ℝ) + 1)) ≤ ε := fun M =>
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul M).eventually (eventually_le_nhds (by simpa using hε))
  have part : ∀ u : Z.M → V, ∑ l, paired_representation_product_bound G (c l) (supported_monomial_degree_bound V (χ l)) id (supported_monomial_degree_bound V (χ l)) u = u := fun u => by
    funext x
    have : ∀ l, paired_representation_product_bound G (c l) (supported_monomial_degree_bound V (χ l)) id (supported_monomial_degree_bound V (χ l)) u x = (c l).source.indicator (fun x => χ l (c l x) ^ 2) x • u x := fun l => by
      by_cases h : x ∈ (c l).source
      · have := (((H.D2 n V G Z).1 u x).2 (c l) (cont_diff_at_smul_fderiv_apply l) h).1
        simp only [paired_representation_product_bound, ExteriorOperatorData.ext, Set.indicator_of_mem h, id, supported_monomial_degree_bound, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
          ContinuousLinearMap.map_smul_of_tower, ← this, smul_smul, sq]
      · simp only [paired_representation_product_bound, ExteriorOperatorData.ext, Set.indicator_of_notMem h, zero_smul]
    rw [Finset.sum_apply, Finset.sum_congr rfl fun l _ => this l, ← Finset.sum_smul, hp.sum, one_smul]
  filter_upwards [ev ((∑ l, C0 l) * |C|), ev ((∑ l, (card_common_zeros_le_of_not_dvd l + C1 l)) * |C|)] with k exi_122 evr_100
  have exists_rational_intertwiner_of_weight_vanishing : operator_bound (G.hom κ (1 / ((k : ℝ) + 1))) (|C| * (1 / ((k : ℝ) + 1))) := fun A f hf =>
    have := h5 _ (exi_112 k) A f hf
    ⟨⟨_, this.2.1⟩, this.2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (exi_112 k).le)
      (Real.sqrt_nonneg _)), fun A' f' a hf' => (this.2.2.2.2.2.2.2 A' f' a hf').2.1⟩
  have pos := mul_nonneg (abs_nonneg C) (exi_112 k).le
  choose pol_105 n0 e0 using fun l => h0 l _ _ pos exists_rational_intertwiner_of_weight_vanishing
  choose AnalyticPolynomials_1 n1 e1 using fun l => h1 l _ _ pos exists_rational_intertwiner_of_weight_vanishing
  choose DedekindArithmetic_10 power_growth_estimate_of_le_pow e2 using fun l => h2 l _ _ pos exists_rational_intertwiner_of_weight_vanishing
  refine ⟨∑ l, pol_105 l, ∑ l, (DedekindArithmetic_10 l - AnalyticPolynomials_1 l), (norm_sum_le_of_le _ fun l _ => n0 l).trans ?_,
    (norm_sum_le_of_le _ fun l _ => norm_sub_le_of_le (power_growth_estimate_of_le_pow l) (n1 l)).trans ?_, fun u => K.inj ?_⟩
  · rwa [← Finset.sum_mul, ← mul_assoc]
  · simp only [← add_mul]
    rwa [← Finset.sum_mul, ← mul_assoc]
  · have e : ∀ l, paired_representation_product_bound G (c l) (supported_monomial_degree_bound V (χ l)) (mollify_at κ (1 / ((k : ℝ) + 1))) (supported_monomial_degree_bound V (χ l)) (K.ι u) -
        paired_representation_product_bound G (c l) (supported_monomial_degree_bound V (χ l)) id (supported_monomial_degree_bound V (χ l)) (K.ι u) = K.ι (K.d (pol_105 l u) + pol_105 l (K.d u) + (DedekindArithmetic_10 l - AnalyticPolynomials_1 l) u) := fun l => by
      have q := (h5 _ (exi_112 k) _ _ (supported_on_representation H K (cont_diff_at_smul_fderiv_apply l) (hp.sub l) (t1 l) u)).2.2.2.2.2.2.1
      rw [ContinuousLinearMap.sub_apply, map_add, map_add, map_sub,
        paired_representation_monomial H K (cont_diff_at_smul_fderiv_apply l) (hp.sub l) (hp.test l) (t1 l) (exists_linear_map_of_smul_add exists_rational_intertwiner_of_weight_vanishing) (e0 l u), e0, e1, e2,
        paired_representation_add (F := mollify_at κ (1 / ((k : ℝ) + 1))) (F₁ := fun f => G.deriv_adjoint_exponential (G.hom κ (1 / ((k : ℝ) + 1)) f) + G.hom κ (1 / ((k : ℝ) + 1)) (G.deriv_adjoint_exponential f))
          (F₂ := id) (eq_add_of_sub_eq q),
        paired_representation_add (F := fun f => G.deriv_adjoint_exponential (G.hom κ (1 / ((k : ℝ) + 1)) f) + G.hom κ (1 / ((k : ℝ) + 1)) (G.deriv_adjoint_exponential f))
          (F₁ := fun f => G.deriv_adjoint_exponential (G.hom κ (1 / ((k : ℝ) + 1)) f)) (F₂ := fun f => G.hom κ (1 / ((k : ℝ) + 1)) (G.deriv_adjoint_exponential f)) rfl,
        paired_representation_bound_2 H K (cont_diff_at_smul_fderiv_apply l) (hp.sub l) (hp.test l) (exists_linear_map_of_smul_add exists_rational_intertwiner_of_weight_vanishing)]
      abel
    change K.ι (J k u - u) = K.ι (K.d ((∑ l, pol_105 l) u) + (∑ l, pol_105 l) (K.d u) + (∑ l, (DedekindArithmetic_10 l - AnalyticPolynomials_1 l)) u)
    rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum K.d,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, map_sum, ← Finset.sum_congr rfl fun l _ => e l, Finset.sum_sub_distrib,
      part, map_sub, blo_104]

end ProjectiveVarieties_1.centralizes_rational_vector
