import P.LaurentEvalMul_M47489
import P.TendstoScaledLaurentSeries_M86612
import P.SiegelEvaluationRelation_M99649
import P.ExistsLaurentExpansion_M02937
import P.DifferentiableLaurentEval_M95102

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.DifferentialExactness.DifferentialIntegration.laurent_series_evaluation.DifferentiableContinuity_1

open w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.archimedean_height_hypothesis IntegerSet
open w_arith.PolynomialLinearAlgebra_1.DifferentialExactness.DifferentialIntegration.laurent_series_evaluation.PolynomialDifferential_3
open w_arith.PolynomialLinearAlgebra_1.DifferentialExactness.DifferentialIntegration.laurent_series_evaluation.ComplexSeriesDerivative

private lemma norm_root_le_degree_mul {d : ℕ} {a : ℕ → ℂ} {x : ℂ}
    (h : x ^ d + ∑ i ∈ Finset.range d, a i * x ^ i = 0) :
    ‖x‖ ≤ 1 + ∑ i ∈ Finset.range d, ‖a i‖ := by
  have hS : 0 ≤ ∑ i ∈ Finset.range d, ‖a i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hx : ‖x‖ ≤ 1
  · linarith
  push Not at hx
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp at h
  have hxd : x ^ d = -∑ i ∈ Finset.range d, a i * x ^ i := eq_neg_of_add_eq_zero_left h
  have hle : ‖x‖ ^ d ≤ (∑ i ∈ Finset.range d, ‖a i‖) * ‖x‖ ^ (d - 1) := by
    rw [← norm_pow, hxd, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow]
    have hi' : i ≤ d - 1 := by
      have := Finset.mem_range.mp hi
      omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx.le hi') (norm_nonneg _)
  have hpos : 0 < ‖x‖ ^ (d - 1) := pow_pos (by linarith) _
  have hsplit : ‖x‖ ^ d = ‖x‖ * ‖x‖ ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hsplit] at hle
  have := le_of_mul_le_mul_right hle hpos
  linarith

private lemma single_mem_laurent_subalgebra (n : ℤ) (a : ℂ) : HahnSeries.single n a ∈ laurent_subalgebra := by
  intro s _ _
  refine summable_of_ne_finset_zero (s := {n}) fun m hm => ?_
  rw [Finset.mem_singleton] at hm
  simp [HahnSeries.coeff_single_of_ne hm]

private lemma eval_single_mul {y : ℂ⸨X⸩} (hy : y ∈ laurent_subalgebra) (n : ℤ) {s : ℂ} (hs : s ≠ 0)
    (hs1 : ‖s‖ < 1) : eval_nested_mv_polynomial (HahnSeries.single n 1 * y) s = s ^ n * eval_nested_mv_polynomial y s := by
  have h := map_mul (affine_point_eval s hs hs1) ⟨_, single_mem_laurent_subalgebra n 1⟩ ⟨y, hy⟩
  simp only [affine_eval_eq_nested] at h
  rw [show HahnSeries.single n (1 : ℂ) * y = ((⟨_, single_mem_laurent_subalgebra n 1⟩ * ⟨y, hy⟩ : laurent_subalgebra) : ℂ⸨X⸩)
    from rfl, h]
  congr 1
  unfold eval_nested_mv_polynomial
  rw [tsum_eq_single n fun m hm => by simp [HahnSeries.coeff_single_of_ne hm]]
  simp

private lemma norm_eval_div_bounded {y c : ℂ⸨X⸩} (hy : y ∈ laurent_subalgebra) (hc : c ∈ laurent_subalgebra) (hc0 : c ≠ 0)
    (hyc : ∀ n < c.order, y.coeff n = 0) :
    ∃ ε > 0, ∃ C, ∀ t ∈ ball (0 : ℂ) ε, t ≠ 0 → ‖eval_nested_mv_polynomial y t / eval_nested_mv_polynomial c t‖ ≤ C := by
  set k := c.order
  have hY := ComplexDifferential.tendsto_scaled_laurent_series hy k hyc
  have hC := ComplexDifferential.tendsto_scaled_laurent_series hc k fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn
  have h_loc_24255 : c.coeff k ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hc0
  have hlim := (hY.div hC h_loc_24255).norm
  have exi_115 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖y.coeff k / c.coeff k‖ + 1 > ‖eval_nested_mv_polynomial y t / eval_nested_mv_polynomial c t‖ := by
    filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_one _)), self_mem_nhdsWithin] with t ht exc_101
    have h_ne_zero_1091 : t ≠ 0 := exc_101
    have hu : t ^ (-k) ≠ 0 := zpow_ne_zero _ h_ne_zero_1091
    simp only [Pi.div_apply] at ht
    rw [mul_div_mul_right _ _ hu] at ht
    exact ht
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp exi_115)
  exact ⟨ε, hε, _, fun t ht exc_101 => (hball (by simpa using ht) exc_101).le⟩

theorem mem_laurent_subalgebra_of_mul {f : ℂ⸨X⸩} (hf : IsIntegral laurent_subalgebra f) {c : ℂ⸨X⸩}
    (hc : c ∈ laurent_subalgebra) (hc0 : c ≠ 0) (hcf : c * f ∈ laurent_subalgebra) : f ∈ laurent_subalgebra := by
  classical
  by_cases eq_zero_of_rat_mul_integral : f = 0
  · rw [eq_zero_of_rat_mul_integral]
    exact Subalgebra.zero_mem _
  obtain ⟨p, projection_intertwines_matrix, hp⟩ := hf
  set d := p.natDegree
  set N : ℕ := (-f.order).toNat
  set y : ℂ⸨X⸩ := HahnSeries.single (N : ℤ) 1 * (c * f)
  have hy : y ∈ laurent_subalgebra := Subalgebra.mul_mem _ (single_mem_laurent_subalgebra _ _) hcf
  have hyc : ∀ n < c.order, y.coeff n = 0 := by
    intro n hn
    apply HahnSeries.coeff_eq_zero_of_lt_order
    have h1 : y.order = N + (c.order + f.order) := by
      rw [HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) (mul_ne_zero hc0 eq_zero_of_rat_mul_integral),
        HahnSeries.order_single one_ne_zero, HahnSeries.order_mul hc0 eq_zero_of_rat_mul_integral]
    have h2 : (0 : ℤ) ≤ N + f.order := by
      have := Int.self_le_toNat (-f.order)
      omega
    rw [h1]
    omega
  set G : ℂ → ℝ := fun t => 1 + ∑ i ∈ Finset.range d, ‖eval_nested_mv_polynomial (p.coeff i : ℂ⸨X⸩) t‖
  have hne_106 : ∀ t, 0 ≤ G t := fun t => by positivity
  have hbound : ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 → ‖eval_nested_mv_polynomial y t / eval_nested_mv_polynomial c t‖ ≤ G t := by
    intro t exc_101 mem_base_of_mem_dvr_localizations
    have h_loc_14112 : eval_nested_mv_polynomial y t = t ^ (N : ℤ) * eval_nested_mv_polynomial (c * f) t := eval_single_mul hcf N exc_101 mem_base_of_mem_dvr_localizations
    by_cases hct : eval_nested_mv_polynomial c t = 0
    · rw [hct, div_zero, norm_zero]
      exact hne_106 t
    set φ := eval_nested_mv_polynomial (c * f) t / eval_nested_mv_polynomial c t with h_loc_3056
    have hrel : (∑ i ∈ Finset.range (d + 1),
        p.coeff i * (⟨c, hc⟩ : laurent_subalgebra) ^ (d - i) * (⟨c * f, hcf⟩ : laurent_subalgebra) ^ i) = 0 := by
      apply Subtype.ext
      push_cast
      have hp' : ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * f ^ i = 0 := by
        rw [Polynomial.eval₂_eq_sum_range] at hp
        exact hp
      calc ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * c ^ (d - i) * (c * f) ^ i
          = c ^ d * ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * f ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            have local_valuation_transfer_of_variable_family : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [← pow_sub_mul_pow c local_valuation_transfer_of_variable_family]
            ring
        _ = 0 := by rw [hp', mul_zero]
    have hE := congrArg (affine_point_eval t exc_101 mem_base_of_mem_dvr_localizations) hrel
    simp only [map_sum, map_zero, map_mul, map_pow, affine_eval_eq_nested] at hE
    have bounded_field_representation_one : eval_nested_mv_polynomial (1 : ℂ⸨X⸩) t = 1 := by
      have := map_one (affine_point_eval t exc_101 mem_base_of_mem_dvr_localizations)
      simpa [affine_eval_eq_nested] using this
    have hlead : p.coeff d = 1 := projection_intertwines_matrix.coeff_natDegree
    have scaled_root_bound : φ ^ d + ∑ i ∈ Finset.range d, eval_nested_mv_polynomial (p.coeff i : ℂ⸨X⸩) t * φ ^ i = 0 := by
      have hmul : eval_nested_mv_polynomial c t ^ d *
          (∑ i ∈ Finset.range (d + 1), eval_nested_mv_polynomial (p.coeff i : ℂ⸨X⸩) t * φ ^ i) = 0 := by
        rw [← hE, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have local_valuation_transfer_of_variable_family : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [h_loc_3056, div_pow, ← pow_sub_mul_pow (eval_nested_mv_polynomial c t) local_valuation_transfer_of_variable_family]
        field_simp
      have hsum := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hct)
      rw [Finset.sum_range_succ, hlead, Subalgebra.coe_one, bounded_field_representation_one, one_mul] at hsum
      linear_combination hsum
    have hφ := norm_root_le_degree_mul scaled_root_bound
    rw [h_loc_14112, mul_div_assoc, norm_mul, zpow_natCast, norm_pow]
    calc ‖t‖ ^ N * ‖φ‖ ≤ 1 * ‖φ‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) mem_base_of_mem_dvr_localizations.le) (norm_nonneg _)
      _ ≤ G t := by rw [one_mul]; exact hφ
  obtain ⟨ε₀, hε₀, eva_108⟩ := eventually_ne_zero_of_laurent hc hc0
  have hiso := AnalyticDifferentiation_3.siegel_evaluation_relation one_pos (differentiable_laurent_eval hc)
    ⟨ε₀, hε₀, eva_108⟩
  set S : Set ℂ := {t | t = 0 ∨ eval_nested_mv_polynomial c t = 0}
  have hS : ∀ s ∈ ball (0 : ℂ) 1, ∃ ε > 0, ∀ t ∈ ball s ε, t ≠ s → t ∉ S := by
    intro s hs
    obtain ⟨ε, hε, h⟩ := hiso s hs
    by_cases hs0 : s = 0
    · refine ⟨ε, hε, fun t ht polynomial_criterion_of_level_bounds => ?_⟩
      rintro (h0 | h0)
      · exact polynomial_criterion_of_level_bounds (h0.trans hs0.symm)
      · exact h t ht polynomial_criterion_of_level_bounds h0
    · refine ⟨min ε ‖s‖, lt_min hε (norm_pos_iff.mpr hs0), fun t ht polynomial_criterion_of_level_bounds => ?_⟩
      have mem_base_of_mem_dvr_localizations : t ∈ ball s ε := ball_subset_ball (min_le_left _ _) ht
      have height_pair_one : dist t s < ‖s‖ := lt_of_lt_of_le ht (min_le_right _ _)
      rintro (h0 | h0)
      · rw [h0, dist_zero_left] at height_pair_one
        exact lt_irrefl _ height_pair_one
      · exact h t mem_base_of_mem_dvr_localizations polynomial_criterion_of_level_bounds h0
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hsub : ball (0 : ℂ) 1 \ S ⊆ ball 0 1 \ {0} := fun t ht => ⟨ht.1, fun h0 => ht.2 (Or.inl h0)⟩
  have hψ : DifferentiableOn ℂ (fun t => eval_nested_mv_polynomial y t / eval_nested_mv_polynomial c t) (ball 0 1 \ S) :=
    ((differentiable_laurent_eval hy).mono hsub).div ((differentiable_laurent_eval hc).mono hsub)
      fun t ht h0 => ht.2 (Or.inr h0)
  have hb : ∀ s ∈ ball (0 : ℂ) 1 ∩ S, ∃ ε > 0, ∃ C, ∀ t ∈ ball s ε, t ≠ s →
      ‖eval_nested_mv_polynomial y t / eval_nested_mv_polynomial c t‖ ≤ C := by
    rintro s ⟨hs, -⟩
    by_cases hs0 : s = 0
    · subst hs0
      exact norm_eval_div_bounded hy hc hc0 hyc
    have h_loc_15195 : s ∈ ball (0 : ℂ) 1 \ {0} := ⟨hs, hs0⟩
    have hco_100 : ContinuousAt G s := by
      refine continuousAt_const.add (tendsto_finsetSum _ fun i _ => ?_)
      exact (((differentiable_laurent_eval (p.coeff i).2).differentiableAt
        (hopen.mem_nhds h_loc_15195)).continuousAt).norm
    obtain ⟨δ, hδ, hGδ⟩ := Metric.eventually_nhds_iff.mp
      (hco_100.eventually (gt_mem_nhds (lt_add_one (G s))))
    have hs1 : ‖s‖ < 1 := mem_ball_zero_iff.mp hs
    refine ⟨min δ (min ‖s‖ (1 - ‖s‖)), lt_min hδ (lt_min (norm_pos_iff.mpr hs0) (by linarith)),
      G s + 1, fun t ht _ => ?_⟩
    have h_lt_1323 : dist t s < δ := lt_of_lt_of_le ht (min_le_left _ _)
    have polynomial_criterion_of_level_bounds : dist t s < min ‖s‖ (1 - ‖s‖) := lt_of_lt_of_le ht (min_le_right _ _)
    have h_lt_908 : dist t s < ‖s‖ := lt_of_lt_of_le polynomial_criterion_of_level_bounds (min_le_left _ _)
    have matrix_condition_of_lie_height : dist t s < 1 - ‖s‖ := lt_of_lt_of_le polynomial_criterion_of_level_bounds (min_le_right _ _)
    have exc_101 : t ≠ 0 := by
      rintro rfl
      rw [dist_zero_left] at h_lt_908
      exact lt_irrefl _ h_lt_908
    have mem_base_of_mem_dvr_localizations : ‖t‖ < 1 := by
      have := norm_le_norm_add_norm_sub' t s
      rw [dist_eq_norm] at matrix_condition_of_lie_height
      linarith [norm_sub_rev t s]
    exact (hbound t exc_101 mem_base_of_mem_dvr_localizations).trans (hGδ h_lt_1323).le
  obtain ⟨g, hg, h_loc_5931⟩ := AnalyticDifferentiation_3.removable_singularities_of_local_bound hS hψ hb
  obtain ⟨P, hP, -, h_le_6047⟩ := exists_laurent_expansion hg
  have hD : c * P - y = 0 := by
    refine eq_zero_of_eval_vanishes (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hc hP) hy)
      (lt_min hε₀ one_pos) fun t exc_101 ht => ?_
    have h_loc_7013 : ‖t‖ < ε₀ := lt_of_lt_of_le ht (min_le_left _ _)
    have mem_base_of_mem_dvr_localizations : ‖t‖ < 1 := lt_of_lt_of_le ht (min_le_right _ _)
    have hct := eva_108 t exc_101 h_loc_7013
    have htS : t ∈ ball (0 : ℂ) 1 \ S := ⟨mem_ball_zero_iff.mpr mem_base_of_mem_dvr_localizations, by
      rintro (h | h)
      exacts [exc_101 h, hct h]⟩
    have hE := map_sub (affine_point_eval t exc_101 mem_base_of_mem_dvr_localizations) ((⟨c, hc⟩ : laurent_subalgebra) * ⟨P, hP⟩) ⟨y, hy⟩
    rw [map_mul] at hE
    simp only [affine_eval_eq_nested] at hE
    rw [show c * P - y = (((⟨c, hc⟩ : laurent_subalgebra) * ⟨P, hP⟩ - ⟨y, hy⟩ : laurent_subalgebra) : ℂ⸨X⸩) from rfl,
      hE, h_le_6047 t exc_101 mem_base_of_mem_dvr_localizations, h_loc_5931 t htS, mul_div_cancel₀ _ hct, sub_self]
  have hPf : P = HahnSeries.single (N : ℤ) 1 * f := by
    apply mul_left_cancel₀ hc0
    rw [sub_eq_zero.mp hD]
    ring
  have hfP : f = HahnSeries.single (-(N : ℤ)) 1 * P := by
    rw [hPf, ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, one_mul,
      HahnSeries.single_zero_one, one_mul]
  rw [hfP]
  exact Subalgebra.mul_mem _ (single_mem_laurent_subalgebra _ _) hP

end w_arith.PolynomialLinearAlgebra_1.DifferentialExactness.DifferentialIntegration.laurent_series_evaluation.DifferentiableContinuity_1
