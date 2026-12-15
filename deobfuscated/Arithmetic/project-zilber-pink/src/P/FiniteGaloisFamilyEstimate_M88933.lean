module
public import P.MapProductLeDegreeFiltration_M98476
public import P.PrimeWindowTransformEstimate_M91050
public import P.ProfileComparisonSelfLe_M45505

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.MeasureScaleEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace InfinitePlaceMeasure_1

theorem finite_galois_family_estimate {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
    {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)] (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100)
    (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (integer_index_set.b i m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ : 0 < g.β := g.beta_condition
  set C : ℝ := (integer_index_set.fin_100.toNNReal : ℝ) with hC
  have analytic_geometry : 0 ≤ C := NNReal.coe_nonneg _
  have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ : ℝ => C / g.β)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hmeas : Measurable fun μ : ℝ => (integer_index_set.b i m μ : ℝ) / μ :=
    ((measurable_const.mul ((integer_index_set.concatenate_intervals i).1 m)).coe_nnreal_real).div measurable_id
  refine (hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)).integrableOn
  have h_mem_1078 : (integer_index_set.b i m μ : ℝ) = C * integer_index_set.a i m μ := by simp [NumberFieldScaleData.b, hC]
  by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_div]
    have hμ0 : 0 < μ := lt_trans hβ hμ.1
    rw [abs_of_pos hμ0, abs_of_nonneg (NNReal.coe_nonneg _), div_le_div_iff₀ hμ0 hβ, h_mem_1078]
    have harnack_imaginary_part : (integer_index_set.a i m μ : ℝ) ≤ 1 := by exact_mod_cast integer_index_set.le_one i m μ
    have ha0 : (0 : ℝ) ≤ integer_index_set.a i m μ := NNReal.coe_nonneg _
    have h1 : (integer_index_set.a i m μ : ℝ) * g.β ≤ 1 * μ := mul_le_mul harnack_imaginary_part hμ.1.le hβ.le zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left h1 analytic_geometry]
  · have h0 : integer_index_set.a i m μ = 0 := g.profile_zero_outside_interval (integer_index_set.scaled_pair_bound i) m hμ
    rw [h_mem_1078, h0, NNReal.coe_zero, mul_zero, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => div_nonneg analytic_geometry hβ.le) _

end InfinitePlaceMeasure_1

theorem finite_ball_scale_estimate {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
    {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)] (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100)
    (h_measurable_7 : 0 < integer_index_set.fin_100) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (h_mem_156 : integer_index_set.NumberFieldApproximationData lo hi) :
    hi * sum_weight_family_integrals sc.n integer_index_set.b ≤
      integer_index_set.map_111 hi ((Finset.univ.erase integer_index_set.j).map Function.Embedding.inr) - integer_index_set.D₁ +
        hi / lo * integer_index_set.map_111 lo (Finset.univ.map Function.Embedding.inl) := by
  classical
  have h_mem_1178 : ∀ i m μ, (integer_index_set.b i m μ : ℝ) = (integer_index_set.fin_100.toNNReal : ℝ) * integer_index_set.a i m μ := fun i m μ => by
    simp [NumberFieldScaleData.b]
  have hd : ∀ m μ, ((integer_index_set.b (none, integer_index_set.τ) m μ : ℝ) - integer_index_set.b (some (.inr integer_index_set.j), integer_index_set.τ) m μ) ≠ 0 →
      lo ≤ μ ∧ μ ≤ hi := by
    intro m μ h
    refine h_mem_156 m μ fun h' => h ?_
    rw [h_mem_1178, h_mem_1178, ← mul_sub, h', mul_zero]
  have hint := fun i m => InfinitePlaceMeasure_1.finite_galois_family_estimate integer_index_set i m
  have h_mem_850 : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((integer_index_set.b (none, integer_index_set.τ) m μ : ℝ) - integer_index_set.b (some (.inr integer_index_set.j), integer_index_set.τ) m μ) * min hi μ / μ) = integer_index_set.D₁ := by
    unfold NumberFieldScaleData.D₁ profile_comparison_1
    refine Finset.sum_congr rfl fun m _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : (0 : ℝ) < μ := hμ
    by_cases h : ((integer_index_set.b (none, integer_index_set.τ) m μ : ℝ) - integer_index_set.b (some (.inr integer_index_set.j), integer_index_set.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div]
    · rw [min_eq_right (hd m μ h).2, mul_div_assoc, div_self hμ0.ne', mul_one]
  have h_mem_117 : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((integer_index_set.b (none, integer_index_set.τ) m μ : ℝ) - integer_index_set.b (some (.inr integer_index_set.j), integer_index_set.τ) m μ) * min lo μ / μ) =
      lo * (weight_family_integral sc.n (integer_index_set.b (none, integer_index_set.τ)) - weight_family_integral sc.n (integer_index_set.b (some (.inr integer_index_set.j), integer_index_set.τ))) := by
    unfold weight_family_integral
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_sub (hint _ m) (hint _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    rw [← sub_div]
    by_cases h : ((integer_index_set.b (none, integer_index_set.τ) m μ : ℝ) - integer_index_set.b (some (.inr integer_index_set.j), integer_index_set.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div, mul_zero]
    · rw [min_eq_left (hd m μ h).1]
      ring
  have h_loc_21739 : integer_index_set.map_111 hi ((Finset.univ.erase integer_index_set.j).map Function.Embedding.inr) - integer_index_set.D₁ =
      hi * ∑ τ', weight_family_integral sc.n (integer_index_set.b (some (.inr integer_index_set.j), τ')) +
        hi * ∑ b' ∈ Finset.univ.erase integer_index_set.j, ∑ τ', weight_family_integral sc.n (integer_index_set.b (some (.inr b'), τ')) := by
    unfold NumberFieldScaleData.map_111
    rw [h_mem_850, Finset.sum_map]
    simp only [Function.Embedding.inr_apply]
    ring
  have hq : hi / lo * lo = hi := div_mul_cancel₀ hi hlo.ne'
  have h_loc_20863 : hi / lo * integer_index_set.map_111 lo (Finset.univ.map Function.Embedding.inl) =
      hi * ∑ τ', weight_family_integral sc.n (integer_index_set.b (some (.inr integer_index_set.j), τ')) +
        hi * (weight_family_integral sc.n (integer_index_set.b (none, integer_index_set.τ)) - weight_family_integral sc.n (integer_index_set.b (some (.inr integer_index_set.j), integer_index_set.τ))) +
        hi * ∑ a', ∑ τ', weight_family_integral sc.n (integer_index_set.b (some (.inl a'), τ')) := by
    unfold NumberFieldScaleData.map_111
    rw [h_mem_117, Finset.sum_map]
    simp only [Function.Embedding.inl_apply]
    linear_combination (∑ τ', weight_family_integral sc.n (integer_index_set.b (some (.inr integer_index_set.j), τ')) +
        (weight_family_integral sc.n (integer_index_set.b (none, integer_index_set.τ)) - weight_family_integral sc.n (integer_index_set.b (some (.inr integer_index_set.j), integer_index_set.τ))) +
        ∑ a', ∑ τ', weight_family_integral sc.n (integer_index_set.b (some (.inl a'), τ'))) * hq
  have hsplit : ∑ b', ∑ τ', weight_family_integral sc.n (integer_index_set.b (some (.inr b'), τ')) =
      ∑ τ', weight_family_integral sc.n (integer_index_set.b (some (.inr integer_index_set.j), τ')) +
        ∑ b' ∈ Finset.univ.erase integer_index_set.j, ∑ τ', weight_family_integral sc.n (integer_index_set.b (some (.inr b'), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun b' => ∑ τ', weight_family_integral sc.n (integer_index_set.b (some (.inr b'), τ')))
      (Finset.mem_univ integer_index_set.j)).symm
  have h_loc_18941 : sum_weight_family_integrals sc.n integer_index_set.b =
      ∑ τ', weight_family_integral sc.n (integer_index_set.b (none, τ')) + ∑ a', ∑ τ', weight_family_integral sc.n (integer_index_set.b (some (.inl a'), τ')) +
        (∑ τ', weight_family_integral sc.n (integer_index_set.b (some (.inr integer_index_set.j), τ')) +
          ∑ b' ∈ Finset.univ.erase integer_index_set.j, ∑ τ', weight_family_integral sc.n (integer_index_set.b (some (.inr b'), τ'))) := by
    unfold sum_weight_family_integrals
    simp only [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
    linarith [hsplit]
  have h_loc_17765 : ∑ τ', weight_family_integral sc.n (integer_index_set.b (none, τ')) = weight_family_integral sc.n (integer_index_set.b (none, integer_index_set.τ)) +
      ∑ τ' ∈ Finset.univ.erase integer_index_set.τ, weight_family_integral sc.n (integer_index_set.b (some (.inr integer_index_set.j), τ')) := by
    rw [← Finset.add_sum_erase Finset.univ (fun τ' => weight_family_integral sc.n (integer_index_set.b (none, τ')))
      (Finset.mem_univ integer_index_set.τ)]
    congr 1
    refine Finset.sum_congr rfl fun τ' hτ' => ?_
    have h := integer_index_set.eq τ' (Finset.ne_of_mem_erase hτ')
    have hb : integer_index_set.b (none, τ') = integer_index_set.b (some (.inr integer_index_set.j), τ') := by
      funext m μ
      show integer_index_set.fin_100.toNNReal * integer_index_set.a (none, τ') m μ = integer_index_set.fin_100.toNNReal * integer_index_set.a (some (.inr integer_index_set.j), τ') m μ
      rw [h]
    exact congrArg (weight_family_integral sc.n) hb
  have h_loc_17157 : ∑ τ', weight_family_integral sc.n (integer_index_set.b (some (.inr integer_index_set.j), τ')) =
      weight_family_integral sc.n (integer_index_set.b (some (.inr integer_index_set.j), integer_index_set.τ)) +
        ∑ τ' ∈ Finset.univ.erase integer_index_set.τ, weight_family_integral sc.n (integer_index_set.b (some (.inr integer_index_set.j), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun τ' => weight_family_integral sc.n (integer_index_set.b (some (.inr integer_index_set.j), τ')))
      (Finset.mem_univ integer_index_set.τ)).symm
  refine le_of_eq ?_
  linear_combination hi * h_loc_18941 - h_loc_21739 - h_loc_20863 + hi * h_loc_17765 - hi * h_loc_17157

end com_125.Field.Quantitative_1.MeasureScaleEstimates
