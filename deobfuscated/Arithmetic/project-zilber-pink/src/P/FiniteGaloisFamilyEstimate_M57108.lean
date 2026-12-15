module
public import P.FieldRangeLeOfRatiosGenerate_M87003
public import P.ProfileComparisonSelfLe_M45505

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition.IntegerRingMeasures.FieldCounting

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition.IntegerRingMeasures

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : PadicComplexValuation L}
  (D : Data_1 w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p)

theorem finite_galois_family_estimate (i : Option (σ₀ ⊕ Unit) × (L ≃ₐ[ℚ] L)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (D.integer_index_set.b i m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ : 0 < g.β := g.beta_condition
  set K : ℝ := (D.integer_index_set.fin_100.toNNReal : ℝ) with hK
  have hK0 : 0 ≤ K := NNReal.coe_nonneg _
  have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ : ℝ => K / g.β)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hmeas : Measurable fun μ : ℝ => (D.integer_index_set.b i m μ : ℝ) / μ :=
    ((measurable_const.mul ((D.integer_index_set.concatenate_intervals i).1 m)).coe_nnreal_real).div measurable_id
  refine (hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)).integrableOn
  have h_mem_1078 : (D.integer_index_set.b i m μ : ℝ) = K * D.integer_index_set.a i m μ := by simp [NumberFieldScaleData.b, hK]
  by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_div]
    have hμ0 : 0 < μ := lt_trans hβ hμ.1
    rw [abs_of_pos hμ0, abs_of_nonneg (NNReal.coe_nonneg _), div_le_div_iff₀ hμ0 hβ, h_mem_1078]
    have harnack_imaginary_part : (D.integer_index_set.a i m μ : ℝ) ≤ 1 := by exact_mod_cast D.integer_index_set.le_one i m μ
    have ha0 : (0 : ℝ) ≤ D.integer_index_set.a i m μ := NNReal.coe_nonneg _
    have h1 : (D.integer_index_set.a i m μ : ℝ) * g.β ≤ 1 * μ := mul_le_mul harnack_imaginary_part hμ.1.le hβ.le zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left h1 hK0]
  · have h0 : D.integer_index_set.a i m μ = 0 := g.profile_zero_outside_interval (D.integer_index_set.scaled_pair_bound i) m hμ
    rw [h_mem_1078, h0, NNReal.coe_zero, mul_zero, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => div_nonneg hK0 hβ.le) _

theorem weighted_integral_bound_1 (i : Option (σ₀ ⊕ Unit) × (L ≃ₐ[ℚ] L)) :
    weight_family_integral sc.n (D.integer_index_set.b i) = D.integer_index_set.fin_100 * weight_family_integral sc.n (D.integer_index_set.a i) := by
  have h_le_7560 : 0 ≤ D.integer_index_set.fin_100 := le_trans g.beta_condition.le D.integer_index_set.beta_le_mul
  unfold weight_family_integral
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
  simp only [NumberFieldScaleData.b, NNReal.coe_mul, Real.coe_toNNReal _ h_le_7560]
  ring

theorem sum_weighted_integrals_le (A : Finset (σ₀ ⊕ Unit)) :
    D.integer_index_set.map_111 D.lo A = D.lo * ∑ τ', weight_family_integral sc.n (D.integer_index_set.b (none, τ')) +
      D.lo * ∑ γ ∈ A, ∑ τ', weight_family_integral sc.n (D.integer_index_set.b (some γ, τ')) := by
  classical
  have hd : ∀ m μ, ((D.integer_index_set.b (none, D.integer_index_set.τ) m μ : ℝ) - D.integer_index_set.b (some (.inr D.integer_index_set.j), D.integer_index_set.τ) m μ) ≠ 0 →
      D.lo ≤ μ := by
    intro m μ h
    refine (D.exists_group_factorization m μ fun h' => h ?_).1
    simp only [NumberFieldScaleData.b, NNReal.coe_mul]
    rw [← mul_sub, h', mul_zero]
  have h_loc_11894 : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((D.integer_index_set.b (none, D.integer_index_set.τ) m μ : ℝ) - D.integer_index_set.b (some (.inr D.integer_index_set.j), D.integer_index_set.τ) m μ) * min D.lo μ / μ) =
      D.lo * (weight_family_integral sc.n (D.integer_index_set.b (none, D.integer_index_set.τ)) - weight_family_integral sc.n (D.integer_index_set.b (some (.inr D.integer_index_set.j), D.integer_index_set.τ))) := by
    unfold weight_family_integral
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_sub (finite_galois_family_estimate D _ m) (finite_galois_family_estimate D _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
    rw [← sub_div]
    by_cases h : ((D.integer_index_set.b (none, D.integer_index_set.τ) m μ : ℝ) - D.integer_index_set.b (some (.inr D.integer_index_set.j), D.integer_index_set.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div, mul_zero]
    · rw [min_eq_left (hd m μ h)]
      ring
  have hb : ∀ τ', τ' ≠ D.integer_index_set.τ → D.integer_index_set.b (none, τ') = D.integer_index_set.b (some (.inr D.integer_index_set.j), τ') := fun τ' h => by
    funext m μ
    show D.integer_index_set.fin_100.toNNReal * D.integer_index_set.a (none, τ') m μ = D.integer_index_set.fin_100.toNNReal * D.integer_index_set.a (some (.inr D.integer_index_set.j), τ') m μ
    rw [D.integer_index_set.eq τ' h]
  have h_loc_17765 : ∑ τ', weight_family_integral sc.n (D.integer_index_set.b (none, τ')) = weight_family_integral sc.n (D.integer_index_set.b (none, D.integer_index_set.τ)) +
      ∑ τ' ∈ Finset.univ.erase D.integer_index_set.τ, weight_family_integral sc.n (D.integer_index_set.b (some (.inr D.integer_index_set.j), τ')) := by
    rw [← Finset.add_sum_erase Finset.univ (fun τ' => weight_family_integral sc.n (D.integer_index_set.b (none, τ')))
      (Finset.mem_univ D.integer_index_set.τ)]
    congr 1
    exact Finset.sum_congr rfl fun τ' hτ' => by rw [hb τ' (Finset.ne_of_mem_erase hτ')]
  have h_loc_17157 : ∑ τ', weight_family_integral sc.n (D.integer_index_set.b (some (.inr D.integer_index_set.j), τ')) =
      weight_family_integral sc.n (D.integer_index_set.b (some (.inr D.integer_index_set.j), D.integer_index_set.τ)) +
        ∑ τ' ∈ Finset.univ.erase D.integer_index_set.τ, weight_family_integral sc.n (D.integer_index_set.b (some (.inr D.integer_index_set.j), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun τ' => weight_family_integral sc.n (D.integer_index_set.b (some (.inr D.integer_index_set.j), τ')))
      (Finset.mem_univ D.integer_index_set.τ)).symm
  unfold NumberFieldScaleData.map_111
  rw [h_loc_11894]
  linear_combination D.lo * h_loc_17157 - D.lo * h_loc_17765

theorem integer_index_weight_bound : D.integer_index_set.map_111 D.lo (Finset.univ.map Function.Embedding.inl) = D.lo * D.integer_index_set.fin_100 * D.mem_span_variables_of_constant_coeff_zero := by
  rw [sum_weighted_integrals_le, Finset.sum_map]
  simp only [Function.Embedding.inl_apply, weighted_integral_bound_1, ← Finset.mul_sum]
  unfold Data_1.mem_span_variables_of_constant_coeff_zero Data_1.measure_constant_1
  ring

theorem filtration_empty : D.integer_index_set.map_111 D.lo ∅ = D.lo * D.integer_index_set.fin_100 * D.measure_constant_1 := by
  rw [sum_weighted_integrals_le]
  simp only [Finset.sum_empty, mul_zero, add_zero, weighted_integral_bound_1, ← Finset.mul_sum]
  unfold Data_1.measure_constant_1
  ring

end com_125.Field.Quantitative_1.subspace_bound_condition.IntegerRingMeasures.FieldCounting
