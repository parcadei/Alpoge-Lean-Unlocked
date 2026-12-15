module
public import P.FieldRangeLeOfRatiosGenerate_M97185
public import P.WeightedMatrixConditionResidue_M40657
public import P.ProfileComparisonSelfLe_M45505

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisAction.ContinuousFieldMaps

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125 com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.GaloisAction

theorem integrable_on_profile_div {g : FiniteSetWithZeroAndFinset} {a : ℕ → ℝ → ℝ≥0} (ht : g.is_ball_bound a)
    (h1 : ∀ m μ, a m μ ≤ 1) (hm : ∀ m, Measurable (a m)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (a m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ := g.beta_condition
  set u : ℝ → ℝ := (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ => μ⁻¹ with hu
  have hu_int : IntegrableOn u (Set.Ioi 0) := by
    have : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))) := by
      have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β (g.β * Real.exp (g.K * g.η))) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (this.integrable_indicator measurableSet_Ioc).integrableOn
  have hf_meas : Measurable fun μ : ℝ => (a m μ : ℝ) / μ := by
    have := hm m
    fun_prop
  refine Integrable.mono' hu_int hf_meas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
  have hμ0 : (0 : ℝ) < μ := hμ
  have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 hμ0.le)]
  by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [hu, Set.indicator_of_mem hI]
    have h_loc_21736 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
    rw [div_eq_mul_inv]
    have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ0.le
    nlinarith
  · rw [hu, Set.indicator_of_notMem hI, g.profile_zero_outside_interval ht m hI]
    simp

theorem weight_family_integral_smul (n : ℕ) {A : ℝ} (hA : 0 ≤ A) (a : ℕ → ℝ → ℝ≥0) :
    weight_family_integral n (fun m μ => A.toNNReal * a m μ) = A * weight_family_integral n a := by
  unfold weight_family_integral
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hA, mul_div_assoc]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C]
  {cp : LocallyPermutationInducedMap w.toExt} {p : PadicComplexValuation L}
  {S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p} (D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S)

theorem filtration_empty (t : ℝ) (exc_101 : 0 ≤ t) (ht : t ≤ D.lo) : D.integer_index_set.map_111 t ∅ = t * D.integer_index_set.fin_100 * D.measure_constant_1 := by
  have h_measurable_7 : 0 ≤ D.integer_index_set.fin_100 := le_trans g.beta_condition.le D.integer_index_set.beta_le_mul
  have hint : ∀ i m, IntegrableOn (fun μ : ℝ => (D.integer_index_set.a i m μ : ℝ) / μ) (Set.Ioi 0) := fun i m =>
    integrable_on_profile_div (D.integer_index_set.scaled_pair_bound i) (D.integer_index_set.le_one i) (D.integer_index_set.concatenate_intervals i).1 m
  have h_loc_11894 : ∀ m, (∫ μ in Set.Ioi (0 : ℝ),
      ((D.integer_index_set.b (none, D.integer_index_set.τ) m μ : ℝ) - D.integer_index_set.b (some (.inr D.integer_index_set.j), D.integer_index_set.τ) m μ) * min t μ / μ) =
      t * D.integer_index_set.fin_100 * ((∫ μ in Set.Ioi (0 : ℝ), (D.integer_index_set.a (none, D.integer_index_set.τ) m μ : ℝ) / μ) -
        ∫ μ in Set.Ioi (0 : ℝ), (D.integer_index_set.a (some (.inr D.integer_index_set.j), D.integer_index_set.τ) m μ : ℝ) / μ) := by
    intro m
    rw [← integral_sub (hint _ m) (hint _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    simp only [NumberFieldScaleData.b, NNReal.coe_mul, Real.coe_toNNReal _ h_measurable_7]
    by_cases hd : (D.integer_index_set.a (none, D.integer_index_set.τ) m μ : ℝ) - D.integer_index_set.a (some (.inr D.integer_index_set.j), D.integer_index_set.τ) m μ = 0
    · rw [sub_eq_zero.mp hd]
      ring
    · rw [min_eq_left (le_trans ht (D.exists_group_factorization m μ hd).1)]
      ring
  have hsum : (∑ m ∈ Finset.range sc.n, ∫ μ in Set.Ioi (0 : ℝ),
      ((D.integer_index_set.b (none, D.integer_index_set.τ) m μ : ℝ) - D.integer_index_set.b (some (.inr D.integer_index_set.j), D.integer_index_set.τ) m μ) * min t μ / μ) =
      t * D.integer_index_set.fin_100 * (weight_family_integral sc.n (D.integer_index_set.a (none, D.integer_index_set.τ)) -
        weight_family_integral sc.n (D.integer_index_set.a (some (.inr D.integer_index_set.j), D.integer_index_set.τ))) := by
    rw [Finset.sum_congr rfl fun m _ => h_loc_11894 m, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rfl
  have hdiff : ∑ τ', (weight_family_integral sc.n (D.integer_index_set.a (some (.inr D.integer_index_set.j), τ')) - weight_family_integral sc.n (D.integer_index_set.a (none, τ'))) =
      weight_family_integral sc.n (D.integer_index_set.a (some (.inr D.integer_index_set.j), D.integer_index_set.τ)) - weight_family_integral sc.n (D.integer_index_set.a (none, D.integer_index_set.τ)) :=
    Finset.sum_eq_single D.integer_index_set.τ (fun τ' _ h => by simp [D.integer_index_set.eq τ' h])
      (fun h => absurd (Finset.mem_univ _) h)
  rw [Finset.sum_sub_distrib] at hdiff
  have h_loc_18941 : ∀ i, weight_family_integral sc.n (D.integer_index_set.b i) = D.integer_index_set.fin_100 * weight_family_integral sc.n (D.integer_index_set.a i) := fun i =>
    weight_family_integral_smul sc.n h_measurable_7 (D.integer_index_set.a i)
  unfold NumberFieldScaleData.map_111 ResidueMeasureParameters.measure_constant_1
  rw [hsum, Finset.sum_empty, mul_zero, add_zero]
  simp only [h_loc_18941]
  rw [← Finset.mul_sum]
  linear_combination t * D.integer_index_set.fin_100 * hdiff

end ExtendedRiemannHypothesis_1.GaloisAction.ContinuousFieldMaps
