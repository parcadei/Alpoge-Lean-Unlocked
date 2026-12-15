module

public import P.EvalSumElimEqAlgebraMapMul_M09839
public import P.FiniteMeasureScaleBounds_M03453
public import P.RootCertificateAffineRelations_M94009
public import P.FiniteBallEstimate_M71805
public import P.PairingResidueWeights_M05742
public import P.ConeDistanceSqEqSum_M58749
public import P.HomogeneousSpanEqCoreRelation_M55048
public import P.AuxiliaryParameterLeQuarter_M10284
public import P.PrimeConeSummability_M96020
public import P.ExistsExponentialCountingParameters_M58306

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate.IntegralMajorant
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1 ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate

namespace ExponentialMeasurability

theorem nonnegative_family_of_degree_le {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound m a) (hmn : m ≤ n) : nonnegative_function_family_bound n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun k hk => ha.2.2.2 k (hmn.trans hk)⟩

def exists_smooth_cutoff_ball (h η : ℝ) (r : ℕ) (k₀ : ℤ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  if j < r then (scale_window h η k₀).indicator (fun _ => Real.toNNReal (10 * η)) μ else 0

theorem measurable_set_scale_window (h η : ℝ) (k₀ : ℤ) : MeasurableSet (scale_window h η k₀) := by
  have : scale_window h η k₀ = Set.Ioc (h * Real.exp (k₀ * η)) (h * Real.exp (integer_threshold η * η)) := by
    ext μ; rfl
  rw [this]
  exact measurableSet_Ioc

theorem cutoff_nonnegative_family_bound (h η : ℝ) {r n : ℕ} (k₀ : ℤ) (hrn : r ≤ n) : nonnegative_function_family_bound n (exists_smooth_cutoff_ball h η r k₀) := by
  refine ⟨fun j => ?_, ⟨Real.toNNReal (10 * η), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold exists_smooth_cutoff_ball
    split_ifs
    · exact (measurable_const.indicator (measurable_set_scale_window h η k₀))
    · exact measurable_const
  · unfold exists_smooth_cutoff_ball
    split_ifs
    · exact Set.indicator_le_self' (fun _ _ => by positivity) μ
    · positivity
  · unfold exists_smooth_cutoff_ball
    by_cases h1 : j + 1 < r
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]; positivity
  · funext μ
    unfold exists_smooth_cutoff_ball
    rw [if_neg (by omega)]
    rfl

theorem scale_window_measure_le (p : ℕ) [Fact p.Prime] {h η Θ : ℝ} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η)
    (hΘ : Real.exp (-(k₀ * η)) ≤ Θ) (h_le_5806 : 1 ≤ Θ) :
    (rea_101 p).real (scale_window h η k₀) ≤ Real.log 2 + η + Real.log Θ := by
  set A := h * Real.exp (k₀ * η) with hA
  set B := h * Real.exp (integer_threshold η * η) with hB
  have h_ne_zero_861 : 0 < A := by positivity
  have h_le_3767 : 0 < Θ := lt_of_lt_of_le (Real.exp_pos _) hΘ
  have h_loc_6797 : -(k₀ * η) ≤ Real.log Θ := by
    have := Real.log_le_log (Real.exp_pos _) hΘ
    rwa [Real.log_exp] at this
  have hk : (integer_threshold η : ℝ) * η < Real.log 2 + η := by
    have h1 : (integer_threshold η : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
    have h2 := mul_lt_mul_of_pos_right h1 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    exact h2
  have hsub : scale_window h η k₀ ⊆ Set.Icc A B := fun μ hμ => ⟨hμ.1.le, hμ.2⟩
  have hfin : rea_101 p (Set.Icc A B) ≠ ⊤ := measure_ne_top _ _
  have hmono : (rea_101 p).real (scale_window h η k₀) ≤ (rea_101 p).real (Set.Icc A B) :=
    measureReal_mono hsub hfin
  by_cases hAB : A ≤ B
  · have hI := com_125.ArithmeticAverages_1.real_line_measure_icc_le_log p h_ne_zero_861 hAB
    have exh_100 : Real.log (B / A) = (integer_threshold η : ℝ) * η - k₀ * η := by
      rw [hA, hB, mul_div_mul_left _ _ hh.ne', ← Real.exp_sub, Real.log_exp]
    have hr : (rea_101 p).real (Set.Icc A B) ≤ Real.log (B / A) := by
      have hnn : 0 ≤ Real.log (B / A) := Real.log_nonneg ((one_le_div h_ne_zero_861).2 hAB)
      rw [measureReal_def]
      calc ((rea_101 p) (Set.Icc A B)).toReal ≤ (ENNReal.ofReal (Real.log (B / A))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
        _ = Real.log (B / A) := ENNReal.toReal_ofReal hnn
    linarith
  · push_neg at hAB
    have hempty : scale_window h η k₀ = ∅ := by
      ext μ
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hμ
      have := lt_of_lt_of_le hμ.1 hμ.2
      linarith
    rw [hempty, measureReal_empty]
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 ≤ Real.log Θ := Real.log_nonneg h_le_5806
    linarith

theorem cutoff_distance_sq_le (p : ℕ) [Fact p.Prime] {n : ℕ} (a : ℕ → ℝ → ℝ≥0) {h η : ℝ} {r : ℕ} {k₀ : ℤ}
    (hη : 0 < η) (hrn : r ≤ n) :
    com_125.Cone.subspace_comparison p n (a + exists_smooth_cutoff_ball h η r k₀) a ≤ r * ((10 * η) ^ 2 * (rea_101 p).real (scale_window h η k₀)) := by
  unfold com_125.Cone.subspace_comparison
  have h_loc_5629 : ∀ m ∈ Finset.range n, Ari_102.Pri_101.summable_on_cone_of_polynomial_bound p (com_125.mat_100 p ((a + exists_smooth_cutoff_ball h η r k₀) m)) (com_125.mat_100 p (a m)) ≤
      if m < r then (10 * η) ^ 2 * (rea_101 p).real (scale_window h η k₀) else 0 := by
    intro m _
    set c : ℝ := if m < r then (10 * η) ^ 2 else 0 with hc
    have hc0 : 0 ≤ c := by rw [hc]; split_ifs <;> positivity
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ μ, (((com_125.mat_100 p ((a + exists_smooth_cutoff_ball h η r k₀) m)) μ : ℝ) - (com_125.mat_100 p (a m)) μ) ^ 2 ≤
        (scale_window h η k₀).indicator (fun _ => c) μ := by
      intro μ
      by_cases h_loc_18809 : μ ∈ Ari_102.Pri_101.ima_100 p
      · have e1 : com_125.mat_100 p ((a + exists_smooth_cutoff_ball h η r k₀) m) μ = a m μ + exists_smooth_cutoff_ball h η r k₀ m μ := by
          simp [com_125.mat_100, Set.indicator_apply, h_loc_18809]
        have e2 : com_125.mat_100 p (a m) μ = a m μ := by simp [com_125.mat_100, Set.indicator_apply, h_loc_18809]
        rw [e1, e2]
        push_cast
        rw [add_sub_cancel_left]
        by_cases hw : μ ∈ scale_window h η k₀
        · by_cases hm : m < r
          · simp [exists_smooth_cutoff_ball, hm, hw, Set.indicator_apply, hc, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 10 * η)]
          · simp [exists_smooth_cutoff_ball, hm, hw, Set.indicator_apply, hc]
        · simp [exists_smooth_cutoff_ball, hw, Set.indicator_apply]
      · have e1 : com_125.mat_100 p ((a + exists_smooth_cutoff_ball h η r k₀) m) μ = 0 := by simp [com_125.mat_100, Set.indicator_apply, h_loc_18809]
        have e2 : com_125.mat_100 p (a m) μ = 0 := by simp [com_125.mat_100, Set.indicator_apply, h_loc_18809]
        rw [e1, e2]
        simp only [NNReal.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow]
        exact Set.indicator_nonneg (fun _ _ => hc0) μ
    unfold Ari_102.Pri_101.summable_on_cone_of_polynomial_bound
    have hint : Integrable (fun μ => (scale_window h η k₀).indicator (fun _ => c) μ) (rea_101 p) :=
      (integrable_const c).indicator (measurable_set_scale_window h η k₀)
    have hle := integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall exists_ad_nilpotent_eigenvector_of_row_pairings)
    rw [integral_indicator_const _ (measurable_set_scale_window h η k₀), smul_eq_mul] at hle
    refine hle.trans ?_
    rw [hc]
    split_ifs
    · rw [mul_comm]
    · simp
  calc ∑ m ∈ Finset.range n, Ari_102.Pri_101.summable_on_cone_of_polynomial_bound p (com_125.mat_100 p ((a + exists_smooth_cutoff_ball h η r k₀) m)) (com_125.mat_100 p (a m)) ≤
        ∑ m ∈ Finset.range n, (if m < r then (10 * η) ^ 2 * (rea_101 p).real (scale_window h η k₀) else 0) :=
        Finset.sum_le_sum h_loc_5629
    _ = r * ((10 * η) ^ 2 * (rea_101 p).real (scale_window h η k₀)) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range n).filter (fun m => m < r) = Finset.range r := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end ExponentialMeasurability

open ExponentialMeasurability in
theorem finite_scale_estimate_1 : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ, ∀ E : characteristic_locus → Unit × Fin (coordinates_of_weight_operator β r + 1) → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E →
      dist ((((3 : ℕ) : ℝ≥0) * mem_103 h β r)⁻¹ •
          complex_period_condition.marked_fiber_observable (w := w) P sc.n (fun _ : Unit => weight_sign_order h η β r k₀ i) E (some 0))
        (complex_period_condition.marked_fiber_observable (w := w) P sc.n (fun _ : Unit => fun l => (subset_polynomial h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) l).concatenate_intervals h η) E
          (some 0)) ≤
        10 * η * Real.sqrt (r * Θ * (coordinates_of_weight_operator β r + 1)) := by
  classical
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc hN hR P _ i E hE
  have hh := hN.h_pos
  have hη := hN.inv_sq_pos
  have hβ := hN.beta_condition
  have hr1 := hN.one_le_rank
  have h_le_8172 : η ≤ 1 / 2000 := by have := hN.scale_eq_4; have := hN.beta_le_one_twentieth; linarith
  have h_le_900 : η ≤ 1 / 50 := by linarith
  have h_le_6772 : 20 ≤ Θ := by
    have h1 : 20 ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith [hN.beta_le_one_twentieth]
    linarith [hR.one_div_beta_le]
  have hrn : r ≤ sc.n := hR.r_le
  have h_loc_15115 : 0 ≤ 10 * η * Real.sqrt (r * Θ * (coordinates_of_weight_operator β r + 1)) := by positivity
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · have h0 : ∀ a : Unit → SignOrderData (coordinates_of_weight_operator β r), complex_period_condition.marked_fiber_observable (w := w) P sc.n a E (some 0) = 0 := by
      intro a; unfold complex_period_condition.marked_fiber_observable; simp only [h7, ↓reduceDIte]
    rw [h0, h0]
    change isi_100 _ ≤ _
    rw [MetricCone.gauss_valuation_smul]
    have : isi_100 (0 : (w.core P).W'.M.F) = 0 := dist_self _
    rw [this, mul_zero]
    exact h_loc_15115
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set S := w.sys P h7 with hS
  set Z : characteristic_locus → Fin (coordinates_of_weight_operator β r + 1) → ZMod ((P : ℕ) ^ sc.n) := fun o l => E o ((), l) with h_arg_7554
  have int_109 : siegel_uniformization_1 Z :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv hE (Equiv.arrowCongr (Equiv.punitProd (Fin (coordinates_of_weight_operator β r + 1))) (Equiv.refl _))
  have hT : ∀ a : SignOrderData (coordinates_of_weight_operator β r), complex_period_condition.marked_fiber_observable (w := w) P sc.n (fun _ : Unit => a) E (some 0) =
      optional_residue_weight S sc.n a Z (some 0) := by
    intro a
    unfold complex_period_condition.marked_fiber_observable
    simp only [h7, ↓reduceDIte]
    simp [prime_power_fiber_scaling_finset_sum, box_zero_eq_top, hS, h_arg_7554]
  set s : SignOrderData (coordinates_of_weight_operator β r) := fun l => (subset_polynomial h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) l).concatenate_intervals h η with hs
  set b : SignOrderData (coordinates_of_weight_operator β r) := fun _ => exists_smooth_cutoff_ball h η r k₀ with hb
  have h_loc_23778 : sign_order_condition_1 sc.n s := fun l => nonnegative_family_of_degree_le (ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.finite_ball_estimate _
    (window_affine_relations hN i (Nat.lt_succ_iff.1 l.isLt)) hh hη h_le_900).1 hrn
  have h_loc_2699 : sign_order_condition_1 sc.n b := fun _ => cutoff_nonnegative_family_bound h η k₀ hrn
  have h_loc_22683 : sign_order_condition_1 sc.n (s + b) := fun l => com_125.invariant_set_valuation_extension_condition.nonnegative_family_bound_add_3 (h_loc_23778 l) (h_loc_2699 l)
  have hρ : (0 : ℝ) < (scale_threshold β r : ℝ) := by
    unfold scale_threshold; exact_mod_cast (by omega : 0 < coordinates_of_weight_operator β r + 2 * r)
  have exc_101 : (0 : ℝ) < scale_by_seven_fifths h * scale_threshold β r := by unfold scale_by_seven_fifths; positivity
  set matrix_submodule_bound_combined : ℝ≥0 := ((3 : ℕ) : ℝ≥0) * mem_103 h β r with height_affine_pair_le
  have h_loc_12868 : (matrix_submodule_bound_combined : ℝ) = 3 * (scale_by_seven_fifths h * scale_threshold β r) := by
    rw [height_affine_pair_le, NNReal.coe_mul, mem_103, Real.coe_toNNReal _ exc_101.le]; push_cast; ring
  have h_ne_zero_94 : matrix_submodule_bound_combined ≠ 0 := by
    intro h0
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h0
    simp only [h_loc_12868, NNReal.coe_zero] at this
    linarith
  have hm : weight_sign_order h η β r k₀ i = matrix_submodule_bound_combined • (s + b) := by
    have h_loc_12458 : 0 ≤ 3 * scale_by_seven_fifths h * (scale_threshold β r : ℝ) := by nlinarith [exc_101]
    have h_le_763 : 0 ≤ 30 * scale_by_seven_fifths h * (scale_threshold β r : ℝ) * η := by have := mul_pos exc_101 hη; nlinarith
    have h_le_4658 : 0 ≤ 10 * η := by linarith
    funext l j μ
    apply NNReal.eq
    by_cases hj : j < r <;> by_cases hw : μ ∈ scale_window h η k₀ <;>
      simp [weight_sign_order, hs, hb, exists_smooth_cutoff_ball, hj, hw, Set.indicator_apply, h_loc_12868, max_eq_left h_loc_12458, max_eq_left h_le_763,
        max_eq_left h_le_4658] <;> first | ring1 | exact Or.inl (by ring) | exact Or.inl trivial
  have h_le_4108 : sign_order_condition_1 sc.n (weight_sign_order h η β r k₀ i) := by
    rw [hm]; exact fun l => com_125.PrimeDistribution_7.family_bound_smul (h_loc_22683 l) matrix_submodule_bound_combined
  have hL : matrix_submodule_bound_combined⁻¹ • optional_residue_weight S sc.n (weight_sign_order h η β r k₀ i) Z (some 0) = optional_residue_weight S sc.n (s + b) Z (some 0) := by
    rw [← optional_residue_weight_smul S h_le_4108 matrix_submodule_bound_combined⁻¹ int_109, hm, smul_smul, inv_mul_cancel₀ h_ne_zero_94, one_smul]
  rw [hT, hT, hL]
  have hd := ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ArithmeticMatrixMeasure.cone_distance_sq_eq_sum S int_109 h_loc_22683 h_loc_23778 (some 0)
  have h_mem_156 := scale_window_measure_le (P : ℕ) hh hη hR.exp_le_pow_mul_exp (by linarith)
  have h_lt_858 : Real.log 2 + η + Real.log Θ ≤ Θ := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < Θ)
    have h2 := Real.log_two_lt_d9
    linarith
  have height_bihomogeneous_le : ∀ l, com_125.Cone.subspace_comparison (P : ℕ) sc.n ((s + b) l) (s l) ≤ (r : ℝ) * ((10 * η) ^ 2 * Θ) := by
    intro l
    have h1 : com_125.Cone.subspace_comparison (P : ℕ) sc.n ((s + b) l) (s l) ≤
        r * ((10 * η) ^ 2 * (rea_101 (P : ℕ)).real (scale_window h η k₀)) :=
      cutoff_distance_sq_le (P : ℕ) (s l) hη hrn
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_mem_156.trans h_lt_858) (sq_nonneg _))
      (Nat.cast_nonneg _)
  have hsum : dist (optional_residue_weight S sc.n (s + b) Z (some 0)) (optional_residue_weight S sc.n s Z (some 0)) ^ 2 ≤
      (10 * η) ^ 2 * (r * Θ * (coordinates_of_weight_operator β r + 1)) := by
    rw [hd]
    calc ∑ l, com_125.Cone.subspace_comparison (P : ℕ) sc.n ((s + b) l) (s l) ≤ ∑ _l : Fin (coordinates_of_weight_operator β r + 1), (r : ℝ) * ((10 * η) ^ 2 * Θ) :=
          Finset.sum_le_sum fun l _ => height_bihomogeneous_le l
      _ = (10 * η) ^ 2 * (r * Θ * (coordinates_of_weight_operator β r + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have habs := Real.abs_le_sqrt hsum
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at habs
  exact (le_abs_self _).trans habs

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate.IntegralMajorant
