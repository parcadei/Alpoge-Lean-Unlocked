module

public import P.SeparatedScaleBounds_M23067
public import P.IndependentSumMatrixEstimate_M99878
public import P.ValMono_M81603
public import P.ResidueWeightEqSucc_M71103

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteMeasureSum_1

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [CompleteValuedLattice L]

theorem adic_lifting_of_nonempty (hm : paired_integrals_eq_diagonal L = 1) (x : Mri_100 L) : IsProbabilityMeasure x.exists_computable_theta_level := by
  refine ⟨?_⟩
  have h := Mri_100.measure_real_univ x
  rw [hm, measureReal_def, ENNReal.toReal_eq_one_iff] at h
  exact h

theorem abs_le_ae_of_filtration_level (hm : paired_integrals_eq_diagonal L = 1) {x : Mri_100 L} {M : ℝ} (h : filtration_level_condition x M) :
    ∀ᵐ t ∂x.exists_computable_theta_level, |t| ≤ M := by
  obtain ⟨hlo, hhi⟩ := h
  have h_loc_17028 : x.exists_computable_theta_level (Set.Iio (-M)) = 0 := by
    have e := Mri_100.measure_below_eq_total_sub_step x (-M)
    rw [hlo, show val (⊤ : L) = paired_integrals_eq_diagonal L from rfl, sub_self] at e
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 e
  have h_gt_1 : ∀ a > M, x.exists_computable_theta_level (Set.Ici a) = 0 := by
    intro a ha
    have e := Mri_100.measure_ici_eq_step x a
    rw [hhi a ha, CompleteValuedLattice.val_bot] at e
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 e
  have h_integrable_46 : x.exists_computable_theta_level (Set.Ioi M) = 0 := by
    have hU : Set.Ioi M = ⋃ n : ℕ, Set.Ici (M + 1 / ((n : ℝ) + 1)) := by
      ext t
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hU]
    exact measure_iUnion_null fun n => h_gt_1 _ (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) (measure_union_null h_loc_17028 h_integrable_46)
  simp only [Set.mem_setOf_eq, not_le] at ht
  rcases lt_abs.1 ht with h' | h'
  · exact Or.inr h'
  · exact Or.inl (show t < -M by linarith)

theorem integral_theta_level_eq_action (x : Mri_100 L) : ∫ t, t ∂x.exists_computable_theta_level = x.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [Mri_100.eq_integral_fst x x, ← Mri_100.map_fst_joint_measure x x,
    integral_map measurable_fst.aemeasurable measurable_id'.aestronglyMeasurable]

theorem dist_prime_approximation_sq_bound (hm : paired_integrals_eq_diagonal L = 1) {x : Mri_100 L} {M s K : ℝ} (hM : filtration_level_condition x M) (hs : 0 < s)
    (hp : ∫ t, Real.exp (s * t) ∂x.exists_computable_theta_level ≤ K) (hn : ∫ t, Real.exp (-s * t) ∂x.exists_computable_theta_level ≤ K) (T : ℝ≥0) :
    dist x (x.prime_weight_bound_of_uniform_estimate T) ^ 2 ≤ M ^ 2 * (2 * K * Real.exp (-(s * T))) := by
  haveI := adic_lifting_of_nonempty hm x
  have noe_100 := abs_le_ae_of_filtration_level hm hM
  rw [Mri_100.dist_truncate_sq]
  have hT : (0 : ℝ) ≤ T := T.2
  have h_loc_7060 : ∀ r : ℝ, Integrable (fun a : ℝ => Real.exp (r * a)) x.exists_computable_theta_level := fun r =>
    (integrable_const (Real.exp (|r| * M))).mono'
      (by fun_prop : Measurable fun a : ℝ => Real.exp (r * a)).aestronglyMeasurable (by
        filter_upwards [noe_100] with a ha
        rw [Real.norm_eq_abs, Real.abs_exp]
        refine Real.exp_le_exp.2 (le_trans (le_abs_self _) ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ha (abs_nonneg r))
  have hL : Integrable (fun a : ℝ => (max (|a| - (T : ℝ)) 0) ^ 2) x.exists_computable_theta_level :=
    (integrable_const (M ^ 2)).mono' (by fun_prop : Measurable fun a : ℝ => (max (|a| - (T : ℝ)) 0) ^ 2).aestronglyMeasurable (by
      filter_upwards [noe_100] with a ha
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le (by linarith [abs_nonneg a]) (le_trans (abs_nonneg a) ha)) 2)
  have hlo_102 : ∀ᵐ a ∂x.exists_computable_theta_level, (max (|a| - (T : ℝ)) 0) ^ 2 ≤
      M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by
    filter_upwards [noe_100] with a ha
    rcases le_or_gt (|a|) (T : ℝ) with h | h
    · rw [max_eq_right (by linarith)]
      have : 0 ≤ M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by positivity
      simpa using this
    · rw [max_eq_left (by linarith)]
      have h0 : 0 ≤ |a| - (T : ℝ) := by linarith
      have h1 : (|a| - (T : ℝ)) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
      have he : Real.exp (s * |a|) ≤ Real.exp (s * a) + Real.exp (-s * a) := by
        rcases le_total 0 a with h' | h'
        · rw [abs_of_nonneg h']
          linarith [Real.exp_pos (-s * a)]
        · rw [abs_of_nonpos h', show s * -a = -s * a by ring]
          linarith [Real.exp_pos (s * a)]
      have h2 : 1 ≤ Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by
        calc (1 : ℝ) ≤ Real.exp (-(s * T)) * Real.exp (s * |a|) := by
              rw [← Real.exp_add]
              exact Real.one_le_exp (by nlinarith)
          _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg M)
      rw [mul_one] at h3
      linarith [h1, h3, show M ^ 2 * (Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a))) =
        M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) by ring]
  calc ∫ a, (max (|a| - (T : ℝ)) 0) ^ 2 ∂x.exists_computable_theta_level
        ≤ ∫ a, M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) ∂x.exists_computable_theta_level :=
          integral_mono_ae hL (((h_loc_7060 s).add (h_loc_7060 (-s))).const_mul _) hlo_102
    _ = M ^ 2 * Real.exp (-(s * T)) * (∫ a, Real.exp (s * a) ∂x.exists_computable_theta_level + ∫ a, Real.exp (-s * a) ∂x.exists_computable_theta_level) := by
          rw [integral_const_mul, integral_add (h_loc_7060 s) (h_loc_7060 (-s))]
    _ ≤ M ^ 2 * Real.exp (-(s * T)) * (K + K) :=
          mul_le_mul_of_nonneg_left (add_le_add hp hn) (by positivity)
    _ = M ^ 2 * (2 * K * Real.exp (-(s * T))) := by ring

end ExtendedRiemannHypothesis_1.FiniteMeasureSum_1
