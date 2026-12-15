module
public import P.MeasurableSetBallInterval_M31058

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace com_125

open com_125.ValuativeRankOneBounds

section
variable {κ : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA is_term_binary_apply : ℕ → ℕ}

theorem projector_mem_unit_interval_1 (A α : ℕ) (x : ℝ) : 0 ≤ conjugate_projector_intertwining A α x ∧ conjugate_projector_intertwining A α x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem projector_zero_1 (A α : ℕ) : conjugate_projector_intertwining A α 0 = 0 := by
  unfold conjugate_projector_intertwining
  have : (A : ℝ) * 0 - α ≤ 0 := by simp
  rw [max_eq_right this, min_eq_right zero_le_one]

theorem ball_scale_bound_pos_1 (g : FiniteSetWithZeroAndFinset) (L : ℕ) : 0 < g.ball_scale_bound L := by
  unfold FiniteSetWithZeroAndFinset.ball_scale_bound FiniteSetWithZeroAndFinset.finite_ball_bound
  exact mul_pos g.beta_condition (Real.exp_pos _)

theorem initial_error_le_tail_integral (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd)
    (hT : FiniteBallScaleParameters g L m (2 ^ h) k wd r iA is_term_binary_apply) (hE : finite_ball_bound_condition g L m h ℓ wd iA is_term_binary_apply)
    (α a : Fin (2 ^ h)) :
    binary_scale_weight hT ℓ α a 0 ≤ ∫ μ in Set.Ioi (g.ball_scale_bound L),
      (conjugate_projector_intertwining (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (ball_weight_function g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ := by
  have hj := ball_scale_bound_pos_1 g L
  set Q : ℝ → ℝ := fun μ => (conjugate_projector_intertwining (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (ball_weight_function g L m ℓ wd μ) -
      if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ with hQ
  set F : ℝ → ℝ := fun μ =>
    ((tower_error_profile m (2 ^ h) k wd (r α) (ball_weight_function g L m ℓ wd) (tower_constants_at hT α a α.isLt) α a 0 μ : ℝ) -
      ((tower_constants_at hT α a α.isLt).measure_profile (iA α) 0 μ : ℝ)) ^ 2 / μ with hF
  have par_101 : 2 ≤ m := by
    have abv_100 := hR.m_ge
    have : (2 : ℝ) ≤ m := le_trans (by norm_num) abv_100
    exact_mod_cast this
  have hℓ : 1 ≤ ℓ := le_trans (by norm_num) hR.log_bound_3
  have h_loc_18223 : 0 < wd := hT.coordinate_weight_pos_1
  have hei_109 : ∫ μ in Set.Ioi (0 : ℝ), F μ = ∫ μ in Set.Ioi (g.ball_scale_bound L), F μ := by
    have e1 : ∫ μ in Set.Ioi (0 : ℝ), F μ = ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioi (g.ball_scale_bound L)).indicator F μ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro μ hμ
      by_cases h_loc_6509 : g.ball_scale_bound L < μ
      · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h_loc_6509)]
      · rw [Set.indicator_of_notMem (fun h' => h_loc_6509 (Set.mem_Ioi.1 h'))]
        simp only [hF]
        rw [tower_error_profile_bound hR hT hE α a 0 hμ (not_lt.1 h_loc_6509)]
        simp
    rw [e1, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.2 (Set.Ioi_subset_Ioi hj.le)]
  set R : ℝ := max (2 * ((m : ℝ) * wd)) (g.β * Real.exp (iA α * g.η)) with hR'
  have h_loc_24846 : ∀ μ, R < μ → Q μ = 0 := by
    intro μ hμ
    have h1 : 2 * ((m : ℝ) * wd) < μ := lt_of_le_of_lt (le_max_left _ _) hμ
    have h2 : ¬ μ ≤ g.β * Real.exp (iA α * g.η) := not_le.2 (lt_of_le_of_lt (le_max_right _ _) hμ)
    simp only [hQ, ball_weight_eq_zero_of_gt par_101 hℓ h_loc_18223 h1, projector_zero_1, if_neg h2]
    simp
  have h_measurable_5 : Measurable Q := by
    have hφ := measurable_ball_weight g L m ℓ wd
    have h_loc_17243 : Measurable fun μ => conjugate_projector_intertwining (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (ball_weight_function g L m ℓ wd μ) := by
      unfold conjugate_projector_intertwining
      fun_prop
    have hind : Measurable fun μ : ℝ => if μ ≤ g.β * Real.exp (iA α * g.η) then (1 : ℝ) else 0 :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    exact ((h_loc_17243.sub hind).pow_const 2).div measurable_id
  have h_le_1333 : IntegrableOn Q (Set.Ioi (g.ball_scale_bound L)) := by
    have h_loc_9674 : g.ball_scale_bound L ≤ R := by
      have e1 : g.ball_scale_bound L ≤ 2 * ((m : ℝ) * wd) := by
        have hw := hR.half_le_step
        have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
        have hp : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ hm1
        have e0 : g.ball_scale_bound L ≤ wd := le_trans (le_mul_of_one_le_right hj.le hp) hw
        nlinarith
      exact le_trans e1 (le_max_left _ _)
    rw [← Set.Ioc_union_Ioi_eq_Ioi h_loc_9674]
    refine IntegrableOn.union ?_ ?_
    · refine Measure.integrableOn_of_bounded (M := (g.ball_scale_bound L)⁻¹) ?_ h_measurable_5.aestronglyMeasurable ?_
      · rw [Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top
      · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
        have hμ0 : 0 < μ := lt_trans hj hμ.1
        have hl := projector_mem_unit_interval_1 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (ball_weight_function g L m ℓ wd μ)
        have hsq : (conjugate_projector_intertwining (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (ball_weight_function g L m ℓ wd μ) -
            if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 ≤ 1 := by
          split_ifs <;> nlinarith [hl.1, hl.2]
        have h_loc_10099 : 0 ≤ Q μ := div_nonneg (sq_nonneg _) hμ0.le
        rw [Real.norm_eq_abs, abs_of_nonneg h_loc_10099]
        calc Q μ ≤ 1 / μ := div_le_div_of_nonneg_right hsq hμ0.le
          _ ≤ (g.ball_scale_bound L)⁻¹ := by
            rw [one_div]
            exact inv_anti₀ hj hμ.1.le
    · refine (integrableOn_zero).congr_fun (fun μ hμ => (h_loc_24846 μ hμ).symm) measurableSet_Ioi
  rw [show binary_scale_weight hT ℓ α a 0 = ∫ μ in Set.Ioi (0 : ℝ), F μ from rfl, hei_109]
  refine integral_mono_of_nonneg ?_ h_le_1333 ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    exact div_nonneg (sq_nonneg _) (lt_trans hj hμ).le
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := lt_trans hj hμ
    exact div_le_div_of_nonneg_right (tower_error_above_scale hR hT hE α a hμ) hμ0.le

theorem tower_scale_error_le (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) :
    (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) +
        (2 : ℝ) ^ h * (m * (Real.log ((m : ℝ) * wd / g.ball_scale_bound L) + 1) +
          (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hm
  have hA : (m : ℝ) ^ 6 ≤ 2 ^ h := hR.le_auxiliary_bound
  have hA2 : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hR.generated_subring_le
  have hη : g.η ≤ ((m : ℝ) ^ 40)⁻¹ := hR.scale_eq_4
  have hlt_103 : 0 < g.η := g.inv_sq_pos
  have hX : Real.log ((m : ℝ) * wd / g.ball_scale_bound L) ≤ (m : ℝ) / 24 := hR.log_width_ratio_le
  have neg_three_quarters_lt_im : (2 : ℝ) ≤ (m : ℝ) ^ 34 :=
    le_trans (le_trans (by norm_num) hm) (le_self_pow₀ (by linarith) (by norm_num))
  have ten_101 : 2 * (m : ℝ) ^ 6 * ((m : ℝ) ^ 40)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    have e : (m : ℝ) ^ 40 = (m : ℝ) ^ 34 * (m : ℝ) ^ 6 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right neg_three_quarters_lt_im (by positivity)
  have par_101 : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (m : ℝ) ^ 2 * (m : ℝ) ^ 4 = (m : ℝ) ^ 6 := by ring
      _ ≤ 2 ^ h := hA
  generalize (2 : ℝ) ^ h = A at *
  generalize Real.log ((m : ℝ) * wd / g.ball_scale_bound L) = X at *
  have h_ne_zero_1198 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have h_loc_6938 : A * g.η ≤ 1 :=
    le_trans (mul_le_mul hA2 hη hlt_103.le (by positivity)) ten_101
  have h_le_4565 : 0 ≤ A * g.η := by positivity
  have h1 : A * g.η * ((m : ℝ) / 8 + 3) ≤ (m : ℝ) / 8 + 3 := by
    have : 0 ≤ (m : ℝ) / 8 + 3 := by positivity
    nlinarith
  have hXm : (m : ℝ) * (X + 1) ≤ m * ((m : ℝ) / 24 + 1) := mul_le_mul_of_nonneg_left (by linarith) hm0.le
  have combine_arithmetic_bounds : 2 + 2 * A * g.η + ((m : ℝ) * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3)) ≤ (m : ℝ) ^ 2 / 2 := by
    nlinarith
  calc A * (2 + 2 * A * g.η) + A * (m * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3))
      = A * (2 + 2 * A * g.η + ((m : ℝ) * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3))) := by ring
    _ ≤ A * ((m : ℝ) ^ 2 / 2) := mul_le_mul_of_nonneg_left combine_arithmetic_bounds h_ne_zero_1198.le
    _ ≤ A * (A * ((m : ℝ) ^ 4)⁻¹ / 2) := by
        apply mul_le_mul_of_nonneg_left _ h_ne_zero_1198.le
        linarith
    _ = A ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by ring

theorem dyadic_integral_sum_bound (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd)
    (hT : FiniteBallScaleParameters g L m (2 ^ h) k wd r iA is_term_binary_apply) (hE : finite_ball_bound_condition g L m h ℓ wd iA is_term_binary_apply) :
    ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m),
        ∫ μ in Set.Ioi (0 : ℝ),
          ((tower_error_profile m (2 ^ h) k wd (r α) (ball_weight_function g L m ℓ wd) (tower_constants_at hT α a α.isLt) α a d μ : ℝ) -
            ((tower_constants_at hT α a α.isLt).measure_profile (iA α) d μ : ℝ)) ^ 2 / μ ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  change ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m), binary_scale_weight hT ℓ α a d ≤ _
  have hm : 0 < 2 * m := by
    have abv_100 := hR.m_ge
    have : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) abv_100
    exact Nat.mul_pos (by norm_num) (by exact_mod_cast this)
  have hsplit : ∀ α a, ∑ d ∈ Finset.range (2 * m), binary_scale_weight hT ℓ α a d =
      binary_scale_weight hT ℓ α a 0 + ∑ d ∈ Finset.Ico 1 (2 * m), binary_scale_weight hT ℓ α a d := by
    intro α a
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h0 : ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), binary_scale_weight hT ℓ α a 0 ≤
      (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) := by
    have h_le_937 := hE.2.2.2.1
    push_cast at h_le_937
    calc ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), binary_scale_weight hT ℓ α a 0
        ≤ ∑ α : Fin (2 ^ h), ∑ _a : Fin (2 ^ h), ∫ μ in Set.Ioi (g.ball_scale_bound L),
            (conjugate_projector_intertwining (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (ball_weight_function g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ :=
          Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun a _ => initial_error_le_tail_integral hR hT hE α a
      _ = (2 : ℝ) ^ h * ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (g.ball_scale_bound L),
            (conjugate_projector_intertwining (2 ^ h) (2 ^ h - 1 - α) (ball_weight_function g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum]
          push_cast
          congr 1
          exact Fin.sum_univ_eq_sum_range (fun α => ∫ μ in Set.Ioi (g.ball_scale_bound L),
            (conjugate_projector_intertwining (2 ^ h) (2 ^ h - 1 - α) (ball_weight_function g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ) (2 ^ h)
      _ ≤ (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) :=
          mul_le_mul_of_nonneg_left h_le_937 (by positivity)
  have h1 : ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), binary_scale_weight hT ℓ α a d ≤
      (2 : ℝ) ^ h * (m * (Real.log ((m : ℝ) * wd / g.ball_scale_bound L) + 1) +
        (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) := by
    calc _ ≤ ∑ _α : Fin (2 ^ h), (m * (Real.log ((m : ℝ) * wd / g.ball_scale_bound L) + 1) +
          (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) :=
          Finset.sum_le_sum fun α _ => sum_finite_error_le hR hT hE α
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  exact (add_le_add h0 h1).trans (tower_scale_error_le hR)

end

end com_125
