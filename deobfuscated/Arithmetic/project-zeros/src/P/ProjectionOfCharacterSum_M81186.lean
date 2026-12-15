module

public import P.ExistsPolynomialLiftWithSupport_M87576
public import P.WeightBoundOfPointwiseLe_M11702

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures.ArchimedeanPlace
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section h_arg_13756

private theorem projection_of_character_sum (E : BlowupSequenceOpenCover L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    (prime_power_fiber_scaling_finset_sum s u).mul_volume_ball_le_lintegral_of_circle_average = ∑ i ∈ s, (u i).mul_volume_ball_le_lintegral_of_circle_average := by
  have key : ∀ l : List E.w.W.M.F, (l.foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = (l.map Mri_100.mul_volume_ball_le_lintegral_of_circle_average).sum := by
    intro l
    induction l with
    | nil => simpa using Mri_100.projection_eq_zero_of_galois
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, Mri_100.filtration_sum_projection, ih]
  unfold prime_power_fiber_scaling_finset_sum
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

private theorem different_bound_of_uniformization (E : BlowupSequenceOpenCover L) {m q : ℕ} [NeZero q] {a : galois_weight_type L} {X : characteristic_locus → mem_of_coordinate_extension E.w.D q}
    (h1 : 1 ≤ m) (hn : m ≤ E.sc.n) (ha : galois_weight_type.power_series_evaluation_condition E.g m a) (hq : SmallRangeSequence E.w E.sc m q) (hX : siegel_uniformization_1 X) :
    (E.ℛ.pow_100 a q X).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
  (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

private theorem scale_y_nonneg (E : BlowupSequenceOpenCover L) : 0 ≤ E.sc.Y := by
  obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := E.sc.ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  exact (Nat.cast_nonneg _).trans (E.sc.exists_computable_growth_exponent P hP).2

private theorem measure_indices_small_range (E : BlowupSequenceOpenCover L) (F : E.ArithmeticMeasureIndices) : SmallRangeSequence E.w E.sc F.m F.q₁ := by
  obtain ⟨hA1, hA2⟩ := F.adm
  obtain ⟨hS1, -, -⟩ := F.side
  have h_le_2317 : (1 : ℝ) ≤ F.q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_le_1413 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  refine ⟨?_, ?_⟩
  · have h_le_6670 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    rcases Nat.lt_or_ge E.Υ 2 with h_le_468 | h_le_468
    · have h1 : E.Υ = 1 := by omega
      rw [F.q₁_eq, h1, Nat.div_one]
      exact hA1
    · have h_le_8080 : (2 : ℝ) ≤ E.Υ := by exact_mod_cast h_le_468
      have ht : 0 ≤ E.sc.Y ^ F.m := pow_nonneg (scale_y_nonneg E) _
      have hlo : E.sc.lo ≤ (E.Υ : ℝ) :=   by
        rcases le_or_gt E.sc.lo 1 with    h | h
        · exact h.trans (by linarith)
        · have h2 : E.sc.lo ≤ E.sc.lo     ^ 2 := by nlinarith
          refine h2.trans (le_of_eq_of_le rfl ?_)
          have h3 := E.lower_scale_sq_le_prime_pow
          have h4 : (E.Υ : ℝ) = ((E.p.1.P : ℕ) :     ℝ) ^ E.υ := by
            simp only [BlowupSequenceOpenCover.Υ, BlowupSequenceOpenCover.P,         Nat.cast_pow]
          rw [h4]
          exact h3
      have height_ratio_le : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
        have h1 := Nat.lt_div_mul_add     (a := F.q) (b := E.Υ) (by omega)
        rw [← F.q₁_eq] at h1
        have h2 : ((F.q : ℕ) : ℝ) < ((F.q₁ * E.Υ + E.Υ : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h2
        linarith
      have h_loc_3471 : E.sc.Y ^ F.m * (E.Υ  : ℝ) ≤ F.q₁ := by
        rcases le_or_gt (E.sc.Y ^ F.m     * (E.Υ : ℝ)) 1 with h | h
        · exact h.trans h_le_2317
        · have h4 : E.sc.Y ^ F.m * (E.Υ   : ℝ) ^ 4 =
              (E.sc.Y ^ F.m * (E.Υ : ℝ))  * (E.Υ : ℝ) ^ 2 * (E.Υ : ℝ) := by ring
          have h5 : (E.sc.Y ^ F.m * (E.Υ  : ℝ)) * (E.Υ : ℝ) ^ 2 < (F.q₁ : ℝ) + 1 := by
            have abv_100 : (E.sc.Y ^ F.m * (E.Υ : ℝ)) * (E.Υ : ℝ) ^ 2 * (E.Υ : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
              rw [← h4]
              exact lt_of_le_of_lt hS1    height_ratio_le
            exact lt_of_mul_lt_mul_right  abv_100 (by linarith)
          nlinarith
      calc E.sc.Y ^ F.m * E.sc.lo ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) := mul_le_mul_of_nonneg_left hlo ht
        _ ≤ F.q₁ := h_loc_3471
  · refine le_trans ?_ hA2
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by exact_mod_cast h_le_1413)) (Nat.cast_nonneg _)

end h_arg_13756

theorem distinguished_filtration_vanishes : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, F.distinguished_filtration.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  refine ⟨0, fun E _ F => ?_⟩
  have hon : galois_weight_type.power_series_evaluation_condition E.g F.m F.y := by
    refine NumberFieldMeasure_10.weight_bound_of_pointwise_le E fun τ j => ?_
    unfold galois_polynomial_bounds
    split_ifs
    · exact F.valuation_eval_le_one.trans F.r_le
    · exact Nat.zero_le _
  have hXs : ∀ k, siegel_uniformization_1 (F.sequence_index_bound k) :=
    (joint_iff_marginals_and_independence.1 (FiniteMeasureModels.uniformization_right F.eventually_norm_sub_fderiv_le_second_variable)).1
  show (prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound k)).mul_volume_ball_le_lintegral_of_circle_average = 0
  rw [projection_of_character_sum E]
  exact Finset.sum_eq_zero fun k _ => different_bound_of_uniformization E F.one_le_m F.m_le_n hon (measure_indices_small_range E F) (hXs k)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures.ArchimedeanPlace

end
