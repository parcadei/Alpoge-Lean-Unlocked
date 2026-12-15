module

public import P.PrimeConditionChangePoint_M58295
public import P.IntegralZeroSetBounds_M47483
public import P.FiltrationLevelConditionBoundedFiltrat_M52114

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.IdealMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓)

theorem valuation_extension_change_point {Λ : B.T.Sub Unit} (h : TrivialPolynomialReduction B.T Λ) (a : ℝ) :
    ∃ φ : ℝ, ∀ z : M.F, (Set.range z.step).Finite → filtration_level_condition z a →
      B.T.Bounded_1 ((B.prime_condition_change_point Λ h).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z).pt.1 φ := by
  set v := (B.prime_condition_change_point Λ h).exists_alg_closed_valuation_extension with wed_100
  refine ⟨2 * a + norm_sq_mul_pow_le_sum_of_squares h, fun z hfin hz => ?_⟩
  have h_loc_4813 : Λ ∈ B.T.C Unit := B.T.matrix_card_le _ h.1
  have h_mem_36 : B.T.o ∈ B.T.C Unit := by
    have h0 : B.T.o.pow Unit ∈ B.T.C Unit := Ari_102.Closed_1.origin_mem_unit_cone_1
    simpa [Ari_102.Closed_1.pow_unit_1] using h0
  have h_loc_5499 := v.finite_range_condition z hfin
  have h_mem_1603 : ∀ S, v.disjoint_average_norm_dist_bounds S ∈ B.T.C Unit := fun S => (v.pure S).1
  have h_le_6120 : ∀ S, v.disjoint_average_norm_dist_bounds S ≤ v.T.o := fun S => by
    simpa [Ari_102.Closed_1.pow_unit_1] using (v.pure S).2.1
  have h_le_3843 : (v.filtration_point z).pt.1 ∈ B.T.L Unit := (v.filtration_point z).pt.2
  have hXC : (v.filtration_point z).pt.1 ∈ B.T.C Unit := B.T.matrix_card_le _ h_le_3843
  have hei_109 : B.T.exists_uniform_valuation_bound_of_is_algebraic a Λ ≤ (v.filtration_point z).pt.1 := by
    apply h_loc_5499.1
    refine ⟨-a, ?_⟩
    dsimp only
    rw [hz.1, v.image_top_eq_power, neg_neg]
    rfl
  have height_linear_forms_le : (v.filtration_point z).pt.1 ≤ B.T.exists_uniform_valuation_bound_of_is_algebraic (-a) Λ := by
    apply h_loc_5499.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : a < β
    · rw [hz.2 β hβ, v.local_image_bot]
      change B.T.exists_uniform_valuation_bound_of_is_algebraic (-β) ⊥ ≤ B.T.exists_uniform_valuation_bound_of_is_algebraic (-a) Λ
      rw [Ari_102.Closed_1.transform_bot_1]
      exact bot_le
    · push_neg at hβ
      change B.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (v.disjoint_average_norm_dist_bounds (z.step β)) ≤ B.T.exists_uniform_valuation_bound_of_is_algebraic (-a) Λ
      exact ((Ari_102.Closed_1.transform_le_transform_iff (-β) (h_mem_1603 _) h_loc_4813).2 (h_le_6120 _)).trans
        (Ari_102.Closed_1.span_power_bound_antitone_1 (by linarith) h_loc_4813)
  have hY : (v.exists_fixed_tripotent_of_idempotent z).pt.1 = B.T.exists_uniform_valuation_bound_of_is_algebraic z.mul_volume_ball_le_lintegral_of_circle_average (v.filtration_point z).pt.1 := v.filtration_point_bound z
  have hm := abs_le.1 (Ari_102.PrimeLocalAnalysis.filtration_level_condition.exists_uniform_weight_power_bound hz v.pairing_singleton_eq_integral).2
  have hΛ := bounded_of_trivial_reduction h
  rw [hY]
  refine ⟨?_, ?_⟩
  · calc B.T.exists_uniform_valuation_bound_of_is_algebraic (2 * a + norm_sq_mul_pow_le_sum_of_squares h) B.T.o ≤ B.T.exists_uniform_valuation_bound_of_is_algebraic (z.mul_volume_ball_le_lintegral_of_circle_average + a + norm_sq_mul_pow_le_sum_of_squares h) B.T.o :=
          Ari_102.Closed_1.span_power_bound_antitone_1 (by linarith) h_mem_36
      _ = B.T.exists_uniform_valuation_bound_of_is_algebraic z.mul_volume_ball_le_lintegral_of_circle_average (B.T.exists_uniform_valuation_bound_of_is_algebraic a (B.T.exists_uniform_valuation_bound_of_is_algebraic (norm_sq_mul_pow_le_sum_of_squares h) B.T.o)) := by
          rw [Ari_102.Closed_1.matrix_pow_prod_add_single _ _ h_mem_36, Ari_102.Closed_1.matrix_pow_prod_add_single _ _ (B.T.iterate_mem_ratio_closure _ _ h_mem_36)]
      _ ≤ B.T.exists_uniform_valuation_bound_of_is_algebraic z.mul_volume_ball_le_lintegral_of_circle_average (B.T.exists_uniform_valuation_bound_of_is_algebraic a Λ) :=
          (Ari_102.Closed_1.transform_le_transform_iff _ (B.T.iterate_mem_ratio_closure _ _ (B.T.iterate_mem_ratio_closure _ _ h_mem_36)) (B.T.iterate_mem_ratio_closure _ _ h_loc_4813)).2
            ((Ari_102.Closed_1.transform_le_transform_iff _ (B.T.iterate_mem_ratio_closure _ _ h_mem_36) h_loc_4813).2 hΛ.1)
      _ ≤ B.T.exists_uniform_valuation_bound_of_is_algebraic z.mul_volume_ball_le_lintegral_of_circle_average (v.filtration_point z).pt.1 :=
          (Ari_102.Closed_1.transform_le_transform_iff _ (B.T.iterate_mem_ratio_closure _ _ h_loc_4813) hXC).2 hei_109
  · calc B.T.exists_uniform_valuation_bound_of_is_algebraic z.mul_volume_ball_le_lintegral_of_circle_average (v.filtration_point z).pt.1 ≤ B.T.exists_uniform_valuation_bound_of_is_algebraic z.mul_volume_ball_le_lintegral_of_circle_average (B.T.exists_uniform_valuation_bound_of_is_algebraic (-a) Λ) :=
          (Ari_102.Closed_1.transform_le_transform_iff _ hXC (B.T.iterate_mem_ratio_closure _ _ h_loc_4813)).2 height_linear_forms_le
      _ ≤ B.T.exists_uniform_valuation_bound_of_is_algebraic z.mul_volume_ball_le_lintegral_of_circle_average (B.T.exists_uniform_valuation_bound_of_is_algebraic (-a) (B.T.exists_uniform_valuation_bound_of_is_algebraic (-norm_sq_mul_pow_le_sum_of_squares h) B.T.o)) :=
          (Ari_102.Closed_1.transform_le_transform_iff _ (B.T.iterate_mem_ratio_closure _ _ h_loc_4813) (B.T.iterate_mem_ratio_closure _ _ (B.T.iterate_mem_ratio_closure _ _ h_mem_36))).2
            ((Ari_102.Closed_1.transform_le_transform_iff _ h_loc_4813 (B.T.iterate_mem_ratio_closure _ _ h_mem_36)).2 hΛ.2)
      _ = B.T.exists_uniform_valuation_bound_of_is_algebraic (z.mul_volume_ball_le_lintegral_of_circle_average + -a + -norm_sq_mul_pow_le_sum_of_squares h) B.T.o := by
          rw [Ari_102.Closed_1.matrix_pow_prod_add_single _ _ h_mem_36, Ari_102.Closed_1.matrix_pow_prod_add_single _ _ (B.T.iterate_mem_ratio_closure _ _ h_mem_36)]
      _ ≤ B.T.exists_uniform_valuation_bound_of_is_algebraic (-(2 * a + norm_sq_mul_pow_le_sum_of_squares h)) B.T.o := Ari_102.Closed_1.span_power_bound_antitone_1 (by linarith) h_mem_36

end ExtendedRiemannHypothesis_1.Sub_100.IdealMeasure
