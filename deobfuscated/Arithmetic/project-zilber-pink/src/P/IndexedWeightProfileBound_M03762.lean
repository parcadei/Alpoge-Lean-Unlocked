module
public import P.UltrafilterScaleOfBounds_M44372
public import P.GaloisMeasureCondition_M45469
public import P.GaloisMeasureCondition_M50202
public import P.GaloisProfileBaseChangeBound_M70160
public import P.PolynomialScaleBoundOfMeasure_M42149
public import P.ExistsFiniteIndexFamilies_M45982
public import P.PolynomialScaleComparison_M76776
public import P.LocalBallParameterBounds_M60725
public import P.LocalBallEstimateLargeExponent_M03771
public import P.PrimeWeightTripleEstimate_M72014
public import P.BaseChangeWeightBound_M96030
public import P.ProfileBoundOfMeasurableBounded_M13029
public import P.WeightedFiberComparison_M05796
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.ExistsGaloisExponent_M77931
public import P.UniformEncodingSizeBounds_M52649
public import P.LocalBallParameterBounds_M82276
public import P.ProjectorToNnrealLeOne_M75943
public import P.FiniteBallScaleParameters_M17391
public import P.DyadicIntegralSumBound_M75330
public import P.PrimeConeSummability_M03058

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.ValuativeRankOneBounds com_125.ArithmeticAverages

section local_section_analytic_derivative_condition
variable {κ : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA is_term_binary_apply : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
private theorem sum_cone_subspace_comparison (h_le_8075 : MeasureParameterBounds κ ω g Lp m h k Y ℓ S G wd)
    (hT : FiniteBallScaleParameters g Lp m (2 ^ h) k wd r iA is_term_binary_apply) (hE : finite_ball_bound_condition g Lp m h ℓ wd iA is_term_binary_apply)
    (h_loc_2624 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (P : Nat.Primes) :
    ∑ x : σ, Cone.subspace_comparison (P : ℕ) (2 * m)
        (tower_error_profile m (2 ^ h) k wd (r (h_loc_2624 x).1) (ball_weight_function g Lp m ℓ wd)
          (tower_constants_at hT (h_loc_2624 x).1 (h_loc_2624 x).2 (h_loc_2624 x).1.isLt) (h_loc_2624 x).1 (h_loc_2624 x).2)
        ((tower_constants_at hT (h_loc_2624 x).1 (h_loc_2624 x).2 (h_loc_2624 x).1.isLt).measure_profile (iA (h_loc_2624 x).1)) ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have key : ∀ x : σ, Cone.subspace_comparison (P : ℕ) (2 * m)
        (tower_error_profile m (2 ^ h) k wd (r (h_loc_2624 x).1) (ball_weight_function g Lp m ℓ wd)
          (tower_constants_at hT (h_loc_2624 x).1 (h_loc_2624 x).2 (h_loc_2624 x).1.isLt) (h_loc_2624 x).1 (h_loc_2624 x).2)
        ((tower_constants_at hT (h_loc_2624 x).1 (h_loc_2624 x).2 (h_loc_2624 x).1.isLt).measure_profile (iA (h_loc_2624 x).1)) ≤
      ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((tower_error_profile m (2 ^ h) k wd (r (h_loc_2624 x).1) (ball_weight_function g Lp m ℓ wd)
            (tower_constants_at hT (h_loc_2624 x).1 (h_loc_2624 x).2 (h_loc_2624 x).1.isLt) (h_loc_2624 x).1 (h_loc_2624 x).2 d μ : ℝ) -
            ((tower_constants_at hT (h_loc_2624 x).1 (h_loc_2624 x).2 (h_loc_2624 x).1.isLt).measure_profile (iA (h_loc_2624 x).1) d μ : ℝ)) ^ 2 / μ := by
    intro x
    set α := (h_loc_2624 x).1
    set a := (h_loc_2624 x).2
    set t := tower_constants_at hT α a α.isLt
    have hst := tower_weight_bound (ℓ := ℓ) hT α a
    refine bounded_measurable_profile_estimate (P : ℕ) (2 * m) (lo := g.β)
      (hi := max (2 * ((m : ℝ) ^ 2 * wd)) (g.β * Real.exp (iA α * g.η))) (C := (iA α : ℝ) + 1)
      g.beta_condition hst.1 ?_ ?_ ?_
    · intro d
      unfold Tow_100.measure_profile
      refine Finset.measurable_sum _ fun i _ => ?_
      split_ifs
      · exact measurable_one.indicator measurableSet_Ioc
      · exact measurable_const
    · intro d μ
      constructor
      · have := tower_error_profile_le_one m (2 ^ h) k wd (r α) (ball_weight_function g Lp m ℓ wd) t α a d μ
        have h1 : ((tower_error_profile m (2 ^ h) k wd (r α) (ball_weight_function g Lp m ℓ wd) t α a d μ : ℝ)) ≤ 1 := by
          exact_mod_cast this
        have : (0 : ℝ) ≤ iA α := Nat.cast_nonneg _
        linarith
      · unfold Tow_100.measure_profile
        push_cast
        calc (∑ i ∈ Finset.range (iA α), ((if d < t.linear_functional_bound_of_thresholds i then (g.tendsto_centered_value_log i).indicator 1 μ else 0 : ℝ≥0) : ℝ))
            ≤ ∑ i ∈ Finset.range (iA α), (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              split_ifs
              · by_cases hμ : μ ∈ g.tendsto_centered_value_log i
                · simp [Set.indicator_of_mem hμ]
                · simp [Set.indicator_of_notMem hμ]
              · simp
          _ = iA α := by simp
          _ ≤ iA α + 1 := by linarith
    · intro d μ eva_108
      rcases eva_108 with eva_108 | eva_108
      · have hb : ¬ (μ ≤ g.β ∨ 2 * ((m : ℝ) ^ 2 * wd) < μ) := fun hμ =>
          eva_108 (tower_error_outside_interval h_le_8075 hT hE α a d hμ)
        push Not at hb
        exact ⟨hb.1.le, le_max_of_le_left hb.2⟩
      · unfold Tow_100.measure_profile at eva_108
        obtain ⟨i, hi, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero eva_108
        have hi' : i < iA α := Finset.mem_range.mp hi
        split_ifs at hne' with hd
        · have hμ : μ ∈ g.tendsto_centered_value_log i := by
            by_contra hμ
            exact hne' (Set.indicator_of_notMem hμ _)
          obtain ⟨h1, h2⟩ := hμ
          have e1 : g.β ≤ g.β * Real.exp (i * g.η) := by
            have : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity [g.inv_sq_pos.le])
            nlinarith [g.beta_condition]
          have e2 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (iA α * g.η) := by
            have : ((i : ℝ) + 1) ≤ iA α := by exact_mod_cast hi'
            gcongr
            · exact g.beta_condition.le
            · exact g.inv_sq_pos.le
          exact ⟨(e1.trans h1.le), le_max_of_le_right (h2.trans e2)⟩
        · exact absurd rfl hne'
  calc _ ≤ ∑ x : σ, ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((tower_error_profile m (2 ^ h) k wd (r (h_loc_2624 x).1) (ball_weight_function g Lp m ℓ wd)
            (tower_constants_at hT (h_loc_2624 x).1 (h_loc_2624 x).2 (h_loc_2624 x).1.isLt) (h_loc_2624 x).1 (h_loc_2624 x).2 d μ : ℝ) -
            ((tower_constants_at hT (h_loc_2624 x).1 (h_loc_2624 x).2 (h_loc_2624 x).1.isLt).measure_profile (iA (h_loc_2624 x).1) d μ : ℝ)) ^ 2 / μ :=
        Finset.sum_le_sum fun x _ => key x
    _ = ∑ y : Fin (2 ^ h) × Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((tower_error_profile m (2 ^ h) k wd (r y.1) (ball_weight_function g Lp m ℓ wd)
            (tower_constants_at hT y.1 y.2 y.1.isLt) y.1 y.2 d μ : ℝ) -
            ((tower_constants_at hT y.1 y.2 y.1.isLt).measure_profile (iA y.1) d μ : ℝ)) ^ 2 / μ :=
        Fintype.sum_equiv h_loc_2624 _ _ fun x => rfl
    _ = _ := Fintype.sum_prod_type _
    _ ≤ _ := dyadic_integral_sum_bound h_le_8075 hT hE

private theorem indexed_weight_profile_bound (hT : FiniteBallScaleParameters g Lp m (2 ^ h) k wd r iA is_term_binary_apply) (α a : Fin (2 ^ h)) :
    nonnegative_function_family_bound (2 * m) (fun i μ => (conjugate_projector_intertwining (2 ^ h) a (indexed_weight m k wd (r α) μ i / measure_threshold (measure_index_bound m))).toNNReal) ∧
      ∀ i μ, ((conjugate_projector_intertwining (2 ^ h) a (indexed_weight m k wd (r α) μ i / measure_threshold (measure_index_bound m))).toNNReal : ℝ) ≤ 1 := by
  exact ⟨com_125.ArithmeticAverages.normalized_weight_bound_1 hT α a, fun i μ => by exact_mod_cast com_125.ArithmeticAverages.projector_to_nnreal_le_one _ _ _⟩

private theorem ball_weight_profile_bound (hm : 1 ≤ m) (α : ℕ) :
    nonnegative_function_family_bound (2 * m) (profile_sequence fun ν => (conjugate_projector_intertwining (2 ^ h) α (ball_weight_function g Lp m ℓ wd ν)).toNNReal) ∧
      ∀ i μ, (profile_sequence (fun ν => (conjugate_projector_intertwining (2 ^ h) α (ball_weight_function g Lp m ℓ wd ν)).toNNReal) i μ : ℝ) ≤ 1 := by
  exact ⟨com_125.ArithmeticAverages.profile_sequence_bounded (by omega) (com_125.ArithmeticAverages.measurable_ball_weight_projection g Lp m (2 ^ h) α ℓ wd)
    (fun μ => com_125.ArithmeticAverages.projector_to_nnreal_le_one _ _ _),
    fun i μ => com_125.ArithmeticAverages.profile_sequence_coe_le_one (fun μ => com_125.ArithmeticAverages.projector_to_nnreal_le_one _ _ _) i μ⟩

private theorem tower_profile_bounds (hT : FiniteBallScaleParameters g Lp m (2 ^ h) k wd r iA is_term_binary_apply) (α a : Fin (2 ^ h)) :
    nonnegative_function_family_bound (2 * m) ((tower_constants_at hT α a α.isLt).measure_profile Lp) ∧
      ∀ i μ, (((tower_constants_at hT α a α.isLt).measure_profile Lp i μ : ℝ≥0) : ℝ) ≤ 1 := by
  exact ⟨com_125.ArithmeticAverages.tower_measure_profile_bound hT α a, fun i μ => by exact_mod_cast com_125.ArithmeticAverages.measure_profile_le_one_1 _ _ _ _⟩

end local_section_analytic_derivative_condition

theorem galois_measure_scale_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hL : galois_measure_condition_1 L) (hP : galois_profile_base_change_bound L) (hR : galois_measure_condition L) : ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (β : L ≃ₐ[ℚ] L) (g : FiniteSetWithZeroAndFinset) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) (sc : RationalUltrascale)
      (iA is_term_binary_apply : ℕ → ℕ) (r : ℕ → ℝ) (hT : FiniteBallScaleParameters g Lp m (2 ^ h) k wd r iA is_term_binary_apply)
      {σ : Type} [Fintype σ] [DecidableEq σ] (h_loc_2624 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (q : ℕ) [NeZero q],
      w.local_ball_estimate κ ω g Lp m h k Y ℓ S G wd → finite_ball_bound_condition g Lp m h ℓ wd iA is_term_binary_apply →
      sc.ω = ω → sc.n = 2 * m → sc.lo = Y → sc.Y ≤ 4 * Y → S ^ 3 ≤ sc.T → sc.τ ≤ local_component_lifting S → sc.e ≤ ((m : ℝ) ^ 30)⁻¹ →
      polynomial_scale_bound κ ω m ℓ S wd (2 * m) q →
      ∀ J : ∀ x, w.InvariantPairApproximation sc β q
          ((tower_constants_at hT (h_loc_2624 x).1 (h_loc_2624 x).2 (h_loc_2624 x).1.isLt).measure_profile (iA (h_loc_2624 x).1)),
        w.uniform_pair_approximation J (S ^ 3) (Fintype.card σ * m * (m * wd) * (200 * ℓ) ^ (κ + 3)) ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨κ₁, hκ₁, H₁⟩ := com_125.Field.Quantitative_1.polynomial_scale_bound_of_measure L hR
  obtain ⟨κ₂, hκ₂, H₂⟩ := com_125.Field.Quantitative_1.exists_uniform_tower_constants L hL
  obtain ⟨κ₃, h_arg_7262, H₃⟩ := com_125.Field.Quantitative_1.polynomial_scale_comparison_1 L hP
  refine ⟨max κ₁ (max κ₂ κ₃), le_trans hκ₁ (le_max_left _ _), ?_⟩
  intro w ω β g Lp m h k Y ℓ S G wd sc iA is_term_binary_apply r hT σ _ _ h_loc_2624 q _ h_le_8075 hE hω hn hlo hY root_relations hτ he hq J
  have h_le_1469 : κ₁ ≤ max κ₁ (max κ₂ κ₃) := le_max_left _ _
  have h_loc_17468 : κ₂ ≤ max κ₁ (max κ₂ κ₃) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_le_4497 : κ₃ ≤ max κ₁ (max κ₂ κ₃) := le_trans (le_max_right _ _) (le_max_right _ _)
  set κ := max κ₁ (max κ₂ κ₃) with h_loc_12486
  subst hω
  have h_loc_14528 := h_le_8075.1
  have hS : (100 : ℝ) ≤ S := h_loc_14528.ultrafilter_scale_of_bounds.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_loc_14528.m_ge
  have h_le_7570 : (1 : ℝ) ≤ 200 * ℓ := by linarith [h_loc_14528.log_bound_3]
  have h_loc_20383 : 0 < wd := lt_of_lt_of_le (by positivity) (com_125.ArithmeticAverages.scale_pow_le_width h_loc_14528)
  have h_ne_zero_861 : (0 : ℝ) < 2 ^ h := by positivity
  have h_loc_22908 := com_125.Field.Quantitative_1.ArithmeticAverages.local_ball_estimate_of_fin_family (w := w) h_le_8075 hT h_loc_2624 hq (fun α => com_125.Field.Quantitative_1.FlatUltrafilterModel.BaseChangeCompatibility.mono'
    (H₁ w sc.ω β g Lp m h k Y q ℓ S G wd (r α) (h_le_8075.mono hκ₁ h_le_1469)
      ⟨by linarith [(hT.mem_iff_sub_const_bounded α α.isLt).1], (hT.mem_iff_sub_const_bounded α α.isLt).2⟩ (com_125.ArithmeticAverages.polynomial_scale_bound_mono h_loc_14528 h_le_1469 hq))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_7570 h_le_1469) (by positivity)) le_rfl)
  have hei_109 := com_125.Field.Quantitative_1.ArithmeticAverages.local_ball_estimate_of_base_change (w := w) h_le_8075 hT h_loc_2624 hq (fun x => H₂ w sc.ω β g Lp m h k Y q ℓ S G wd
    (tower_constants_at hT (h_loc_2624 x).1 (h_loc_2624 x).2 (h_loc_2624 x).1.isLt) (h_le_8075.mono hκ₂ h_loc_17468)
    (by rw [tower_constants_n hT]; exact finite_count_bound_le_twice hT _ (h_loc_2624 x).2.isLt) (com_125.ArithmeticAverages.polynomial_scale_bound_mono h_loc_14528 h_loc_17468 hq))
  have hlo := com_125.Field.Quantitative_1.ArithmeticAverages.local_ball_estimate_large_exponent (w := w) h_le_8075 hE h_loc_2624 hq h_arg_7262 h_le_4497
    (fun j₁ j₂ h1 h2 h3 h4 h5 => H₃ w sc.ω β g Lp m h k Y q ℓ S G wd j₁ j₂ h1 h2 h3 h4 h5)
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr h_loc_2624, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_loc_15316 := h_le_8075.uniform_encoding_size_bounds hq h_le_8075.ultrascale_bounds σ
  have h_loc_10511 : 2 * (Fintype.card σ : ℝ) ≤ S := by
    rw [hcard]
    have h1 := h_loc_14528.generated_subring_le
    have h2 : (2 : ℝ) ^ h * 2 ^ h ≤ (2 * (m : ℝ) ^ 6) * (2 * (m : ℝ) ^ 6) := mul_le_mul h1 h1 h_ne_zero_861.le (by positivity)
    have h3 : (m : ℝ) ^ 13 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by omega)
    have h4 : 8 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
      have : (8 : ℝ) ≤ m := by linarith [h_loc_14528.m_ge]
      calc 8 * (m : ℝ) ^ 12 ≤ m * (m : ℝ) ^ 12 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = (m : ℝ) ^ 13 := by ring
    nlinarith [h_loc_14528.bound_refl]
  have h_le_2578 : 1 ≤ m := by exact_mod_cast hm1
  obtain ⟨h_le_2615, h_loc_20404, h_arg_7867⟩ := com_125.ArithmeticAverages.dyadic_polynomial_error_bound h_loc_14528
  obtain ⟨he₁, h_le_5059, h_arg_9438, lie_bracket_eq_zero_of_ne, hfin⟩ := com_125.ArithmeticAverages.dyadic_scale_smallness h_loc_14528 sc.ramification_index_pos.le he
  have h_le_7776 := com_125.Field.Quantitative_1.FlatUltrafilterModel.BaseChangeCompatibility.prime_weight_triple_estimate h_le_8075.ultrafilter_scale_of_bounds h_loc_15316.1 h_loc_10511 (fun P hP _ => h_loc_15316.2 P hP)
    (by
      intro i hi P _ x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact (indexed_weight_profile_bound hT (h_loc_2624 x).1 (h_loc_2624 x).2).1
      · exact (ball_weight_profile_bound h_le_2578 _).1
      · exact (tower_profile_bounds hT (h_loc_2624 x).1 (h_loc_2624 x).2).1)
    (by
      intro P x i μ
      simp only [Pi.add_apply, NNReal.coe_add]
      linarith [(indexed_weight_profile_bound hT (h_loc_2624 x).1 (h_loc_2624 x).2).2 i μ, (ball_weight_profile_bound (g := g) (Lp := Lp) (ℓ := ℓ) (wd := wd) (h := h) h_le_2578
        (2 ^ h - 1 - ((h_loc_2624 x).1 : ℕ))).2 i μ, (tower_profile_bounds hT (h_loc_2624 x).1 (h_loc_2624 x).2).2 i μ])
    (by rw [hcard] at *; linarith) (by positivity) (by positivity) (by positivity) he₁ he₁ (by rw [hcard]; exact h_le_5059)
    (by rw [hcard]; linarith) h_loc_22908 hlo hei_109
  rw [hcard] at h_le_7776
  have h_loc_24463 := com_125.Field.Quantitative_1.FlatUltrafilterModel.BaseChangeCompatibility.mono' h_le_7776 h_loc_20404 le_rfl
  have hA : 0 < 2 ^ h := Nat.two_pow_pos h
  have : Nonempty σ := ⟨h_loc_2624.symm (⟨0, hA⟩, ⟨0, hA⟩)⟩
  intro X hX
  rw [← hn] at h_loc_24463
  have hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T := by
    have h5 : 5 * S ≤ S ^ 3 := by
      have : (5 : ℝ) ≤ S ^ 2 := by nlinarith
      calc 5 * S ≤ S ^ 2 * S := mul_le_mul_of_nonneg_right this (by linarith)
        _ = S ^ 3 := by ring
    linarith
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) root_relations
  have hap := com_125.Field.Quantitative_1.FlatUltrafilterModel.base_change_weight_bound w (sc := sc) h_loc_24463 J
    (fun P _ x => by rw [hn]; exact tower_weight_bound hT (h_loc_2624 x).1 (h_loc_2624 x).2)
    (fun P x i μ => tower_error_profile_le_one _ _ _ _ _ _ _ _ _ _ _)
    (Real.sqrt_nonneg (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2))
    (fun P _ => by
      rw [Real.sq_sqrt (by positivity), hn]
      exact sum_cone_subspace_comparison h_loc_14528 hT hE h_loc_2624 P)
    (z := 2 * m * ℓ) (fun P hP => by
      rw [hn]; push_cast
      have := h_loc_14528.log_prime_pow_le_sq P hP
      have h_loc_6888 : (0 : ℝ) ≤ 2 * m := by positivity
      calc 2 * (m : ℝ) * Real.log P ≤ 2 * m * ℓ := mul_le_mul_of_nonneg_left this h_loc_6888)
    hτ (by linarith) (le_trans root_relations sc.cubic_splitting_bound) h_arg_7867 lie_bracket_eq_zero_of_ne hN (le_trans (com_125.Field.Quantitative_1.FlatUltrafilterModel.UltrafilterScale.extension_set_le w h_le_8075.ultrafilter_scale_of_bounds) hST) X hX
  rw [hcard]
  refine com_125.Field.Quantitative_1.FlatUltrafilterModel.WeightedFiberEstimate.mono w hap le_rfl le_rfl ?_
  rw [Real.sq_sqrt (by positivity), hcard]
  calc Real.sqrt _ ≤ Real.sqrt ((((m : ℝ) ^ 2)⁻¹) ^ 2 * ((2 : ℝ) ^ h) ^ 2) := Real.sqrt_le_sqrt (by linarith [hfin])
    _ = ((m : ℝ) ^ 2)⁻¹ * Real.sqrt (((2 : ℝ) ^ h) ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end com_125.Field.Quantitative_1
