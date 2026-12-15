module

public import P.AevalPreservesCongruence_M47244
public import P.DetOneFamilyEstimate_M05526
public import P.WeightParityTransform_M27182

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticMatrixMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.LogarithmicDensity

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem flat_matrix_estimate_of_det_one (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.GeneratedFunctionAlgebra ω)
    (hc : w.extension_set_of_finset ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ}
    (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0) {Hn finite_place_sum : ℕ}
    (hH : ∀ v i j, NumberField.house ((exists_factorial_unit_threshold_of_std v i j : 𝓞 L) : L) ≤ Hn) (h_le_6175 : 1 ≤ Hn) (exh_100 : Real.log Hn ≤ S)
    (s₀ : 𝓞 L) (hs₀ : NumberField.house ((s₀ : 𝓞 L) : L) ≤ finite_place_sum) (hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * s₀ + exists_factorial_unit_threshold_of_std v 0 1 ≠ 0)
    {C : ℝ} (hC : 0 ≤ C) (h_loc_23753 : ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.finite_place_size_condition w.toMaskedCoefficientBounds k Hn finite_place_sum C)
    {y : Fin k → w.W.M.F} {R : ℝ} {B : Fin k → ℝ} (hy : ∀ v, w.IsRat (y v) R (B v)) (hR : 0 ≤ R)
    (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + C * ∑ v, (isi_100 (y v) + 2) ^ 2 + C * (R + 3) * Real.log (2 * (R + 3))) ∧
      ω.hol_101 δ fun P => ∀ hP : P ∈ w.GermExpressionBound, ∀ nd : Fin k → OnePoint (prime_field_alg_closure P), Function.Injective nd →
        (∀ v, w.ι P hP (exists_factorial_unit_threshold_of_std v 0 0) * (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)).1 + w.ι P hP (exists_factorial_unit_threshold_of_std v 0 1) * (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)).2 = 0) →
        ∀ s : OnePoint (prime_field_alg_closure P), s ∉ Set.range nd → (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 = (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * w.ι P hP s₀ →
        ∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F,
          dist (w.dist_le_of_rare_residue_error P x) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.dist_le_of_rare_residue_error P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average| := by
  classical
  have h_loc_18941 : paired_integrals_eq_diagonal (w.W.M.Sub Unit) = 1 := SiegelGeneratorStep.pairing_singleton_eq_integral w.W
  have h_loc_15926 : (0 : ℝ) ≤ w.extension_set_of_finset := by linarith [w.radial_contraction.hundred]
  have hlo_118 : 0 ≤ R := hR
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set R' : ℕ := ⌈R⌉₊ + 2 with hR'
  have h_loc_5652 : (R' : ℝ) ≤ R + 3 := by
    have := Nat.ceil_lt_add_one hlo_118
    rw [hR']; push_cast; linarith
  have h_loc_1580 : (2 : ℝ) ≤ R' := by
    have : (0 : ℝ) ≤ (⌈R⌉₊ : ℝ) := Nat.cast_nonneg _
    rw [hR']; push_cast; linarith
  have h_le_2760 : 1 ≤ R' := by rw [hR']; omega
  have h_loc_23653 : (k : ℝ) * R' ≤ k * (R + 3) := mul_le_mul_of_nonneg_left h_loc_5652 matrix_comparison_of_local_data
  have h_loc_19368 : ∀ v, ∃ u : w.W.M.F, w.type_a_weight_parity_condition u ∧ scale_radius_condition u 1 (R' : ℝ) ∧ w.height_1 u ≤ B v ∧ dist u (y v) ≤ 2 ∧
      |u.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 := by
    intro v
    obtain ⟨u, h1, h2, h3, h4, h5⟩ := Ext.IsRat.modular_transition (hy v) (δ := 1) (R' := (R' : ℝ)) one_pos
      (by rw [hR']; push_cast; have := Nat.le_ceil R; linarith)
    exact ⟨u, h1, h2, h3, by linarith, by linarith⟩
  choose stable_under_fiber_extension h_finite_105 h_arg_6654 h_mem_1693 h_arg_65 h_arg_13051 using h_loc_19368
  have h_loc_16366 : ∀ {K : Type} [Field K] {M : Fin_101.{0} K} (u : M.F), scale_radius_condition u 1 (R' : ℝ) → weighted_atlas_transform.is_bounded_integral_filtration u R' := by
    intro K _ M u hu
    obtain ⟨hs, hr⟩ := hu
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 ((R' : ℝ) + 1) (by linarith)
  have hint : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (stable_under_fiber_extension v) R' := fun v => h_loc_16366 _ (h_arg_6654 v)
  have h_loc_6445 : ∀ v, isi_100 (stable_under_fiber_extension v) ≤ isi_100 (y v) + 2 := by
    intro v
    have h1 : isi_100 (stable_under_fiber_extension v) = dist (stable_under_fiber_extension v) 0 := rfl
    have h2 : isi_100 (y v) = dist (y v) 0 := rfl
    rw [h1, h2]
    linarith [dist_triangle (stable_under_fiber_extension v) (y v) 0, h_arg_65 v]
  have h_loc_20710 : ∀ v, (toF (𝔽 := L) (exists_factorial_unit_threshold_of_std v)).det = 1 := by
    intro v
    have h1 := (algebraMap (𝓞 L) L).map_det (exists_factorial_unit_threshold_of_std v)
    rw [RingHom.mapMatrix_apply, dif_105 v, map_one] at h1
    simpa [toF] using h1.symm
  obtain ⟨E, h_loc_2030, h_loc_15383, h_loc_6884, h_loc_3017, h_le_943⟩ : ∃ E : w.IntegralUnimodularLifts k, (∀ v, E.z v = stable_under_fiber_extension v) ∧ E.exists_factorial_unit_threshold_of_std = exists_factorial_unit_threshold_of_std ∧
      E.H = Hn ∧ (∀ v, E.R v = R') ∧ ∀ v, E.g v = toF (𝔽 := L) (exists_factorial_unit_threshold_of_std v) :=
    ⟨{ g := fun v => toF (𝔽 := L) (exists_factorial_unit_threshold_of_std v)
       det := fun v => by rw [h_loc_20710 v]; exact one_ne_zero
       exists_uniform_weight_relation := fun v v' hvw h => hap hvw (by
         have h2 : (((exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 : 𝓞 L)) : L) = 0 := by
           simp only [toF, Matrix.map_apply] at h
           push_cast
           rw [h]; ring
         exact_mod_cast h2)
       z := stable_under_fiber_extension
       R := fun _ => R'
       int := hint
       exists_factorial_unit_threshold_of_std := exists_factorial_unit_threshold_of_std
       cast := fun _ => rfl
       one := dif_105
       fin := h_finite_105
       H := Hn
       one_le := h_le_6175
       bound := hH }, fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  set q : L × L := (((s₀ : 𝓞 L) : L), (1 : L)) with hq
  have tan_101 : q ≠ 0 := by
    intro h0
    have h1 := congrArg Prod.snd h0
    simp [hq] at h1
  have h_loc_8000 : E.uniform_polynomial_criterion q := by
    refine ⟨tan_101, fun v => ?_⟩
    intro h0
    apply hoff v
    have h2 : ((exists_factorial_unit_threshold_of_std v 0 0 * s₀ + exists_factorial_unit_threshold_of_std v 0 1 : 𝓞 L) : L) = 0 := by
      push_cast
      simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, h_le_943, toF, hq] using h0
    exact_mod_cast h2
  have h_ne_138 := AdelicHeight.weight_parity_transform w.toMaskedCoefficientBounds E h_loc_8000
  set F := E.exi_113 q with hF
  have h_loc_14756 : E.exi_107.exi_113 q = F := fiber_invariant_eq E.toData_1 h_loc_8000
  have h_loc_8791 : filtration_level_condition F E.arithmetic_compatibility_of_three_comparisons := by
    rw [← h_loc_14756]; exact filtration_level_of_bounded_integral (weighted_atlas_transform.Data_1.integral_filtration_at_infty E.toData_1 tan_101)
  have h_loc_4634 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R' := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, h_loc_3017]
  have h_loc_16078 : ∑ v, w.height_1 (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => by rw [h_loc_2030 v]; exact h_mem_1693 v
  have h_loc_21076 : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  have h_loc_3989 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ S := by rw [h_loc_4634]; linarith
  have hw := Ext.IsRat.exists_maximal_ideal_of_valuation h_ne_138 h_loc_8791
  have h_loc_3138 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_le_6175
  have h_le_2133 : w.height_1 F ≤
      ∑ v, B v + C * ∑ v, (isi_100 (y v) + 2) ^ 2 + C * (R + 3) * Real.log (2 * (R + 3)) := by
    have hM : w.height_1 F ≤ ∑ v, w.height_1 (E.z v) + C * ∑ v, isi_100 (E.z v) ^ 2 +
        C * (R' : ℝ) * Real.log (2 * (R' : ℝ)) :=
      h_loc_23753 E s₀ R' h_loc_6884.le hs₀ h_loc_8000 h_le_2760 (fun v => by rw [h_loc_2030 v]; exact hint v)
    have hN : ∑ v, isi_100 (E.z v) ^ 2 ≤ ∑ v, (isi_100 (y v) + 2) ^ 2 := by
      refine Finset.sum_le_sum fun v _ => ?_
      rw [h_loc_2030 v]
      have h0 : (0 : ℝ) ≤ isi_100 (stable_under_fiber_extension v) := by
        have h1 : isi_100 (stable_under_fiber_extension v) = dist (stable_under_fiber_extension v) 0 := rfl
        rw [h1]; exact dist_nonneg
      nlinarith [h_loc_6445 v, h0]
    have hL : (R' : ℝ) * Real.log (2 * (R' : ℝ)) ≤ (R + 3) * Real.log (2 * (R + 3)) := by
      have hlo_200 : 0 ≤ Real.log (2 * (R' : ℝ)) := Real.log_nonneg (by linarith)
      have hl : Real.log (2 * (R' : ℝ)) ≤ Real.log (2 * (R + 3)) :=
        Real.log_le_log (by linarith) (by linarith)
      calc (R' : ℝ) * Real.log (2 * (R' : ℝ)) ≤ (R + 3) * Real.log (2 * (R' : ℝ)) :=
            mul_le_mul_of_nonneg_right h_loc_5652 hlo_200
        _ ≤ (R + 3) * Real.log (2 * (R + 3)) := mul_le_mul_of_nonneg_left hl (by linarith)
    have h1 : C * ∑ v, isi_100 (E.z v) ^ 2 ≤ C * ∑ v, (isi_100 (y v) + 2) ^ 2 := mul_le_mul_of_nonneg_left hN hC
    have h2 : C * (R' : ℝ) * Real.log (2 * (R' : ℝ)) ≤ C * (R + 3) * Real.log (2 * (R + 3)) := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hL hC
    linarith only [hM, h_loc_16078, h1, h2]
  have h_loc_4914 : F.mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (stable_under_fiber_extension v).mul_volume_ball_le_lintegral_of_circle_average := by
    rw [← h_loc_14756, weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 E.toData_1 tan_101]; simp only [h_loc_2030]
  have h_le_3196 : |F.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * k := by
    rw [h_loc_4914]
    calc |∑ v, (stable_under_fiber_extension v).mul_volume_ball_le_lintegral_of_circle_average| ≤ ∑ v, |(stable_under_fiber_extension v).mul_volume_ball_le_lintegral_of_circle_average| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => h_arg_13051 v
      _ = 2 * k := by simp [mul_comm]
  have hrange : (E.arithmetic_compatibility_of_three_comparisons : ℝ) + |F.mul_volume_ball_le_lintegral_of_circle_average| ≤ k * (R + 3) + 2 * k := by
    rw [h_loc_4634]; linarith [h_loc_23653, h_le_3196]
  refine ⟨F.exists_maximal_ideal_of_valuation, Ext.IsRat.mono hw hrange h_le_2133, ?_⟩
  obtain ⟨eventually_common_zero_condition, h_arg_2681, h_arg_5702, h_arg_8948⟩ := w.radial_contraction.goodReduction E
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.arithmetic_compatibility_of_three_comparisons * (∑ v, w.height_1 (E.z v) + w.extension_set_of_finset * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) with hX
  set exists_continuous_polynomial_divided_difference : ℝ := (Fintype.card w.D : ℝ) with h_diff_20
  have h_loc_4993 : 0 < exists_continuous_polynomial_divided_difference := by
    haveI := w.ω.index_nonempty
    rw [h_diff_20]; exact_mod_cast Fintype.card_pos
  have h_le_5504 : exists_continuous_polynomial_divided_difference ≤ S := le_trans w.radial_contraction.finite_conjugates_of_integral_tuple hc
  have h_loc_9068 : exists_continuous_polynomial_divided_difference * X ≤ 2 * S ^ 2 * (S + 3 * S ^ 4) := by
    have hr1 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = 0 ∨ 1 ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) := by
      rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    have hle_101 : (1 : ℝ) ≤ E.H := by rw [h_loc_6884]; exact h_loc_3138
    have hlH : Real.log (E.H : ℝ) ≤ S := by rw [h_loc_6884]; exact exh_100
    exact exponent_le_sum_exponent_of_injective hS hc h_loc_4993.le h_le_5504 h_loc_21076 hr1 h_loc_3989 (h_loc_16078.trans hB) hle_101 hlH
  let f : PadicComplexValuation L → ℝ := fun r => 16 * E.arithmetic_compatibility_of_three_comparisons * eventually_common_zero_condition r / δ ^ 2
  let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.GermExpressionBound then f (w.pair_of_node_eq_some P hP) else 0
  have hg0 : ∀ P, 0 ≤ g P := fun P => by
    simp only [g]
    split_ifs
    · have := h_arg_2681 (w.pair_of_node_eq_some P ‹_›); positivity
    · exact le_rfl
  have h_loc_1094 : ∑ P ∈ ω.S, g P * Real.log P ≤ 16 * E.arithmetic_compatibility_of_three_comparisons * (exists_continuous_polynomial_divided_difference * X) / δ ^ 2 := by
    let pa : ω.S → PadicComplexValuation L := fun P => w.pair_of_node_eq_some P.1 (hω (Finset.mem_coe.2 P.2))
    have hpa : Function.Injective pa := by
      intro a b hab
      have : (pa a).1.P = (pa b).1.P := by rw [hab]
      exact Subtype.ext this
    have key : ∀ P ∈ ω.S.attach, g P.1 * Real.log P.1 = exists_continuous_polynomial_divided_difference * (f (pa P) * w.log_place_weight (pa P)) := by
      intro P _
      have hP : P.1 ∈ w.GermExpressionBound := hω (Finset.mem_coe.2 P.2)
      have hwt : w.log_place_weight (pa P) = Real.log (P.1 : ℕ) / exists_continuous_polynomial_divided_difference := rfl
      have h_loc_5630 : g P.1 = f (pa P) := by simp only [g, dif_pos hP]; rfl
      rw [hwt, h_loc_5630, mul_comm exists_continuous_polynomial_divided_difference, mul_assoc, div_mul_cancel₀ _ h_loc_4993.ne']
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, exists_continuous_polynomial_divided_difference * (f (pa P) * w.log_place_weight (pa P)) := Finset.sum_congr rfl key
      _ = exists_continuous_polynomial_divided_difference * ∑ r ∈ ω.S.attach.image pa, f r * w.log_place_weight r := by
          rw [← Finset.mul_sum, Finset.sum_image (fun a _ b _ h => hpa h)]
      _ = exists_continuous_polynomial_divided_difference * (16 * E.arithmetic_compatibility_of_three_comparisons / δ ^ 2 * ∑ r ∈ ω.S.attach.image pa, eventually_common_zero_condition r * w.log_place_weight r) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [f]
          ring
      _ ≤ exists_continuous_polynomial_divided_difference * (16 * E.arithmetic_compatibility_of_three_comparisons / δ ^ 2 * X) := by
          gcongr
          exact h_arg_5702 _
      _ = 16 * E.arithmetic_compatibility_of_three_comparisons * (exists_continuous_polynomial_divided_difference * X) / δ ^ 2 := by ring
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.weighted_markov_bound ω g hg0 (K := 1) one_pos h_loc_1094)
    (scaled_fraction_le_delta hS hδ h_loc_21076 h_loc_3989 h_loc_9068 hΛ) ?_
  intro P _ h_loc_5630 hP nd hinj hnd s hs exists_bounded_automorphy_factor_1 z
  set pr := w.pair_of_node_eq_some P hP
  have hfP : 16 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * eventually_common_zero_condition pr / δ ^ 2 < 1 := by
    have := h_loc_5630
    simp only [g, dif_pos hP] at this
    exact this
  have h_loc_5825 : 4 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * eventually_common_zero_condition pr < (δ / 2) ^ 2 := by
    have h1 : 16 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * eventually_common_zero_condition pr < δ ^ 2 := by
      rwa [div_lt_one (by positivity)] at hfP
    have h2 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [h2]
    linarith only [h1]
  have h_loc_10644 : ∀ u : w.W.M.F, w.dist_le_of_rare_residue_error P u = w.map_105 pr u := fun u => by
    unfold FlatUltrafilterModel.dist_le_of_rare_residue_error; rw [dif_pos hP]; rfl
  have height_bihomogeneous_le : ∀ v, w.ι P hP (exists_factorial_unit_threshold_of_std v 0 0) ≠ 0 ∨ w.ι P hP (exists_factorial_unit_threshold_of_std v 0 1) ≠ 0 := by
    intro v
    by_contra hc
    push_neg at hc
    have h1 := congrArg (w.ι P hP) ((Matrix.det_fin_two (exists_factorial_unit_threshold_of_std v)).symm.trans (dif_105 v))
    simp [hc.1, hc.2] at h1
  obtain ⟨c, hc0, hcs⟩ := exists_proportional_pair (q₁ := w.ι P hP s₀) (q₂ := (1 : prime_field_alg_closure P))
    (Or.inr one_ne_zero) (by rw [mul_one]; exact exists_bounded_automorphy_factor_1)
  have h_loc_15530 : ∀ v, w.ι P hP (exists_factorial_unit_threshold_of_std v 0 0) * w.ι P hP s₀ + w.ι P hP (exists_factorial_unit_threshold_of_std v 0 1) * 1 ≠ 0 := by
    intro v h0
    apply hs
    refine ⟨v, eq_of_ratio_coordinates (height_bihomogeneous_le v) (hnd v) ?_⟩
    rw [hcs]
    simp only [Prod.smul_mk, smul_eq_mul]
    linear_combination c * h0
  have h_loc_1978 : Pairwise fun v v' => w.ι P hP (exists_factorial_unit_threshold_of_std v 0 0) * w.ι P hP (exists_factorial_unit_threshold_of_std v' 0 1) ≠
      w.ι P hP (exists_factorial_unit_threshold_of_std v 0 1) * w.ι P hP (exists_factorial_unit_threshold_of_std v' 0 0) := by
    intro v v' hvw hm
    apply hvw
    apply hinj
    apply eq_of_ratio_coordinates (height_bihomogeneous_le v) (hnd v)
    have hw := hnd v'
    rcases height_bihomogeneous_le v' with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination w.ι P hP (exists_factorial_unit_threshold_of_std v 0 0) * hw - (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v')).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v')).1 * hm + w.ι P hP (exists_factorial_unit_threshold_of_std v 0 1) * hw
  have h_loc_23027 : ∀ v, ((exists_factorial_unit_threshold_of_std v).map (w.ι P hP)).det = 1 := by
    intro v
    have h1 := (w.ι P hP).map_det (exists_factorial_unit_threshold_of_std v)
    rw [RingHom.mapMatrix_apply, dif_105 v, map_one] at h1
    exact h1.symm
  let E' : weighted_atlas_transform.Data_1 (w.A.res P).M k :=
    { g := fun v => (exists_factorial_unit_threshold_of_std v).map (w.ι P hP)
      det := fun v => by rw [h_loc_23027 v]; exact one_ne_zero
      exists_uniform_weight_relation := h_loc_1978
      z := fun v => w.map_105 pr (stable_under_fiber_extension v)
      R := fun _ => R'
      int := fun v => h_loc_16366 _ ((MaskedCoefficientBounds.scale_radius_map_residue w.toMaskedCoefficientBounds pr).2 (h_arg_6654 v)) }
  have hle_121 : E.IsValuationRingSpecialization pr E' := by
    refine ⟨fun v => ?_, fun v => ?_, ?_⟩
    · show (exists_factorial_unit_threshold_of_std v).map (w.ι P hP) = (E.exists_factorial_unit_threshold_of_std v).map (w.ι P hP)
      rw [h_loc_15383]
    · show w.map_105 pr (stable_under_fiber_extension v) = w.map_105 pr (E.z v)
      rw [h_loc_2030 v]
    · funext v
      exact (h_loc_3017 v).symm
  have h_loc_13611 : E'.uniform_polynomial_criterion (w.ι P hP s₀, (1 : prime_field_alg_closure P)) := by
    refine ⟨?_, fun v => h_loc_15530 v⟩
    intro h0
    have h1 := congrArg Prod.snd h0
    simp at h1
  have e2 : pr.1.ι (1 : 𝓞 L) = (1 : prime_field_alg_closure P) := map_one _
  have h_loc_5587 : E'.uniform_polynomial_criterion (pr.1.ι s₀, pr.1.ι (1 : 𝓞 L)) := by
    rw [e2]; exact h_loc_13611
  have h_le_776 : dist (w.map_105 pr F) (E'.exi_113 (w.ι P hP s₀, (1 : prime_field_alg_closure P))) < δ / 2 := by
    have h := (h_arg_8948 pr E' hle_121).2 (s₀, 1) h_loc_5587
    have finite_prime_condition_of_max_valuation_diff : (((1 : 𝓞 L)) : L) = (1 : L) := map_one _
    have h' : dist (w.map_105 pr F) (E'.exi_113 (w.ι P hP s₀, (1 : prime_field_alg_closure P))) ^ 2 ≤ 4 * E.arithmetic_compatibility_of_three_comparisons * eventually_common_zero_condition pr := by
      rw [hF, hq, ← e2, ← finite_prime_condition_of_max_valuation_diff]; exact h
    have h0 := dist_nonneg (x := w.map_105 pr F) (y := E'.exi_113 (w.ι P hP s₀, (1 : prime_field_alg_closure P)))
    nlinarith only [h', h0, h_loc_5825, prime_bound_le]
  let z' : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then w.map_105 pr (stable_under_fiber_extension h.choose) else 0
  have hz' : ∀ v, z' (nd v) = w.dist_le_of_rare_residue_error P (stable_under_fiber_extension v) := by
    intro v
    have h : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    show (if h : ∃ v', nd v' = nd v then w.map_105 pr (stable_under_fiber_extension h.choose) else 0) = _
    rw [dif_pos h, hinj h.choose_spec, h_loc_10644]
  have h_le_7456 : finite_point_modification (P : ℕ) (Finset.univ.image nd) z' s = E'.exi_113 (w.ι P hP s₀, (1 : prime_field_alg_closure P)) := by
    rw [finite_point_modification_eq_data (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, fiber_invariant_smul E' _ hc0, fiber_invariant_eq E' h_loc_13611]
    · exact hnd v
    · exact ((hz' v).trans (h_loc_10644 _)).symm
  have h_loc_3572 : paired_integrals_eq_diagonal ((w.A.res P).M.Sub Unit) = 1 := SiegelGeneratorStep.pairing_singleton_eq_integral (w.A.res P)
  have hGH : dist (w.dist_le_of_rare_residue_error P F) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, (dist (w.dist_le_of_rare_residue_error P (y v)) (z (nd v)) + 2) := by
    calc dist (w.dist_le_of_rare_residue_error P F) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (w.dist_le_of_rare_residue_error P F) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (finite_point_modification (P : ℕ) (Finset.univ.image nd) z' s) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [h_le_7456, h_loc_10644]; exact h_le_776.le
          · exact dist_finite_modification_le (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (w.dist_le_of_rare_residue_error P (stable_under_fiber_extension v)) (z (nd v)) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          exact congrArg (δ / 2 + ·) (Finset.sum_congr rfl fun v _ => by rw [hz' v])
      _ ≤ δ / 2 + ∑ v, (dist (w.dist_le_of_rare_residue_error P (y v)) (z (nd v)) + 2) := by
          refine add_le_add_right (Finset.sum_le_sum fun (v : Fin k) _ => ?_) (δ / 2)
          have h1 : dist (w.dist_le_of_rare_residue_error P (stable_under_fiber_extension v)) (w.dist_le_of_rare_residue_error P (y v)) ≤ 2 := by
            rw [h_loc_10644, h_loc_10644]; exact (MaskedCoefficientBounds.dist_map_to_residue_field_le w.toMaskedCoefficientBounds pr _ _).trans (h_arg_65 v)
          have h2 := dist_triangle (w.dist_le_of_rare_residue_error P (stable_under_fiber_extension v)) (w.dist_le_of_rare_residue_error P (y v)) (z (nd v))
          linarith
  have h_le_3031 : (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average := by
    rw [projection_finite_modification (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z) (s := s),
      Finset.sum_image (fun a _ b _ h => hinj h)]
  have h_mem_2130 : dist (w.dist_le_of_rare_residue_error P F).exists_maximal_ideal_of_valuation (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ≤
      dist (w.dist_le_of_rare_residue_error P F) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) +
        |(finite_point_modification (P : ℕ) (Finset.univ.image nd) z s).mul_volume_ball_le_lintegral_of_circle_average| := by
    set G := w.dist_le_of_rare_residue_error P F
    set H := finite_point_modification (P : ℕ) (Finset.univ.image nd) z s
    have h1 := Mri_100.dist_sq_eq_base_add_coord_sq h_loc_3572 G.exists_maximal_ideal_of_valuation H
    rw [Mri_100.valuation_projection_idem h_loc_3572, Mri_100.filtration_invariant_eq_zero h_loc_3572] at h1
    have h2 := Mri_100.dist_normalize_le_of_zero h_loc_3572 G H
    have h3 := dist_nonneg (x := G.exists_maximal_ideal_of_valuation) (y := H.exists_maximal_ideal_of_valuation)
    have h4 := dist_nonneg (x := G.exists_maximal_ideal_of_valuation) (y := H)
    have h5 := dist_nonneg (x := G) (y := H)
    have abv_100 := abs_nonneg H.mul_volume_ball_le_lintegral_of_circle_average
    have h7 := sq_abs H.mul_volume_ball_le_lintegral_of_circle_average
    have hb2 : dist G.exists_maximal_ideal_of_valuation H.exists_maximal_ideal_of_valuation ^ 2 ≤ dist G H ^ 2 := by nlinarith only [h2, h3]
    have polynomial_differentiation : dist G.exists_maximal_ideal_of_valuation H ^ 2 ≤ (dist G H + |H.mul_volume_ball_le_lintegral_of_circle_average|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, abv_100]
    nlinarith only [polynomial_differentiation, h4, h5, abv_100]
  have h_loc_13927 : w.dist_le_of_rare_residue_error P F.exists_maximal_ideal_of_valuation = (w.dist_le_of_rare_residue_error P F).exists_maximal_ideal_of_valuation := by
    rw [h_loc_10644, h_loc_10644]; exact GradedCoefficientSystem.map_residue_centered (Z := w.res pr) (y := F)
  calc dist (w.dist_le_of_rare_residue_error P F.exists_maximal_ideal_of_valuation) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s)
      = dist (w.dist_le_of_rare_residue_error P F).exists_maximal_ideal_of_valuation (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) := by rw [h_loc_13927]
    _ ≤ dist (w.dist_le_of_rare_residue_error P F) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) +
        |(finite_point_modification (P : ℕ) (Finset.univ.image nd) z s).mul_volume_ball_le_lintegral_of_circle_average| := h_mem_2130
    _ ≤ δ / 2 + ∑ v, (dist (w.dist_le_of_rare_residue_error P (y v)) (z (nd v)) + 2) + |∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average| := by
        rw [h_le_3031] at *
        linarith
    _ ≤ ∑ v, dist (w.dist_le_of_rare_residue_error P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average| := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticMatrixMeasure
