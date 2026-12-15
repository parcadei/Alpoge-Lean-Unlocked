module
public import P.ExistsWeightApproximation_M67128
public import P.EventuallyAndOfFieldExtensions_M51302
import P.EqOfRatioCoordinates_M20194
import P.FinitePointModificationCongr_M12300
import P.LogQuadraticBound_M64423
import P.ExistsFiniteFiberOffExceptionalSet_M49581
import P.MatrixActionMemOfMapsLe_M07785
import P.GeneratedSublatticeOfWeightParity_M54562
import P.DistNormalizedEqAbsShift_M03228
import P.PairingSingletonEqIntegral_M94734
import P.DistNormalizeLeOfZero_M88122

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A}

open Classical in
theorem det_one_family_estimate (hA : d.UniformBoxBounds 2000) (ω : indexed_polynomial_family_parameter_condition) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1)
    {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v w => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std w 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, valued_linear_size (exists_factorial_unit_threshold_of_std v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * p.1 + exists_factorial_unit_threshold_of_std v 0 1 * p.2 ≠ 0)
    (h_le_6175 : 1 ≤ Hn) (exh_100 : Real.log Hn ≤ S) (h_loc_19600 : ht p ≤ Real.log Hn) {y : Fin k → A.M.F} {R : ℝ} {B : Fin k → ℝ}
    (hy : ∀ v, IsRat d (y v) R (B v)) (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ w, IsRat d w (k * (R + 3) + 2 * k)
        (∑ v, B v + 4000 * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3)))) ∧
      ω.hol_101 δ fun P => ∀ nd : Fin k → OnePoint (prime_field_alg_closure P), Function.Injective nd →
        (∀ v, homogeneous_polynomial_of_coeffs (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) → ∀ s : OnePoint (prime_field_alg_closure P), s ∉ Set.range nd →
        (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 * (p.2 : prime_field_alg_closure P) = (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * (p.1 : prime_field_alg_closure P) → ∀ z : OnePoint (prime_field_alg_closure P) → (A.res P).M.F,
          dist (A.map_105 P w) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (A.map_105 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average| := by
  classical
  have h_loc_18941 : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := paired_integrals_unit A
  obtain ⟨u₀, u₁, huv⟩ := id hp
  have h_loc_21698 : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    by_contra hc
    push_neg at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set R' : ℕ := ⌈R⌉₊ + 2 with hR'
  have h_loc_23653 : (k : ℝ) * R' ≤ k * (R + 3) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    · have hlo_118 : 0 ≤ R := (hy ⟨0, hk⟩).range.nonneg_of_filtration_level h_loc_18941
      have h1 : (R' : ℝ) ≤ R + 3 := by
        have := Nat.ceil_lt_add_one hlo_118
        rw [hR']; push_cast; linarith
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
  have h_loc_19368 : ∀ v, ∃ w : A.M.F, A.type_a_weight_parity_condition w ∧ scale_radius_condition w 1 (R' : ℝ) ∧ d.D w ≤ B v ∧ dist w (y v) ≤ 2 ∧
      |w.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 := by
    intro v
    obtain ⟨w, h1, h2, h3, h4, h5⟩ := IsRat.modular_transition hA (hy v) (δ := 1) (R' := (R' : ℝ)) one_pos
      (by rw [hR']; push_cast; have := Nat.le_ceil R; linarith)
    exact ⟨w, h1, h2, h3, by linarith, by linarith⟩
  choose stable_under_fiber_extension h_finite_105 h_arg_6654 h_mem_1693 h_arg_65 h_arg_13051 using h_loc_19368
  have hint : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (stable_under_fiber_extension v) R' := by
    intro v
    obtain ⟨hs, hr⟩ := h_arg_6654 v
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 ((R' : ℝ) + 1) (by linarith)
  have h_loc_12972 : ∀ v, (cast_int_matrix ℚ (exists_factorial_unit_threshold_of_std v)).det = 1 := by
    intro v
    have h1 := (Int.castRingHom ℚ).map_det (exists_factorial_unit_threshold_of_std v)
    rw [RingHom.mapMatrix_apply, dif_105 v] at h1
    simpa [cast_int_matrix] using h1.symm
  obtain ⟨E, h_loc_2030, h_loc_15383, h_loc_6884, h_loc_3017, h_le_943⟩ : ∃ E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k, (∀ v, E.z v = stable_under_fiber_extension v) ∧ E.exists_factorial_unit_threshold_of_std = exists_factorial_unit_threshold_of_std ∧
      E.H = Hn ∧ (∀ v, E.R v = R') ∧ ∀ v, E.g v = cast_int_matrix ℚ (exists_factorial_unit_threshold_of_std v) :=
    ⟨{ g := fun v => cast_int_matrix ℚ (exists_factorial_unit_threshold_of_std v)
       det := fun v => by rw [h_loc_12972 v]; exact one_ne_zero
       exists_uniform_weight_relation := fun v w hvw h => hap hvw (by
         have h2 : ((exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std w 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std w 0 0 : ℤ) : ℚ) = 0 := by
           simp only [cast_int_matrix, Matrix.map_apply] at h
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
       bound := hH }, fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have h_loc_15852 : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [eventually_bounded_family_relation_of_mem_adjoin, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases h_loc_21698 ℚ with h | h
      · exact h h0.1
      · exact h h0.2
    · intro h0
      apply hoff v
      have h2 : ((exists_factorial_unit_threshold_of_std v 0 0 * p.1 + exists_factorial_unit_threshold_of_std v 0 1 * p.2 : ℤ) : ℚ) = 0 := by
        push_cast
        simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, h_le_943, cast_int_matrix, eventually_bounded_family_relation_of_mem_adjoin] using h0
      exact_mod_cast h2
  set F := E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p) with hF
  have h_ne_138 : A.type_a_weight_parity_condition F := DenseRationalPlaceSystem.weight_parity_transform E.toData_1 (fun v => by rw [show E.toData_1.z v = stable_under_fiber_extension v from h_loc_2030 v]; exact h_finite_105 v) (eventually_bounded_family_relation_of_mem_adjoin p)
  have h_loc_8791 : filtration_level_condition F E.arithmetic_compatibility_of_three_comparisons := Lift.filtration_level_of_bounded_integral (PrimeMatrixConstructions.integral_filtration_at_infty E h_loc_15852)
  have h_loc_4914 : F.mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (stable_under_fiber_extension v).mul_volume_ball_le_lintegral_of_circle_average := by
    rw [hF, PrimeMatrixConstructions.projection_weight_eq_sum_1 E h_loc_15852]; simp only [h_loc_2030]
  have h_loc_4634 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R' := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, h_loc_3017]
  have h_le_3196 : |F.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * k := by
    rw [h_loc_4914]
    calc |∑ v, (stable_under_fiber_extension v).mul_volume_ball_le_lintegral_of_circle_average| ≤ ∑ v, |(stable_under_fiber_extension v).mul_volume_ball_le_lintegral_of_circle_average| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => h_arg_13051 v
      _ = 2 * k := by simp [mul_comm]
  have h_finite_24 := hA.log_bound_5 E p hp h_loc_15852
  have h_loc_16078 : ∑ v, d.D (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => by rw [h_loc_2030 v]; exact h_mem_1693 v
  have h_loc_21076 : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  have h_loc_3989 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ S := by rw [h_loc_4634]; linarith
  have hw := IsRat.exists_maximal_ideal_of_valuation hA h_ne_138 h_loc_8791
  have h_loc_23038 : (0 : ℝ) ≤ k * (R + 3) ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact Or.inr hk
    · exact Or.inl (by have := (hy ⟨0, hk⟩).range.nonneg_of_filtration_level h_loc_18941; positivity)
  have h_loc_14147 : (0 : ℝ) < Hn := by exact_mod_cast h_le_6175
  have h_loc_3138 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_le_6175
  have h_le_2133 : d.D F ≤ ∑ v, B v + 4000 * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have h0 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = 0 := by rw [h_loc_4634]; simp
      simp only [h0] at h_finite_24
      simp only [Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h_finite_24 ⊢
      linarith
    · have hlo_118 : 0 ≤ R := (hy ⟨0, hk⟩).range.nonneg_of_filtration_level h_loc_18941
      have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h_loc_1580 : (2 : ℝ) ≤ R' := by rw [hR']; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈R⌉₊]
      have h_loc_1009 : (2 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := by rw [h_loc_4634]; nlinarith only [val_151, h_loc_1580]
      have h_le_5372 : (3 : ℝ) ≤ k * (R + 3) := by nlinarith only [val_151, hlo_118]
      have h_loc_5746 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ k * (R + 3) := by rw [h_loc_4634]; exact h_loc_23653
      have h_lt_691 : (1 : ℝ) ≤ 2 * Hn * (k * (R + 3)) := by
        calc (1 : ℝ) ≤ 2 * 1 * 3 := by norm_num
          _ ≤ 2 * Hn * (k * (R + 3)) := by gcongr
      have h_lt_325 : 0 ≤ Real.log (2 * Hn * (k * (R + 3))) := Real.log_nonneg h_lt_691
      have h_le_6036 : Real.log Hn ≤ Real.log (2 * Hn * (k * (R + 3))) :=
        Real.log_le_log h_loc_14147 (by nlinarith only [h_loc_3138, h_le_5372])
      have h_le_6675 : Real.log (2 * Hn * E.arithmetic_compatibility_of_three_comparisons) ≤ Real.log (2 * Hn * (k * (R + 3))) :=
        Real.log_le_log (by positivity) (by gcongr)
      have hsq : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 ≤ (k * (R + 3)) ^ 2 := pow_le_pow_left₀ h_loc_21076 h_loc_5746 2
      have pol_110 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * ht p ≤ (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by
        have h_le_6442 : ht p ≤ Real.log (2 * Hn * (k * (R + 3))) := h_loc_19600.trans h_le_6036
        calc (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * ht p ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) :=
              mul_le_mul_of_nonneg_left h_le_6442 (sq_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right hsq h_lt_325
      have h1x : (1 : ℝ) ≤ 2 * Hn * E.arithmetic_compatibility_of_three_comparisons := by
        calc (1 : ℝ) ≤ 2 * 1 * 2 := by norm_num
          _ ≤ 2 * Hn * E.arithmetic_compatibility_of_three_comparisons := by gcongr
      have polynomial_relation_iff : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * Hn * E.arithmetic_compatibility_of_three_comparisons) ≤
          (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) :=
        mul_le_mul hsq h_le_6675 (Real.log_nonneg h1x) (sq_nonneg _)
      have h_loc_1812 : 0 ≤ (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by positivity
      rw [h_loc_6884] at h_finite_24
      linarith only [h_finite_24, h_loc_16078, pol_110, polynomial_relation_iff, h_loc_1812]
  refine ⟨F.exists_maximal_ideal_of_valuation, hw.mono (by rw [h_loc_4634]; linarith) h_le_2133, ?_⟩
  obtain ⟨eventually_common_zero_condition, h_arg_2681, h_arg_5702, h_arg_8948⟩ := hA.goodReduction E
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.arithmetic_compatibility_of_three_comparisons * (∑ v, d.D (E.z v) + 2000 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) with hX
  have h_loc_9068 : X ≤ 2 * S * (S + 6000 * S ^ 3) := by
    have hS0 : 0 < S := by linarith
    have exh_100 : Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ 3 * S := by
      rcases eq_or_lt_of_le h_loc_21076 with h0 | h0
      · rw [← h0]; simp; linarith
      · have h2 : Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) = Real.log 2 + Real.log E.H + Real.log E.arithmetic_compatibility_of_three_comparisons := by
          have h_ne_zero_173 : (0 : ℝ) < E.H := by rw [h_loc_6884]; exact h_loc_14147
          rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) h_ne_zero_173.ne']
        have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have h4 : Real.log E.arithmetic_compatibility_of_three_comparisons ≤ E.arithmetic_compatibility_of_three_comparisons - 1 := Real.log_le_sub_one_of_pos h0
        have h5 : Real.log (E.H : ℝ) ≤ S := by rw [h_loc_6884]; exact exh_100
        linarith
    have hle_124 : 0 ≤ Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := by
      rcases eq_or_lt_of_le h_loc_21076 with h0 | h0
      · rw [← h0]; simp
      · apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := by
          have : 0 < E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast h0
          exact_mod_cast this
        have h2 : (1 : ℝ) ≤ E.H := by rw [h_loc_6884]; exact h_loc_3138
        nlinarith
    have combine_arithmetic_bounds : ∑ v, d.D (E.z v) + 2000 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ S + 6000 * S ^ 3 := by
      have h1 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ h_loc_21076 h_loc_3989 2
      have h2 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ S ^ 2 * (3 * S) :=
        mul_le_mul h1 exh_100 hle_124 (sq_nonneg _)
      have h3 : S ^ 2 * (3 * S) = 3 * S ^ 3 := by ring
      linarith only [h_loc_16078, hB, h2, h3]
    have h_loc_2407 : 0 ≤ S + 6000 * S ^ 3 := by positivity
    calc X = 2 * E.arithmetic_compatibility_of_three_comparisons * (∑ v, d.D (E.z v) + 2000 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) := rfl
      _ ≤ 2 * E.arithmetic_compatibility_of_three_comparisons * (S + 6000 * S ^ 3) := mul_le_mul_of_nonneg_left combine_arithmetic_bounds (by positivity)
      _ ≤ 2 * S * (S + 6000 * S ^ 3) := by gcongr
  let f : Nat.Primes → ℝ := fun P => 16 * E.arithmetic_compatibility_of_three_comparisons * eventually_common_zero_condition P / δ ^ 2
  have eq_zero_of_rat_mul_integral : ∀ P, 0 ≤ f P := fun P => by have := h_arg_2681 P; positivity
  have h_loc_16559 : ∑ P ∈ ω.S, f P * Real.log P ≤ 16 * E.arithmetic_compatibility_of_three_comparisons * X / δ ^ 2 := by
    calc ∑ P ∈ ω.S, f P * Real.log P = 16 * E.arithmetic_compatibility_of_three_comparisons / δ ^ 2 * ∑ P ∈ ω.S, eventually_common_zero_condition P * Real.log P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f]
          ring
      _ ≤ 16 * E.arithmetic_compatibility_of_three_comparisons / δ ^ 2 * X := mul_le_mul_of_nonneg_left (h_arg_5702 ω.S) (by positivity)
      _ = 16 * E.arithmetic_compatibility_of_three_comparisons * X / δ ^ 2 := by ring
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.weighted_markov_bound ω f eq_zero_of_rat_mul_integral (K := 1) one_pos h_loc_16559)
    (scale_quotient_le_delta hS hδ h_loc_21076 h_loc_3989 h_loc_9068 hΛ) ?_
  intro P _ hfP nd hinj hnd s hs exists_bounded_automorphy_factor_1 z
  have h_loc_5825 : 4 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * eventually_common_zero_condition P < (δ / 2) ^ 2 := by
    have h1 : 16 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * eventually_common_zero_condition P < δ ^ 2 := by
      have := hfP
      simp only [f] at this
      rwa [div_lt_one (by positivity)] at this
    have h2 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [h2]
    linarith only [h1]
  have height_bihomogeneous_le : ∀ v, ((exists_factorial_unit_threshold_of_std v 0 0 : ℤ) : prime_field_alg_closure P) ≠ 0 ∨ ((exists_factorial_unit_threshold_of_std v 0 1 : ℤ) : prime_field_alg_closure P) ≠ 0 := by
    intro v
    by_contra hc
    push_neg at hc
    have h1 := congrArg (fun x : ℤ => (x : prime_field_alg_closure P)) ((Matrix.det_fin_two (exists_factorial_unit_threshold_of_std v)).symm.trans (dif_105 v))
    simp [hc.1, hc.2] at h1
  obtain ⟨c, hc0, hcs⟩ := exists_proportional_pair (h_loc_21698 (prime_field_alg_closure P)) exists_bounded_automorphy_factor_1
  have h_loc_15530 : ∀ v, homogeneous_polynomial_of_coeffs (exists_factorial_unit_threshold_of_std v) ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P)) ≠ 0 := by
    intro v h0
    apply hs
    refine ⟨v, eq_of_ratio_coordinates (height_bihomogeneous_le v) (hnd v) ?_⟩
    rw [hcs]
    simp only [homogeneous_polynomial_of_coeffs, Prod.smul_mk, smul_eq_mul] at h0 ⊢
    linear_combination c * h0
  have h_loc_1978 : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std w 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std w 0 0 := by
    intro v w hvw hdvd
    apply hvw
    apply hinj
    have hm : ((exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std w 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std w 0 0 : ℤ) : prime_field_alg_closure P) = 0 :=
      (CharP.intCast_eq_zero_iff (prime_field_alg_closure P) P _).2 hdvd
    push_cast at hm
    apply eq_of_ratio_coordinates (height_bihomogeneous_le v) (hnd v)
    have hw := hnd w
    simp only [homogeneous_polynomial_of_coeffs] at hw
    rcases height_bihomogeneous_le w with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination ((exists_factorial_unit_threshold_of_std v 0 0 : ℤ) : prime_field_alg_closure P) * hw - (weighted_atlas_transform.field_range_le_of_ratios_generate (nd w)).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (weighted_atlas_transform.field_range_le_of_ratios_generate (nd w)).1 * hm + ((exists_factorial_unit_threshold_of_std v 0 1 : ℤ) : prime_field_alg_closure P) * hw
  obtain ⟨E', hle_121⟩ := E.exists_valuation_ring_specialization P (by rw [h_loc_15383]; exact h_loc_1978)
  have h_loc_13611 : E'.uniform_polynomial_criterion ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases h_loc_21698 (prime_field_alg_closure P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have := h_loc_15530 v
      simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hle_121.1 v, h_loc_15383, cast_int_matrix, homogeneous_polynomial_of_coeffs] using this
  have h_le_776 : dist (A.map_105 P F) (E'.exi_113 ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P))) < δ / 2 := by
    have h := (h_arg_8948 P E' hle_121).2 p h_loc_13611
    have h0 := dist_nonneg (x := A.map_105 P F) (y := E'.exi_113 ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P)))
    nlinarith only [h, h0, h_loc_5825, prime_bound_le]
  let z' : OnePoint (prime_field_alg_closure P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.map_105 P (stable_under_fiber_extension h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.map_105 P (stable_under_fiber_extension v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    simp only [z', dif_pos h]
    rw [hinj h.choose_spec]
  have h_le_7456 : finite_point_modification (P : ℕ) (Finset.univ.image nd) z' s = E'.exi_113 ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P)) := by
    rw [finite_point_modification_eq_data (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, fiber_invariant_smul E' _ hc0, fiber_invariant_eq E' h_loc_13611]
    · have := hnd v
      simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hle_121.1 v, h_loc_15383, cast_int_matrix, homogeneous_polynomial_of_coeffs] using this
    · rw [hle_121.2.1 v, hz' v, h_loc_2030 v]
  have h_loc_3572 : paired_integrals_eq_diagonal ((A.res P).M.Sub Unit) = 1 := SiegelGeneratorStep.pairing_singleton_eq_integral (A.res P)
  have hGH : dist (A.map_105 P F) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, (dist (A.map_105 P (y v)) (z (nd v)) + 2) := by
    calc dist (A.map_105 P F) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (A.map_105 P F) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (finite_point_modification (P : ℕ) (Finset.univ.image nd) z' s) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [h_le_7456]; exact h_le_776.le
          · exact dist_finite_modification_le (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (A.map_105 P (stable_under_fiber_extension v)) (z (nd v)) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          simp only [hz']
      _ ≤ δ / 2 + ∑ v, (dist (A.map_105 P (y v)) (z (nd v)) + 2) := by
          gcongr with v
          calc dist (A.map_105 P (stable_under_fiber_extension v)) (z (nd v))
              ≤ dist (A.map_105 P (stable_under_fiber_extension v)) (A.map_105 P (y v)) + dist (A.map_105 P (y v)) (z (nd v)) :=
                dist_triangle _ _ _
            _ ≤ 2 + dist (A.map_105 P (y v)) (z (nd v)) := by
                gcongr
                exact (dist_map_to_residue_field_le P _ _).trans (h_arg_65 v)
            _ = dist (A.map_105 P (y v)) (z (nd v)) + 2 := by ring
  have h_le_3031 : (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average := by
    rw [projection_finite_modification (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z) (s := s),
      Finset.sum_image (fun a _ b _ h => hinj h)]
  have h_mem_2130 : dist (A.map_105 P F).exists_maximal_ideal_of_valuation (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ≤
      dist (A.map_105 P F) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) +
        |(finite_point_modification (P : ℕ) (Finset.univ.image nd) z s).mul_volume_ball_le_lintegral_of_circle_average| := by
    set G := A.map_105 P F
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
  calc dist (A.map_105 P F.exists_maximal_ideal_of_valuation) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s)
      = dist (A.map_105 P F).exists_maximal_ideal_of_valuation (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) := by rw [Lift.map_residue_centered]
    _ ≤ dist (A.map_105 P F) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) +
        |(finite_point_modification (P : ℕ) (Finset.univ.image nd) z s).mul_volume_ball_le_lintegral_of_circle_average| := h_mem_2130
    _ ≤ δ / 2 + ∑ v, (dist (A.map_105 P (y v)) (z (nd v)) + 2) + |∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average| := by
        rw [h_le_3031] at *
        linarith
    _ ≤ ∑ v, dist (A.map_105 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average| := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

end com_125
