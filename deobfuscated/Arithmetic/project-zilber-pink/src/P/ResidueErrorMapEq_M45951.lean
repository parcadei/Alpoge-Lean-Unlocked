module
public import P.BaseChangeCompatibility_M95510
public import P.HomogeneousSpanEqCoreRelation_M00286
public import P.UniformFamilyIntegralBound_M08896
public import P.SqrtLogLeCubicSub_M39198
public import P.RationalPointEstimate_M01803
import P.EventuallyAndOfFieldExtensions_M51302
import P.ExistsMaximalIdealOfValuation_M25131
import P.MapToResidueFieldSmul_M56492
import P.DistNormalizedEqAbsShift_M03228
import P.PairingSingletonEqIntegral_M94734
import P.ObservableRelationPrimePowerZeroOne_M72875
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
import P.IndependentSumMatrixEstimate_M99878

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem residue_error_map_eq (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (y : w.W.M.F) :
    w.dist_le_of_rare_residue_error P y = (w.res (w.pair_of_node_eq_some P hP)).map_105 y := by
  unfold FlatUltrafilterModel.dist_le_of_rare_residue_error
  rw [dif_pos hP]
  rfl

private theorem residue_transform_commutes_with_weight (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (A : ℝ≥0) (y : w.W.M.F) :
    w.dist_le_of_rare_residue_error P (y.prime_weight_bound_of_uniform_estimate A) = (w.dist_le_of_rare_residue_error P y).prime_weight_bound_of_uniform_estimate A := by
  rw [residue_error_map_eq w hP, residue_error_map_eq w hP]
  exact GradedCoefficientSystem.map_prime_weight_bound _ A y

private theorem residue_approximation_dist (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (y : w.W.M.F) :
    w.dist_le_of_rare_residue_error P y.exists_maximal_ideal_of_valuation = (w.dist_le_of_rare_residue_error P y).exists_maximal_ideal_of_valuation := by
  rw [residue_error_map_eq w hP, residue_error_map_eq w hP]
  exact GradedCoefficientSystem.map_residue_centered _ y

private theorem residue_transform_preserves_norm (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (y : w.W.M.F) :
    (w.dist_le_of_rare_residue_error P y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average ∧ isi_100 (w.dist_le_of_rare_residue_error P y) = isi_100 y := by
  rw [residue_error_map_eq w hP]
  exact MaskedCoefficientBounds.residue_map_preserves_invariants w.toMaskedCoefficientBounds (w.pair_of_node_eq_some P hP) y

theorem residue_disagreement_bound (w : FlatUltrafilterModel L) {P : Nat.Primes} {n : ℕ} {τ₁ τ₂ : ℝ} {E E' : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)}
    {V : σ → characteristic_locus → 𝓞 L} (hE : w.prime_power_residue_condition_1 P n τ₁ E V) (hle_121 : w.prime_power_residue_condition_1 P n τ₂ E' V) (α : σ) :
    thi_100 (fun o => E α o ≠ E' α o) ≤ τ₁ + τ₂ := by
  have h := ModularMeasure_3.measure_or_le (hE.2 α) (hle_121.2 α)
  refine le_trans (ModularMeasure_3.event_functional_mono fun o ho => ?_) h
  by_contra hc
  push_neg at hc
  exact ho (hc.1.trans hc.2.symm)

theorem FlatUltrafilterModel.rational_point_estimate (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → characteristic_locus → 𝓞 L} (ht : w.SublatticeShiftAndTailConditions ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) {ν : ℝ} (hν : 1 ≤ ν) (h_loc_12526 : ν ≤ S ^ 2)
    (h_loc_6445 : ∀ P ∈ ω.S, ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), (siegel_uniformization_1 fun o α => E α o) →
      isi_100 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E) ≤ ν)
    (E : (P : Nat.Primes) → σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.prime_power_residue_condition_1 P n (4 * local_component_lifting S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ S + 1) (has_independent_restrictions : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (h_loc_8553 : ω.hol_101 (S⁻¹ ^ 9) fun P => dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.prime_weight_estimate ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + (e * (1 + 1 / S) + 1 / S)) B (e + 1 / S) := by
  classical
  obtain ⟨⟨hS, -, -, -⟩, hIn, -⟩ := hreg
  have hS0 : 0 < S := by linarith
  obtain ⟨-, hcard, htP⟩ := ht
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := ω.seven_le_mem
  have h_ne_zero_861 : 0 ≤ 20 * ν * Real.sqrt (1 + Real.log (ν * S)) := by positivity
  have h_loc_241 : 20 * ν * Real.sqrt (1 + Real.log (ν * S)) ≤ S ^ 3 - 2 * S ^ 2 := sqrt_log_le_cubic_sub hS hν h_loc_12526
  have htail : ∀ P ∈ ω.S, ∀ E' : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), (siegel_uniformization_1 fun o α => E' α o) →
      dist (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E') ((w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E').prime_weight_bound_of_uniform_estimate (20 * ν * Real.sqrt (1 + Real.log (ν * S))).toNNReal) ≤
        1 / (3 * S) := fun P hP E' hle_121 =>
    gaussian_tail_scale_bound (fun k => w.exists_derivation_over_algebraic_extension.cone_even_moment_bound P (h7 P hP) (htP P hP).1 hle_121 k) hS hν h_loc_12526 (h_loc_6445 P hP E' hle_121)
  generalize h_arg_14139 : 20 * ν * Real.sqrt (1 + Real.log (ν * S)) = A at h_ne_zero_861 h_loc_241 htail ⊢
  have ha0 : ((A.toNNReal : ℝ≥0) : ℝ) = A := Real.coe_toNNReal _ h_ne_zero_861
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hg P)) has_independent_restrictions
  have h_lt_1244 : 0 < S⁻¹ := inv_pos.2 hS0
  have h_mem_1493 : S⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have hsS : S⁻¹ * S = 1 := inv_mul_cancel₀ hS0.ne'
  have h_loc_20897 : 1 / S = S⁻¹ := one_div S
  have h_loc_20295 : 1 / (3 * S) = S⁻¹ / 3 := by rw [one_div, mul_inv]; ring
  have h_loc_21451 : ∀ P ∈ ω.S, ∀ E' : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), (siegel_uniformization_1 fun o α => E' α o) →
      (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E').mul_volume_ball_le_lintegral_of_circle_average = 0 := fun P hP E' hle_121 => w.exists_derivation_over_algebraic_extension.projection_coloring_eq_zero_1 P (h7 P hP) (htP P hP).1 hle_121
  have h_le_3629 : ∀ P ∈ ω.S, ∀ E' : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), (siegel_uniformization_1 fun o α => E' α o) →
      dist ((w.dist_le_of_rare_residue_error P y).prime_weight_bound_of_uniform_estimate A.toNNReal) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E') ≤
        dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E') + 1 / (3 * S) := by
    intro P hP E' hle_121
    have h1 : dist ((w.dist_le_of_rare_residue_error P y).prime_weight_bound_of_uniform_estimate A.toNNReal) ((w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E').prime_weight_bound_of_uniform_estimate A.toNNReal) ≤
        dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E') := by
      simpa using (Mri_100.lipschitz_scaled_projection A.toNNReal).dist_le_mul (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E')
    have h2 := htail P hP E' hle_121
    rw [dist_comm] at h2
    exact (dist_triangle _ ((w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E').prime_weight_bound_of_uniform_estimate A.toNNReal) _).trans (add_le_add h1 h2)
  have billion_le_parameter : S⁻¹ ^ 9 ≤ S⁻¹ / 2 := by
    have h_loc_9582 : S⁻¹ ^ 8 ≤ 1 / 2 :=
      le_trans (pow_le_of_le_one h_lt_1244.le (by linarith) (by norm_num)) (by linarith)
    calc S⁻¹ ^ 9 = S⁻¹ ^ 8 * S⁻¹ := pow_succ _ _
      _ ≤ 1 / 2 * S⁻¹ := by gcongr
      _ = S⁻¹ / 2 := by ring
  have hε : S⁻¹ ^ 9 < 1 := by linarith
  obtain ⟨P0, hP0, h_ne_zero_368, hg0⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists_good_point_le_mean_bound ω h_loc_8553 hε g hg has_independent_restrictions
  have h_ne_zero_260 : g P0 ≤ e * (1 + 1 / S) := by
    refine hg0.trans ?_
    rw [div_le_iff₀ (by linarith), h_loc_20897]
    have shifted_commutator_sandwich_eq_zero : e * S⁻¹ ^ 9 ≤ e * (S⁻¹ / 2) := mul_le_mul_of_nonneg_left billion_le_parameter he0
    have mul_106 : e * S⁻¹ * S⁻¹ ^ 9 ≤ e * S⁻¹ * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg he0 h_lt_1244.le)
    have : e * (1 + S⁻¹) * (1 - S⁻¹ ^ 9) = e + e * S⁻¹ - e * S⁻¹ ^ 9 - e * S⁻¹ * S⁻¹ ^ 9 := by ring
    rw [this]; linarith
  have h_le_1540 : |(y.prime_weight_bound_of_uniform_estimate A.toNNReal).mul_volume_ball_le_lintegral_of_circle_average| ≤ e * (1 + 1 / S) + 1 / S := by
    have h_loc_4456 : siegel_uniformization_1 fun o α => E P0 α o := (hE P0 hP0).1
    have h1 := (Ari_102.PrimeLocalAnalysis.dist_normalize_le_of_zero (SiegelGeneratorStep.pairing_singleton_eq_integral _) ((w.dist_le_of_rare_residue_error P0 y).prime_weight_bound_of_uniform_estimate A.toNNReal)
      (h_loc_21451 P0 hP0 (E P0) h_loc_4456)).2
    have hm : ((w.dist_le_of_rare_residue_error P0 y).prime_weight_bound_of_uniform_estimate A.toNNReal).mul_volume_ball_le_lintegral_of_circle_average = (y.prime_weight_bound_of_uniform_estimate A.toNNReal).mul_volume_ball_le_lintegral_of_circle_average := by
      rw [← residue_transform_commutes_with_weight w (hIn hP0), (residue_transform_preserves_norm w (hIn hP0) _).1]
    rw [hm] at h1
    have h2 := h_le_3629 P0 hP0 (E P0) h_loc_4456
    have det_eq_weight_two_minor : S⁻¹ ^ 2 + 1 / (3 * S) ≤ 1 / S := by rw [h_loc_20295, h_loc_20897]; nlinarith
    linarith [h_ne_zero_368]
  have hyr : w.IsRat (y.prime_weight_bound_of_uniform_estimate A.toNNReal).exists_maximal_ideal_of_valuation (A + (e * (1 + 1 / S) + 1 / S)) B := by
    refine (hy.prime_weight_bound_of_uniform_estimate A.toNNReal).mono ?_ le_rfl
    rw [ha0]; linarith [h_le_1540]
  have h_le_7125 : A + (e * (1 + 1 / S) + 1 / S) ≤ S ^ 3 := by
    have h1 : e * (1 + 1 / S) ≤ (S + 1) * (1 + 1 / 100) :=
      mul_le_mul he (by rw [h_loc_20897]; linarith) (by positivity) (by linarith)
    have h2 : 1 / S ≤ 1 / 100 := by rw [h_loc_20897]; exact h_mem_1493
    nlinarith
  set Q : Nat.Primes → Prop := fun P => dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2 with h_loc_22225
  set c0 : ℝ := S⁻¹ ^ 2 + S⁻¹ ^ 4 + 1 / (3 * S) with hc0
  have h_le_5496 : 0 ≤ c0 := by positivity
  have h_le_8099 : 0 ≤ A + (e * (1 + 1 / S) + 1 / S) + ν := by positivity
  refine ⟨(y.prime_weight_bound_of_uniform_estimate A.toNNReal).exists_maximal_ideal_of_valuation, fun P => g P + c0 + (if ¬ Q P then A + (e * (1 + 1 / S) + 1 / S) + ν else 0),
    hyr, ?_, ?_, ?_⟩
  · intro P
    dsimp only
    split_ifs <;> linarith [hg P]
  · dsimp only
    have hw : ∀ P, ω.w P * (g P + c0 + (if ¬ Q P then A + (e * (1 + 1 / S) + 1 / S) + ν else 0)) =
        ω.w P * g P + ω.w P * c0 + (if ¬ Q P then ω.w P * (A + (e * (1 + 1 / S) + 1 / S) + ν) else 0) := by
      intro P; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun P _ => hw P), Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ω.sum_fiber_eq_sum_sigma, ← Finset.sum_filter, ← Finset.sum_mul]
    have h_loc_9509 : ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ S⁻¹ ^ 9 := by
      have h := h_loc_8553
      unfold indexed_polynomial_family_parameter_condition.hol_101 at h
      convert h using 3
    have h_ne_zero_677 : 0 ≤ ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P := Finset.sum_nonneg fun P _ => ω.nonneg P
    have hb : (∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P) * (A + (e * (1 + 1 / S) + 1 / S) + ν) ≤
        S⁻¹ ^ 9 * (2 * S ^ 3) := by
      have : A + (e * (1 + 1 / S) + 1 / S) + ν ≤ 2 * S ^ 3 := by nlinarith
      exact mul_le_mul h_loc_9509 this h_le_8099 (by positivity)
    have abv_100 : S⁻¹ ^ 9 * (2 * S ^ 3) = 2 * S⁻¹ ^ 6 := by
      rw [show S⁻¹ ^ 9 * (2 * S ^ 3) = 2 * S⁻¹ ^ 6 * (S⁻¹ * S) ^ 3 by ring, hsS]; ring
    have hfin : c0 + 2 * S⁻¹ ^ 6 ≤ 1 / S := by
      rw [hc0, h_loc_20295, h_loc_20897]
      have definable_formula_exists_arrays : S⁻¹ ^ 2 ≤ S⁻¹ / 100 := by nlinarith
      have definable_exists_finite_coefficient_data : S⁻¹ ^ 4 ≤ S⁻¹ / 100 := by
        have : S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one h_lt_1244.le (by linarith) (by norm_num)
        linarith
      have definable_determinant_product_equations : S⁻¹ ^ 6 ≤ S⁻¹ / 100 := by
        have : S⁻¹ ^ 6 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one h_lt_1244.le (by linarith) (by norm_num)
        linarith
      linarith
    linarith
  · intro P hP E' hle_121
    dsimp only
    have h_loc_10644 : w.dist_le_of_rare_residue_error P (y.prime_weight_bound_of_uniform_estimate A.toNNReal).exists_maximal_ideal_of_valuation = ((w.dist_le_of_rare_residue_error P y).prime_weight_bound_of_uniform_estimate A.toNNReal).exists_maximal_ideal_of_valuation := by
      rw [residue_approximation_dist w (hIn hP), residue_transform_commutes_with_weight w (hIn hP)]
    rw [h_loc_10644]
    have h_loc_19829 : siegel_uniformization_1 fun o α => E' α o := hle_121.1
    by_cases hq : Q P
    · have h1 := (Ari_102.PrimeLocalAnalysis.dist_normalize_le_of_zero (SiegelGeneratorStep.pairing_singleton_eq_integral _) ((w.dist_le_of_rare_residue_error P y).prime_weight_bound_of_uniform_estimate A.toNNReal)
        (h_loc_21451 P hP E' h_loc_19829)).1
      have h2 := h_le_3629 P hP E' h_loc_19829
      have h_le_4907 : 0 ≤ 5 * local_component_lifting S := by unfold local_component_lifting; positivity
      have hτ1 : 5 * local_component_lifting S ≤ 1 := by
        unfold local_component_lifting
        have : S⁻¹ ^ 20 ≤ S⁻¹ := pow_le_of_le_one h_lt_1244.le (by linarith) (by norm_num)
        linarith
      have hd := w.exists_derivation_over_algebraic_extension.weighted_residue_comparison P (htP P hP).1 (ϱ := S) (fun α m μ => (htP P hP).2.1 α m μ) (hE P hP).1 h_loc_19829
        h_le_4907 hτ1 (fun α => by have := com_125.Field.Quantitative_1.residue_disagreement_bound w (hE P hP) hle_121 α; linarith)
      have hle_124 : 0 ≤ (n : ℝ) * Real.log P := mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (P.2.one_lt.le)))
      have hk := scaled_entropy_error_le_inv_pow hS h_le_4907 le_rfl hle_124 (htP P hP).2.2.1
      have hκ : 0 ≤ int_to_lex_product (5 * local_component_lifting S) (n * Real.log P) := Real.sqrt_nonneg _
      have h3 : dist (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (E P)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E') ≤ S⁻¹ ^ 4 := by
        calc dist (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (E P)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E')
            ≤ 4 * S * Fintype.card σ * int_to_lex_product (5 * local_component_lifting S) (n * Real.log P) := hd
          _ ≤ 4 * S * S * int_to_lex_product (5 * local_component_lifting S) (n * Real.log P) := by gcongr
          _ ≤ S⁻¹ ^ 4 := hk
      have hq' : dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2 := hq
      have h4 : dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E') ≤ g P + S⁻¹ ^ 2 + S⁻¹ ^ 4 :=
        (dist_triangle _ (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (E P)) _).trans (add_le_add hq' h3)
      simp only [hq, not_true_eq_false, if_false, add_zero]
      rw [hc0]
      linarith
    · have hn1 : isi_100 (((w.dist_le_of_rare_residue_error P y).prime_weight_bound_of_uniform_estimate A.toNNReal).exists_maximal_ideal_of_valuation) ≤ A + (e * (1 + 1 / S) + 1 / S) := by
        rw [← h_loc_10644, (residue_transform_preserves_norm w (hIn hP) _).2]
        exact (hyr.range.exists_uniform_weight_power_bound w.W.mass).1
      have hn2 := h_loc_6445 P hP E' h_loc_19829
      have h5 := dist_le_add_local_test_norms (((w.dist_le_of_rare_residue_error P y).prime_weight_bound_of_uniform_estimate A.toNNReal).exists_maximal_ideal_of_valuation) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E')
      have abv_100 : dist (((w.dist_le_of_rare_residue_error P y).prime_weight_bound_of_uniform_estimate A.toNNReal).exists_maximal_ideal_of_valuation) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E') ≤
          A + (e * (1 + 1 / S) + 1 / S) + ν := h5.trans (add_le_add hn1 hn2)
      simp only [hq, not_false_eq_true, if_true]
      linarith [hg P]

end com_125.Field.Quantitative_1
