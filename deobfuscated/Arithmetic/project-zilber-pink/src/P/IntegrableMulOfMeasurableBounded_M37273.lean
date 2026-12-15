module

public import P.ProjectivePairVanishing_M65303
public import P.IntegrableMulLocalMeans_M45489

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.ResidueIntegration_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 com_125.Cone

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a c : ℕ → ℝ → ℝ≥0}

omit [Fact (Nat.Prime p)] in
private theorem projective_weight_const_le (hk : 1 ≤ N.card) (m : ℕ) (μ : ℝ) :
    (projective_family_weight N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * ((a m μ - c m μ : ℝ≥0) : ℝ) := by
  unfold projective_family_weight
  simp only [Pi.sub_apply, Finset.sum_const, nsmul_eq_mul]
  set D : ℝ := ((a m μ - c m μ : ℝ≥0) : ℝ) with hD
  have hD0 : 0 ≤ D := NNReal.coe_nonneg _
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have combine_arithmetic_bounds : N.card * (2 * min D μ - D) - 2 * μ ≤ N.card * D := by
    rcases le_or_gt 0 μ with h | h
    · have : 2 * min D μ - D ≤ D := by have := min_le_left D μ; linarith
      nlinarith
    · have hm : min D μ = μ := min_eq_right (by linarith)
      rw [hm]
      have h1 : (1 : ℝ) ≤ N.card := by exact_mod_cast hk
      nlinarith
  rcases le_total 0 (N.card * (2 * min D μ - D) - 2 * μ) with h | h
  · rw [Real.coe_toNNReal _ h]; exact combine_arithmetic_bounds
  · rw [Real.toNNReal_of_nonpos h]; simp only [NNReal.coe_zero]; positivity

omit [Fact (Nat.Prime p)] in
private theorem residue_monomial_bound (hk : 3 ≤ N.card) {pair_indexed_matrix lo hi : ℝ} (m : ℕ) (μ : ℝ) (weight_le : (a m μ : ℝ) ≤ pair_indexed_matrix)
    (hca : c m μ ≤ a m μ)
    (weight_difference_bound : (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ pair_indexed_matrix) :
    N.card * lo * (a m μ : ℝ) - pair_indexed_matrix ^ 2 ≤
      lo * ((((∑ _v ∈ N, (a m μ + c m μ)) - projective_family_weight N ((fun _ => a) - fun _ => c) m μ) / 2 : ℝ≥0) : ℝ) +
        (projective_family_weight N ((fun _ => a) - fun _ => c) m μ : ℝ) * ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) := by
  have val_151 : 1 ≤ N.card := by omega
  have h_le_3296 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have h_loc_7720 : (c m μ : ℝ) ≤ a m μ := by exact_mod_cast hca
  have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
  have hsum : ((∑ _v ∈ N, (a m μ + c m μ) : ℝ≥0) : ℝ) = N.card * ((a m μ : ℝ) + c m μ) := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  by_cases hd : (a m μ : ℝ) - c m μ = 0
  · have hac : a m μ = c m μ := by
      have : (a m μ : ℝ) = c m μ := by linarith
      exact_mod_cast this
    have hG : projective_family_weight N ((fun _ => a) - fun _ => c) m μ = 0 := by
      have h := projective_weight_const_le (N := N) (a := a) (c := c) val_151 m μ
      rw [hac, tsub_self, NNReal.coe_zero, mul_zero] at h
      exact_mod_cast le_antisymm h (NNReal.coe_nonneg _)
    rw [hG, tsub_zero, NNReal.coe_zero, zero_mul, add_zero, NNReal.coe_div, hsum, hac]
    have hB : 0 ≤ pair_indexed_matrix ^ 2 := sq_nonneg _
    norm_num
    nlinarith
  · obtain ⟨⟨h_loc_14564, h_loc_12434⟩, exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩ := weight_difference_bound hd
    have hμ0 : 0 < μ := lt_of_lt_of_le hlo h_loc_14564
    set D : ℝ := (a m μ : ℝ) - c m μ with hD
    have h_loc_1476 : ((a m μ - c m μ : ℝ≥0) : ℝ) = D := NNReal.coe_sub hca
    have h_ne_93 : 2 * μ ≤ N.card * D := by
      have h_lt_380 : (0 : ℝ) < N.card := by linarith
      rw [div_le_iff₀ h_lt_380] at exists_normalized_moment_derivative
      linarith
    have hG : (projective_family_weight N ((fun _ => a) - fun _ => c) m μ : ℝ) = N.card * D - 2 * μ := by
      unfold projective_family_weight
      simp only [Pi.sub_apply, Finset.sum_const, nsmul_eq_mul]
      rw [h_loc_1476, min_eq_left has_deriv_at_linear_mul_difference]
      rw [Real.coe_toNNReal _ (by nlinarith)]
      ring
    have hlo_167 : projective_family_weight N ((fun _ => a) - fun _ => c) m μ ≤ ∑ _v ∈ N, (a m μ + c m μ) := by
      rw [← NNReal.coe_le_coe, hG, hsum]
      nlinarith
    have stable_subspace_of_commuting_span : ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) = lo := by
      rw [min_eq_left (Real.toNNReal_le_toNNReal h_loc_14564), Real.coe_toNNReal _ hlo.le]
    rw [stable_subspace_of_commuting_span, NNReal.coe_div, NNReal.coe_sub hlo_167, hG, hsum]
    norm_num
    have hle_127 : lo * μ ≤ pair_indexed_matrix ^ 2 := by nlinarith
    nlinarith

private theorem measurable_set_fundamental_domain : MeasurableSet (ima_100 p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (inseparable_residue_comparison (p := p)).1.1

private theorem int_107 {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ} (hfb : ∀ μ, (f μ : ℝ) ≤ B) :
    Integrable (fun μ => (com_125.mat_100 p f μ : ℝ)) (rea_101 p) := by
  have := com_125.polynomial_map_family_condition.real_line_measure_finite (p := p)
  have hm : Measurable fun μ => (com_125.mat_100 p f μ : ℝ) := (hf.indicator measurable_set_fundamental_domain).coe_nnreal_real
  refine Integrable.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall fun μ => ?_)
  have h0 : (0 : ℝ) ≤ com_125.mat_100 p f μ := NNReal.coe_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  by_cases hμ : μ ∈ ima_100 p
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ]; exact hfb μ
  · simp only [com_125.mat_100, Set.indicator_of_notMem hμ, NNReal.coe_zero]
    exact (NNReal.coe_nonneg _).trans (hfb μ)

private theorem integrable_local_mean_square_1 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B C : ℝ}
    (hfb : ∀ μ, (f μ : ℝ) ≤ B) (hgb : ∀ μ, (g μ : ℝ) ≤ C) :
    Integrable (fun μ => (com_125.mat_100 p f μ : ℝ) * com_125.mat_100 p g μ) (rea_101 p) := by
  have := com_125.polynomial_map_family_condition.real_line_measure_finite (p := p)
  have hm : Measurable fun μ => (com_125.mat_100 p f μ : ℝ) * com_125.mat_100 p g μ :=
    ((hf.indicator measurable_set_fundamental_domain).coe_nnreal_real).mul ((hg.indicator measurable_set_fundamental_domain).coe_nnreal_real)
  have hB : 0 ≤ B := (NNReal.coe_nonneg _).trans (hfb 0)
  have hC : 0 ≤ C := (NNReal.coe_nonneg _).trans (hgb 0)
  refine Integrable.of_bound hm.aestronglyMeasurable (B * C) (Filter.Eventually.of_forall fun μ => ?_)
  have h1 : (com_125.mat_100 p f μ : ℝ) ≤ B := by
    by_cases hμ : μ ∈ ima_100 p
    · simp only [com_125.mat_100, Set.indicator_of_mem hμ]; exact hfb μ
    · simp [com_125.mat_100, Set.indicator_of_notMem hμ, hB]
  have h2 : (com_125.mat_100 p g μ : ℝ) ≤ C := by
    by_cases hμ : μ ∈ ima_100 p
    · simp only [com_125.mat_100, Set.indicator_of_mem hμ]; exact hgb μ
    · simp [com_125.mat_100, Set.indicator_of_notMem hμ, hC]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul h1 h2 (NNReal.coe_nonneg _) hB

omit [Fact (Nat.Prime p)] in
private theorem measurable_projective_family_weight (ha : ∀ m, Measurable (a m)) (hc : ∀ m, Measurable (c m)) (m : ℕ) :
    Measurable (projective_family_weight N ((fun _ => a) - fun _ => c) m) := by
  unfold projective_family_weight
  simp only [Pi.sub_apply]
  have hd : Measurable fun μ => ((a m μ - c m μ : ℝ≥0) : ℝ) := ((ha m).sub (hc m)).coe_nnreal_real
  fun_prop

omit [Fact (Nat.Prime p)] in
private theorem projective_weight_half_difference (ha : ∀ m, Measurable (a m)) (hc : ∀ m, Measurable (c m)) (m : ℕ) :
    Measurable fun μ => ((∑ _v ∈ N, (a m μ + c m μ)) - projective_family_weight N ((fun _ => a) - fun _ => c) m μ) / 2 := by
  have hg := measurable_projective_family_weight (N := N) ha hc m
  have hs : Measurable fun μ => ∑ _v ∈ N, (a m μ + c m μ) :=
    Finset.measurable_sum N fun _ _ => (ha m).add (hc m)
  exact (hs.sub hg).div_const _

private theorem weight_difference_estimate (parabolic_automorphism_of_scale : ∀ m, Measurable (a m)) (parabolic_automorphism_and_mul_inv : ∀ m, Measurable (c m)) (hk : 3 ≤ N.card)
    {pair_indexed_matrix lo hi : ℝ} (weight_le : ∀ m μ, (a m μ : ℝ) ≤ pair_indexed_matrix) (hca : ∀ m μ, c m μ ≤ a m μ)
    (weight_difference_bound : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ pair_indexed_matrix) (m : ℕ) :
    N.card * lo * prime_profile_value p (com_125.mat_100 p (a m)) - pair_indexed_matrix ^ 2 * Real.log p ≤
      lo * prime_profile_value p (com_125.mat_100 p (aggregate_projective_profiles N (fun _ => a) (fun _ => c) m)) +
        pri_101 p (com_125.mat_100 p (projective_family_weight N ((fun _ => a) - fun _ => c) m)) (com_125.mat_100 p fun μ => min lo.toNNReal μ.toNNReal) := by
  have := com_125.polynomial_map_family_condition.real_line_measure_finite (p := p)
  have val_151 : 1 ≤ N.card := by omega
  have h_le_3296 : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have h_le_3142 : 0 ≤ pair_indexed_matrix := (NNReal.coe_nonneg _).trans (weight_le 0 0)
  have hG : ∀ μ, (projective_family_weight N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * pair_indexed_matrix := fun μ => by
    refine (projective_weight_const_le val_151 m μ).trans (mul_le_mul_of_nonneg_left ?_ h_le_3296)
    rw [NNReal.coe_sub (hca m μ)]
    have := NNReal.coe_nonneg (c m μ)
    linarith [weight_le m μ]
  have hS : ∀ μ, (aggregate_projective_profiles N (fun _ => a) (fun _ => c) m μ : ℝ) ≤ N.card * (2 * pair_indexed_matrix) := fun μ => by
    unfold aggregate_projective_profiles
    by_cases hμ : μ ∈ ima_100 p
    · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
      rw [NNReal.coe_div]
      have h1 : ((∑ _v ∈ N, (a m μ + c m μ)) - projective_family_weight N ((fun _ => a) - fun _ => c) m μ : ℝ≥0) ≤
          ∑ _v ∈ N, (a m μ + c m μ) := tsub_le_self
      have h2 : ((∑ _v ∈ N, (a m μ + c m μ) : ℝ≥0) : ℝ) ≤ N.card * (2 * pair_indexed_matrix) := by
        simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add]
        have := weight_le m μ
        have : (c m μ : ℝ) ≤ a m μ := by exact_mod_cast hca m μ
        nlinarith
      have h3 : (((∑ _v ∈ N, (a m μ + c m μ)) - projective_family_weight N ((fun _ => a) - fun _ => c) m μ : ℝ≥0) : ℝ) ≤
          N.card * (2 * pair_indexed_matrix) := (NNReal.coe_le_coe.2 h1).trans h2
      have h4 := NNReal.coe_nonneg ((∑ _v ∈ N, (a m μ + c m μ)) - projective_family_weight N ((fun _ => a) - fun _ => c) m μ)
      rw [NNReal.coe_ofNat]
      linarith
    · simp only [com_125.mat_100, Set.indicator_of_notMem hμ, NNReal.coe_zero]; positivity
  have hM : ∀ μ : ℝ, ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) ≤ lo := fun μ => by
    have := NNReal.coe_le_coe.2 (min_le_left lo.toNNReal μ.toNNReal)
    rwa [Real.coe_toNNReal _ hlo.le] at this
  have h_loc_8925 : Measurable (aggregate_projective_profiles N (fun _ => a) (fun _ => c) m) :=
    (projective_weight_half_difference (N := N) parabolic_automorphism_of_scale parabolic_automorphism_and_mul_inv m).indicator measurable_set_fundamental_domain
  have hmM : Measurable fun μ : ℝ => min lo.toNNReal μ.toNNReal := by fun_prop
  have ist_101 := int_107 (p := p) (parabolic_automorphism_of_scale m) (weight_le m)
  have ite_101 := int_107 (p := p) h_loc_8925 hS
  have ite_102 := integrable_local_mean_square_1 (p := p) (measurable_projective_family_weight (N := N) parabolic_automorphism_of_scale parabolic_automorphism_and_mul_inv m) hmM hG hM
  have hconst : ∫ _μ, pair_indexed_matrix ^ 2 ∂rea_101 p = pair_indexed_matrix ^ 2 * Real.log p := by
    simp only [integral_const, smul_eq_mul, com_125.polynomial_map_family_condition.real_line_measure_univ_1]
    ring
  unfold prime_profile_value pri_101
  calc N.card * lo * ∫ μ, (com_125.mat_100 p (a m) μ : ℝ) ∂rea_101 p - pair_indexed_matrix ^ 2 * Real.log p
      = ∫ μ, (N.card * lo * (com_125.mat_100 p (a m) μ : ℝ) - pair_indexed_matrix ^ 2) ∂rea_101 p := by
        rw [integral_sub (ist_101.const_mul _) (integrable_const _), integral_const_mul, hconst]
    _ ≤ ∫ μ, (lo * (com_125.mat_100 p (aggregate_projective_profiles N (fun _ => a) (fun _ => c) m) μ : ℝ) +
          (com_125.mat_100 p (projective_family_weight N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
            com_125.mat_100 p (fun μ => min lo.toNNReal μ.toNNReal) μ) ∂rea_101 p := by
        refine integral_mono ((ist_101.const_mul _).sub (integrable_const _)) ((ite_101.const_mul _).add ite_102) fun μ => ?_
        by_cases hμ : μ ∈ ima_100 p
        · simp only [aggregate_projective_profiles, com_125.mat_100, Set.indicator_of_mem hμ]
          exact residue_monomial_bound hk m μ (weight_le m μ) (hca m μ) (weight_difference_bound m μ) hlo hlh hhi
        · simp only [com_125.mat_100, Set.indicator_of_notMem hμ, NNReal.coe_zero, mul_zero, add_zero]
          nlinarith [sq_nonneg pair_indexed_matrix]
    _ = _ := by rw [integral_add (ite_101.const_mul _) ite_102, integral_const_mul]

private theorem integral_comparison_of_pointwise_le {f : ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ μ, (f μ : ℝ) ≤ B) :
    prime_profile_value p (com_125.mat_100 p f) ≤ B * Real.log p := by
  have := com_125.polynomial_map_family_condition.real_line_measure_finite (p := p)
  have hc : ∫ _μ, B ∂rea_101 p = B * Real.log p := by
    simp only [integral_const, smul_eq_mul, com_125.polynomial_map_family_condition.real_line_measure_univ_1]
    ring
  unfold prime_profile_value
  rw [← hc]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg _)
    (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ ima_100 p
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ]; exact hf μ
  · simp [com_125.mat_100, Set.indicator_of_notMem hμ, hB]

theorem projective_weight_bound_of_interlacing {n : ℕ} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) {T pair_indexed_matrix lo hi : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log p ≤ T) (weight_le : ∀ m μ, (a m μ : ℝ) ≤ pair_indexed_matrix)
    (hint : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (hk : 3 ≤ N.card)
    (weight_difference_bound : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ pair_indexed_matrix) :
    N.card * lo * paired_integrals_eq_diagonal p n a - 10 * pair_indexed_matrix ^ 2 * T ≤
      (lo.toNNReal : ℝ) * paired_integrals_eq_diagonal p n (aggregate_projective_profiles N (fun _ => a) fun _ => c) +
        ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (projective_family_weight N ((fun _ => a) - fun _ => c) m))
          (com_125.mat_100 p fun μ => min lo.toNNReal μ.toNNReal) -
        3 * (lo.toNNReal : ℝ) * projective_weight_sum_1 p n N (fun _ => a) (fun _ => c) / (N.card - 2) := by
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have val_151 : 1 ≤ N.card := by omega
  have h_le_3296 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have h_le_3142 : 0 ≤ pair_indexed_matrix := (NNReal.coe_nonneg _).trans (weight_le 0 0)
  have exh_100 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [Real.coe_toNNReal _ hlo.le]
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.range n) =>
    weight_difference_estimate (N := N) (p := p) ha.1 hc.1 hk weight_le hca weight_difference_bound hlo hlh hhi m
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have h_loc_18941 : paired_integrals_eq_diagonal p n a = ∑ i ∈ Finset.range n, prime_profile_value p (com_125.mat_100 p (a i)) := rfl
  have h_loc_23442 : paired_integrals_eq_diagonal p n (aggregate_projective_profiles N (fun _ => a) fun _ => c) =
      ∑ i ∈ Finset.range n, prime_profile_value p (com_125.mat_100 p (aggregate_projective_profiles N (fun _ => a) (fun _ => c) i)) := rfl
  have coefficient_norm_4 : (n : ℝ) * (pair_indexed_matrix ^ 2 * Real.log p) ≤ pair_indexed_matrix ^ 2 * T := by nlinarith [sq_nonneg pair_indexed_matrix]
  have h_le_8841 : projective_weight_sum_1 p n N (fun _ => a) (fun _ => c) ≤ N.card * pair_indexed_matrix * T := by
    unfold projective_weight_sum_1
    calc ∑ m ∈ Finset.range n, prime_profile_value p (com_125.mat_100 p (projective_family_weight N ((fun _ => a) - fun _ => c) m))
        ≤ ∑ _m ∈ Finset.range n, N.card * pair_indexed_matrix * Real.log p := Finset.sum_le_sum fun m _ =>
          integral_comparison_of_pointwise_le (by positivity) fun μ => (projective_weight_const_le val_151 m μ).trans (by
            rw [NNReal.coe_sub (hca m μ)]
            have := NNReal.coe_nonneg (c m μ)
            nlinarith [weight_le m μ])
      _ = N.card * pair_indexed_matrix * (n * Real.log p) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ N.card * pair_indexed_matrix * T := by gcongr
  have hL2 : 3 * lo * projective_weight_sum_1 p n N (fun _ => a) (fun _ => c) / (N.card - 2) ≤ 9 * pair_indexed_matrix ^ 2 * T := by
    have valuation_condition_of_analytic_hypotheses : (0 : ℝ) < N.card - 2 := by linarith
    rw [div_le_iff₀ valuation_condition_of_analytic_hypotheses]
    have h1 : 3 * lo * projective_weight_sum_1 p n N (fun _ => a) (fun _ => c) ≤ 3 * lo * (N.card * pair_indexed_matrix * T) := by
      gcongr
    have h2 : lo * N.card ≤ 3 * pair_indexed_matrix * (N.card - 2) := by nlinarith
    have h_le_5528 : 0 ≤ pair_indexed_matrix * T := by positivity
    nlinarith
  have hC : ∑ x ∈ Finset.range n, lo * prime_profile_value p (com_125.mat_100 p (aggregate_projective_profiles N (fun _ => a) (fun _ => c) x)) =
      lo * paired_integrals_eq_diagonal p n (aggregate_projective_profiles N (fun _ => a) fun _ => c) := by rw [h_loc_23442, Finset.mul_sum]
  rw [hC, ← h_loc_18941] at hsum
  linarith

end com_125.ResidueIntegration_2
