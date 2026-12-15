module

public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.ExistsMonicDivisionDegreeBound_M39329
public import P.IsTranscendenceBasisSumElim_M56262

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1
open weighted_atlas_transform Fin_101 MetricCone
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem exists_small_entry_of_triangle_sum_le {c : ℕ → ℕ → ℝ} (hc : ∀ s d, 0 ≤ c s d) {T s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ T)
    {S : ℝ} (hS : ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range (t + 1), c s (t + 1 - s) ≤ S) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) ≤ S := by
  by_contra hcon
  push Not at hcon
  have ne : (Finset.range W).Nonempty := Finset.nonempty_range_iff.2 hW.ne'
  have h₁ : ∑ _a ∈ Finset.range W, ∑ _u ∈ Finset.range W, S <
      ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) :=
    Finset.sum_lt_sum_of_nonempty ne fun a ha => Finset.sum_lt_sum_of_nonempty ne fun u hu =>
      hcon a (Finset.mem_range.1 ha) u (Finset.mem_range.1 hu)
  have h₂ : ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, c (s₀ + a) (u + 1) ≤ S := by
    refine le_trans ?_ hS
    simp only [Finset.range_eq_Ico]
    rw [← Finset.sum_Ico_Ico_comm]
    calc ∑ a ∈ Finset.Ico 0 W, ∑ u ∈ Finset.Ico 0 W, c (s₀ + a) (u + 1)
        = ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ u ∈ Finset.range W, c s (u + 1) := by
          rw [← Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      _ ≤ ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ t ∈ Finset.Ico s T, c s (t + 1 - s) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs := Finset.mem_Ico.1 hs
          rw [Finset.sum_Ico_eq_sum_range]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega : W ≤ T - s))
            fun u _ _ => hc _ _).trans_eq (Finset.sum_congr rfl fun u _ => ?_)
          rw [show s + u + 1 - s = u + 1 by omega]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) (by omega))
          fun s _ _ => Finset.sum_nonneg fun t _ => hc _ _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h₁
  nlinarith [sq_nonneg (W : ℝ)]

structure ControlledDifferential (M : Fin_101.{0} K) where
  x₀ : M.F
  x' : M.F
  x₁ : M.F
  R : ℕ
  bounded_integral_filtration_1 : is_bounded_integral_filtration x₀ R
  is_integral_of_jet_coordinates : is_bounded_integral_filtration x' R
  bounded_integral_filtration : is_bounded_integral_filtration x₁ R
  compl : ∀ m : ℤ, IsCompl (x₀.step m) (x'.step (1 - m))

namespace ControlledDifferential
variable (T : ControlledDifferential M)

def filtration_data_of_injective_cast (K : Type) [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem marked_embedding_det_ne_zero (v : Fin 3) : (filtration_data_of_injective_cast K v).det ≠ 0 := by fin_cases v <;> simp [filtration_data_of_injective_cast, Matrix.det_fin_two]

theorem marked_fiber_cross_products_ne : Pairwise fun v w => filtration_data_of_injective_cast K v 0 0 * filtration_data_of_injective_cast K w 0 1 ≠ filtration_data_of_injective_cast K v 0 1 * filtration_data_of_injective_cast K w 0 0 := by
  intro v w h
  fin_cases v <;> fin_cases w <;> simp_all [filtration_data_of_injective_cast]

theorem bounded_integral_filtration_triple (v : Fin 3) : is_bounded_integral_filtration (![T.x₀, T.x', T.x₁] v) T.R := by
  fin_cases v
  exacts [T.bounded_integral_filtration_1, T.is_integral_of_jet_coordinates, T.bounded_integral_filtration]

def valuation_estimate_of_local_coordinates : Data_1 M 3 := ⟨filtration_data_of_injective_cast K, marked_embedding_det_ne_zero, marked_fiber_cross_products_ne, ![T.x₀, T.x', T.x₁], fun _ => T.R, T.bounded_integral_filtration_triple⟩
def A (i : ℕ) : M.Sub Unit := T.x₀.step (T.R - i)
def A' (i : ℕ) : M.Sub Unit := T.x'.step (T.R - i)
def P (l : ℤ) : M.Sub Unit := T.x₁.step l

theorem valuation_bound_mono_3 : Monotone T.A := fun i j h => T.x₀.anti (by gcongr)
theorem monotone_auxiliary_family : Monotone T.A' := fun i j h => T.x'.anti (by gcongr)
theorem valuation_bound_eq_three_mul_radius : T.valuation_estimate_of_local_coordinates.arithmetic_compatibility_of_three_comparisons = 3 * T.R := by simp [Data_1.arithmetic_compatibility_of_three_comparisons, valuation_estimate_of_local_coordinates]

theorem opposite_steps_inf_eq_bot {e i : ℕ} (he : e ≤ 2 * T.R) (hi : i < e) : T.A i ⊓ T.A' (e - 1 - i) = ⊥ := by
  have h := (T.compl (T.R - i)).inf_eq_bot
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
  refine le_bot_iff.1 ((inf_le_inf_left _ (T.x'.anti ?_)).trans h.le)
  have : e - 1 - i + i + 1 ≤ 2 * T.R := by omega
  have : ((e - 1 - i : ℕ) : ℝ) + i + 1 ≤ 2 * T.R := by exact_mod_cast this
  linarith

theorem action_values_add_eq_zero : T.x₀.mul_volume_ball_le_lintegral_of_circle_average + T.x'.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have h₀ := T.bounded_integral_filtration_1.projection_coloring_eq
  have h' := T.is_integral_of_jet_coordinates.projection_coloring_eq
  rw [← Finset.sum_range_reflect] at h'
  have sum : ∑ i ∈ Finset.range (2 * T.R), eta_100 (T.x₀.step (T.R - i)) +
      ∑ i ∈ Finset.range (2 * T.R), eta_100 (T.x'.step (T.R - (2 * T.R - 1 - i : ℕ))) = 2 * T.R * M.paired_integrals_eq_diagonal := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => M.paired_integrals_eq_diagonal) fun i hi => ?_]
    · simp
    · have hi := Finset.mem_range.1 hi
      have h := T.compl (T.R - i)
      have e : ((2 * T.R - 1 - i : ℕ) : ℝ) = 2 * T.R - 1 - i := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        show 1 - ((T.R : ℝ) - i) = T.R - (2 * T.R - 1 - i) by ring, ← e] at h
      rw [← weight_sup_add_weight_inf, h.sup_eq_top, h.inf_eq_bot, bottom_weight_eq_zero, add_zero, Fin_101.paired_integrals_eq_diagonal]
  linarith

theorem symmetric_power_action_reverse (e : ℕ) (y : Fin e → M.W) (i : Fin e) : arithmeticAction_1 M.W (symmetric_power_matrix (filtration_data_of_injective_cast K 1) e) y i = y i.rev := by
  rw [binary_map_apply_eq_sum, Finset.sum_eq_single i.rev (fun j _ hj => ?_) (by simp)]
  · have : e - 1 - (e - (i + 1)) = i := by have := i.2; omega
    simp [symmetric_power_matrix, matrix_row_polynomial, filtration_data_of_injective_cast, this]
  · have : (i : ℕ) ≠ e - 1 - j := fun h => hj (Fin.ext (by have := j.2; rw [Fin.val_rev]; omega))
    simp [symmetric_power_matrix, matrix_row_polynomial, filtration_data_of_injective_cast, coeff_X_pow, this]

theorem power_series_mul_symmetric_power_eq_one (e : ℕ) : exists_unique_power_series_lift K e * symmetric_power_matrix (filtration_data_of_injective_cast K 2) e = 1 := by
  ext j k
  have bas : NumberFieldGenerationBounds.is_transcendence_basis_sum_elim (filtration_data_of_injective_cast K 2) e k = (X - C 1) ^ (k : ℕ) := by simp [NumberFieldGenerationBounds.is_transcendence_basis_sum_elim, matrix_row_polynomial, filtration_data_of_injective_cast, sub_eq_add_neg]
  have h := NumberFieldGenerationBounds.sum_coeff_eq_map_coeff (taylor (1 : K)) (NumberFieldGenerationBounds.basis_polynomial_degree_lt (filtration_data_of_injective_cast K 2) k.2) j
  have h_loc_17851 : taylor (1 : K) (NumberFieldGenerationBounds.is_transcendence_basis_sum_elim (filtration_data_of_injective_cast K 2) e k) = X ^ (k : ℕ) := by
    rw [bas, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right]
  simp only [h_loc_17851, taylor_X_pow, C_1, coeff_X_add_one_pow] at h
  refine h.trans ?_
  simp [coeff_X_pow, Matrix.one_apply, Fin.val_inj]

theorem step_map_symmetric_power (e : ℕ) : T.valuation_estimate_of_local_coordinates.map_111 e ≤ FilteredRationalSection T.A T.A' T.P e T.R := by
  intro f hf
  have mem : ∀ v, ∃ y : Fin e → M.W, (∀ j : Fin e, y j ∈ bounded_aeval_of_common_denominator ((T.valuation_estimate_of_local_coordinates.z v).step (T.R - j))) ∧
      arithmeticAction_1 M.W (symmetric_power_matrix (filtration_data_of_injective_cast K v) e) y = f := fun v => by
    obtain ⟨y, hy, h⟩ := iInf_le (fun v => (deriv_eq_sum_of_weighted_sum fun j : Fin e =>
      (T.valuation_estimate_of_local_coordinates.z v).step (T.valuation_estimate_of_local_coordinates.R v - j)).map (symmetric_power_matrix (T.valuation_estimate_of_local_coordinates.g v) e)) v hf
    exact ⟨y, (mem_coordinate_product_iff _ _).1 hy, h⟩
  refine ⟨(mem_coordinate_product_iff _ _).2 fun i => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem 0
    rw [show filtration_data_of_injective_cast K 0 = 1 from rfl, symmetric_power_matrix_one, one_matrix_action]
    exact hy i
  · obtain ⟨y, hy, rfl⟩ := mem 1
    rw [symmetric_power_action_reverse, show e - 1 - i = i.rev by rw [Fin.val_rev]; omega]
    exact hy i.rev
  · obtain ⟨y, hy, rfl⟩ := mem 2
    rw [int_102.Sub.transformed_submodule_carrier_eq_comap, SetLike.mem_coe, Submodule.mem_comap, matrix_action_comp_1, power_series_mul_symmetric_power_eq_one, one_matrix_action]
    refine (mem_coordinate_product_iff _ _).2 fun j => ?_
    rw [P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact hy j

def homogeneous_gradient_estimate (s d : ℕ) : ℝ := eta_100 (T.P (T.R - s)) - eta_100 (Val T.A T.A' T.P (2 * T.R + d) (T.R - s))

theorem scale_expression_nonneg (s d : ℕ) : 0 ≤ T.homogeneous_gradient_estimate s d := sub_nonneg.2 (ratio_multiplier_mono (val_le_section _ _))

def HasBoundedRelationComplexity (e : ℕ) : ℝ := ∑ j ∈ Finset.range e, eta_100 (T.x₁.step ((3 * T.R : ℕ) - j)) - eta_100 (T.valuation_estimate_of_local_coordinates.map_111 e)

theorem relation_complexity_nonneg_1 {e : ℕ} (he : e ≤ 2 * T.R) : 0 ≤ T.HasBoundedRelationComplexity e := by
  have := ratio_multiplier_mono (T.step_map_symmetric_power e)
  rw [filtered_section_eq_bot fun i hi => T.opposite_steps_inf_eq_bot he hi, bottom_weight_eq_zero] at this
  exact sub_nonneg.2 (this.trans (Finset.sum_nonneg fun _ _ => subspace_measure_nonneg_1 _))

theorem sum_gradient_mul_log_prime_le (t : ℕ) : ∑ s ∈ Finset.range t, T.homogeneous_gradient_estimate s (t - s) ≤ T.HasBoundedRelationComplexity (2 * T.R + t) := by
  have h := (ratio_multiplier_mono (T.step_map_symmetric_power (2 * T.R + t))).trans
    (rank_val_le_sum T.valuation_bound_mono_3 T.monotone_auxiliary_family (fun i hi => T.opposite_steps_inf_eq_bot le_rfl hi) t T.R)
  simp only [homogeneous_gradient_estimate, Finset.sum_sub_distrib, HasBoundedRelationComplexity, Finset.sum_range_add]
  refine sub_le_sub (le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => subspace_measure_nonneg_1 _) (le_of_eq ?_)) h
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [P]
  congr 2
  push_cast
  ring

variable [Infinite K]

theorem sum_filtration_steps {z : M.F} {ρ : ℕ} (hz : is_bounded_integral_filtration z ρ) :
    ∑ e ∈ Finset.range (2 * ρ), ∑ j ∈ Finset.range (e + 1), eta_100 (z.step (ρ - j)) =
      (isi_100 z ^ 2 + (2 * ρ + 1) * z.mul_volume_ball_le_lintegral_of_circle_average + ρ * (ρ + 1) * M.paired_integrals_eq_diagonal) / 2 := by
  let D : Data_1 M 1 := ⟨fun _ => 1, fun _ => by simp, Subsingleton.pairwise, fun _ => z, fun _ => ρ, fun _ => hz⟩
  have hp : ((1, 1) : K × K) ≠ 0 := by simp
  have hR : D.arithmetic_compatibility_of_three_comparisons = ρ := by simp [Data_1.arithmetic_compatibility_of_three_comparisons, D]
  have h := D.sum_bound_of_nonzero_pair hp
  simp only [D.finite_fiber_of_ne_zero hp, fiber_eq_at_nonzero D _ hp, hR, Fin.sum_univ_one] at h
  exact h

theorem sum_relation_complexity {q : K × K} (hq : q ≠ 0) :
    ∑ e ∈ Finset.range (2 * (3 * T.R)), T.HasBoundedRelationComplexity (e + 1) = (isi_100 T.x₁ ^ 2 - isi_100 (T.valuation_estimate_of_local_coordinates.exi_107.exi_113 q) ^ 2) / 2 := by
  have h := T.valuation_estimate_of_local_coordinates.sum_bound_of_nonzero_pair hq
  have hm : ∑ v, (T.valuation_estimate_of_local_coordinates.z v).mul_volume_ball_le_lintegral_of_circle_average = T.x₁.mul_volume_ball_le_lintegral_of_circle_average := by
    rw [Fin.sum_univ_three]
    exact (congrArg (· + T.x₁.mul_volume_ball_le_lintegral_of_circle_average) T.action_values_add_eq_zero).trans (zero_add _)
  rw [T.valuation_bound_eq_three_mul_radius, hm] at h
  simp only [HasBoundedRelationComplexity, Finset.sum_sub_distrib]
  rw [h, sum_filtration_steps (T.bounded_integral_filtration.mono (by omega : T.R ≤ 3 * T.R))]
  ring

theorem exists_small_gradient_in_window {q : K × K} (hq : q ≠ 0) {s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ 4 * T.R) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * T.homogeneous_gradient_estimate (s₀ + a) (u + 1) ≤ (isi_100 T.x₁ ^ 2 - isi_100 (T.valuation_estimate_of_local_coordinates.exi_107.exi_113 q) ^ 2) / 2 := by
  refine exists_small_entry_of_triangle_sum_le T.scale_expression_nonneg hW hT ?_
  rw [← T.sum_relation_complexity hq, show 2 * (3 * T.R) = 2 * T.R + 4 * T.R by ring, Finset.sum_range_add]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun e he => T.relation_complexity_nonneg_1 (Finset.mem_range.1 he)) ?_
  exact Finset.sum_le_sum fun t _ => T.sum_gradient_mul_log_prime_le (t + 1)

end ControlledDifferential
end Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1
