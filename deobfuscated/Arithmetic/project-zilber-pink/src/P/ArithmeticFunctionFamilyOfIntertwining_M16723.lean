module

public import P.LocalSubgroupBounds_M53369
public import P.TendstoOfFlatValuationTransfer_M54098
import P.SubspaceBoundOfTrivialKernel_M18360

@[expose] public section

open Polynomial
open scoped BigOperators NNReal
noncomputable section
namespace Ari_102.Pri_101.PolynomialCongruences
open weighted_atlas_transform Fin_101 MetricCone Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1
variable {K : Type} [Field K] {M : Fin_101.{0} K} (G : SquareSummableGrading M)

theorem family_map_linear_combination {J : Type} (s : Finset J) (a : J → K) (c : J → ℤ → K) :
    G.fif_100 (fun H => ∑ j ∈ s, a j * c j H) = ∑ j ∈ s, a j • G.fif_100 (c j) :=
  G.ext_of_mul_proj_eq fun i => by
    simp only [G.spectral_sum_mul_projection, Finset.sum_mul, smul_mul_assoc, Finset.sum_smul, smul_smul]
theorem finite_family_zero : G.fif_100 (fun _ => 0) = 0 := G.ext_of_mul_proj_eq fun i => by simp [G.spectral_sum_mul_projection]
theorem finite_family_le_frame {c : ℤ → K} {s : Set ℤ} (h : ∀ H ∉ s, c H = 0) : res_100 (G.fif_100 c) ≤ res_100 (G.thi_100 s) := by
  rw [support_le_iff_idempotent_mul_eq (G.frame_matrix_idempotent s), SquareSummableGrading.thi_100, ← G.map_pointwise_mul]
  congr 1 with H
  by_cases hH : H ∈ s <;> simp [hH, h]

private theorem mem_place_image_iff (f : M.toint_102.admissible_endomorphisms) (v : M.W) : f.1 v ∈ bounded_aeval_of_common_denominator (res_100 f) :=
  ⟨fun _ => v, trivial, rfl⟩

theorem family_map_mem_rank_step {c : ℤ → K} {i : ℤ} (h : ∀ H < i, c H = 0) (v : M.W) :
    (G.fif_100 c).1 v ∈ bounded_aeval_of_common_denominator (G.finrank_le_sum_local_contributions i) :=
  complexity_bound_mono (G.local_contribution_eq_tail_norm i ▸ finite_family_le_frame G fun H hH => h H (not_le.1 hH)) (mem_place_image_iff _ v)
theorem family_map_mem_weight_step {c : ℤ → K} {i : ℤ} (h : ∀ H ≥ i, c H = 0) (v : M.W) :
    (G.fif_100 c).1 v ∈ bounded_aeval_of_common_denominator (G.weight_lt_of_boundary_bound i) :=
  complexity_bound_mono (G.symmetric_theta_factorization i ▸ finite_family_le_frame G fun H hH => h H (not_lt.1 hH)) (mem_place_image_iff _ v)
theorem finite_family_apply_congr {s : Set ℤ} {v : M.W} (wed_100 : (G.thi_100 s).1 v = v) {c c' : ℤ → K}
    (h : ∀ H ∈ s, c H = c' H) : (G.fif_100 c).1 v = (G.fif_100 c').1 v := by
  have e : c * s.indicator 1 = c' * s.indicator 1 :=
    funext fun H => by by_cases hH : H ∈ s <;> simp [hH, h]
  rw [← wed_100]
  change (G.fif_100 c * G.thi_100 s).1 v = (G.fif_100 c' * G.thi_100 s).1 v
  rw [SquareSummableGrading.thi_100, ← G.map_pointwise_mul, ← G.map_pointwise_mul, e]
theorem integer_coeff_succ (b : ℤ) (n : ℕ) :
    integer_indexed_coefficients K (-1) (b + 1) (n + 1) = integer_indexed_coefficients K (-1) b n + integer_indexed_coefficients K (-1) b (n + 1) := by
  funext i
  simp only [integer_indexed_coefficients, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ, add_assoc]
theorem compatible_integer_coeff_action {P : ℤ → M.Sub Unit} (anti : Antitone P)
    (h : ∀ n, compatible_subobject_action P n (G.fif_100 (integer_indexed_coefficients K (-1) (-1) n))) (R n : ℕ) :
    compatible_subobject_action P n (G.fif_100 (integer_indexed_coefficients K (-1) R n)) := by
  induction R generalizing n with
  | zero => exact integer_coefficients_family_condition G anti h n
  | succ R ih =>
    rcases n with _ | n
    · rw [MatrixSubmodules_1.integer_coeff_zero, G.finite_family_bound_one]
      exact compatible_subobject_action.tendsto_of_flat_valuation_transfer
    · rw [Nat.cast_succ, PolynomialCongruences.integer_coeff_succ, G.family_bound_add_2]
      exact ((ih n).mono anti n.le_succ).add (ih (n + 1))
def arithmetic_function_family_of_intertwining : M.F := G.coordinate_weight.represents_ultralimit_scalar_action (-(1 / 2))
def polynomial_model_element : M.F := G.w'.represents_ultralimit_scalar_action (1 / 2)

theorem transport_step_eq_ceil (a : ℝ) : (arithmetic_function_family_of_intertwining G).step a = G.finrank_le_sum_local_contributions ⌈a⌉ := by
  rw [arithmetic_function_family_of_intertwining, Mri_100.shift_step, G.coordinate_weight_step_eq_ceil, sub_neg_eq_add, add_sub_cancel_right]
theorem model_step_eq_reflected_ceil (a : ℝ) : (polynomial_model_element G).step a = G.weight_lt_of_boundary_bound (1 - ⌈a⌉) := by
  rw [polynomial_model_element, Mri_100.shift_step, G.step_eq_weight_neg_ceil, sub_sub, add_halves, Int.ceil_sub_one, neg_sub]
theorem polynomial_model_add_eq_zero : (arithmetic_function_family_of_intertwining G).mul_volume_ball_le_lintegral_of_circle_average + (polynomial_model_element G).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  rw [arithmetic_function_family_of_intertwining, polynomial_model_element, Mri_100.first_moment_translate, Mri_100.first_moment_translate, G.paired_weights_add_eq_zero.mul_volume_ball_le_lintegral_of_circle_average]
  ring
theorem filtration_steps_complementary (R : ℕ) (m : ℤ) :
    IsCompl ((filtration_eq_self_of_bounded R (arithmetic_function_family_of_intertwining G)).step m) ((filtration_eq_self_of_bounded R (polynomial_model_element G)).step (1 - m)) := by
  rw [← Int.cast_one, ← Int.cast_sub, truncate_step, truncate_step, transport_step_eq_ceil,
    model_step_eq_reflected_ceil, Int.ceil_intCast, Int.ceil_intCast, sub_sub_cancel]
  split_ifs <;> first | omega | exact isCompl_top_bot | exact isCompl_bot_top | exact G.is_compl_step_of_mass_zero m
def scaled_pair_sum (b : M.F) (R : ℕ) : ControlledDifferential M :=
  ⟨filtration_eq_self_of_bounded R (arithmetic_function_family_of_intertwining G), filtration_eq_self_of_bounded R (polynomial_model_element G), filtration_eq_self_of_bounded R b, R, bounded_integral_filtration_of_element _ _, bounded_integral_filtration_of_element _ _,
    bounded_integral_filtration_of_element _ _, filtration_steps_complementary G R⟩

theorem valuation_estimate_le_filtration (T : ControlledDifferential M) (e : ℕ) : FilteredRationalSection T.A T.A' T.P e T.R ≤ T.valuation_estimate_of_local_coordinates.map_111 e := by
  refine le_iInf (α := M.Sub (Fin e)) fun v => ?_
  intro f hf
  obtain ⟨h₁, h₂⟩ := coefficient_filtration_bound.1 hf
  fin_cases v
  · refine ⟨f, (mem_coordinate_product_iff _ _).2 fun j => (h₁ j).1, ?_⟩
    show arithmeticAction_1 M.W (symmetric_power_matrix 1 e) f = f
    rw [symmetric_power_matrix_one, one_matrix_action]
  · refine ⟨fun j => f j.rev, (mem_coordinate_product_iff _ _).2 fun j => ?_,
      funext fun i => (ControlledDifferential.symmetric_power_action_reverse e _ i).trans (congrArg f (Fin.rev_rev i))⟩
    have h := (h₁ j.rev).2
    rw [show e - 1 - (j.rev : ℕ) = j by rw [Fin.val_rev]; omega] at h
    exact h
  · refine ⟨arithmeticAction_1 M.W (exists_unique_power_series_lift K e) f, (mem_coordinate_product_iff _ _).2 fun j => ?_, ?_⟩
    · have h := h₂ j
      rw [ControlledDifferential.P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
      exact h
    · show arithmeticAction_1 M.W (symmetric_power_matrix (ControlledDifferential.filtration_data_of_injective_cast K 2) e) _ = f
      rw [matrix_action_comp_1, mul_eq_one_comm.1 (ControlledDifferential.power_series_mul_symmetric_power_eq_one e), one_matrix_action]
def cont_diff_and_polynomial_of_linear_generators (K : Type) [Field K] (R m : ℕ) (H : ℤ) : K[X] :=
  if H ∈ Set.Icc (-R : ℤ) R then (X - C 1) ^ m * X ^ (R - H).toNat else 0

variable {R m : ℕ} {H : ℤ}

private theorem witt_level_representation_bound (z : M.F) (n : ℕ) :
    z.step (R - n : ℤ) ≤ (filtration_eq_self_of_bounded R z).step ((R : ℝ) - n) := by
  exact_mod_cast step_le_bounded_filtration z (R := R) (m := R - n) (by omega)

theorem generator_eq_shifted_power (h : H ∈ Set.Icc (-R : ℤ) R) : cont_diff_and_polynomial_of_linear_generators K R m H = (X - C 1) ^ m * X ^ (R - H).toNat :=
  if_pos h
theorem coeff_eq_zero_of_lt_sub {i : ℕ} (h : H < R - i) : (cont_diff_and_polynomial_of_linear_generators K R m H).coeff i = 0 := by
  unfold cont_diff_and_polynomial_of_linear_generators
  split_ifs
  · rw [coeff_mul_X_pow', if_neg (by omega)]
  · exact coeff_zero i
theorem generator_coeff_eq_zero_above_degree {i : ℕ} (h : (R + m : ℤ) - i < H) : (cont_diff_and_polynomial_of_linear_generators K R m H).coeff i = 0 := by
  unfold cont_diff_and_polynomial_of_linear_generators
  split_ifs with hH
  · refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    have := natDegree_pow_le_of_le m (natDegree_X_sub_C_le (1 : K))
    have := hH.2
    rw [natDegree_X_pow]
    omega
  · exact coeff_zero i
theorem degree_lt_twice_add : (cont_diff_and_polynomial_of_linear_generators K R m H).degree < (2 * R + m + 1 : ℕ) := by
  refine degree_lt_iff_coeff_zero _ _ |>.2 fun i hi => ?_
  by_cases hH : H ∈ Set.Icc (-R : ℤ) R
  · exact generator_coeff_eq_zero_above_degree (by have := hH.1; omega)
  · rw [cont_diff_and_polynomial_of_linear_generators, if_neg hH, coeff_zero]

private theorem generator_polynomial_degree : (cont_diff_and_polynomial_of_linear_generators K R m H).natDegree < 2 * R + m + 1 := by
  by_cases h : cont_diff_and_polynomial_of_linear_generators K R m H = 0
  · simp [h]
  · exact (natDegree_lt_iff_degree_lt h).2 degree_lt_twice_add

theorem coeff_eq_ite_shift (h : H ∈ Set.Icc (-R : ℤ) R) (j : ℕ) : (taylor 1 (cont_diff_and_polynomial_of_linear_generators K R m H)).coeff j =
    if m ≤ j then integer_indexed_coefficients K (-1) R (j - m) H else 0 := by
  have hn : (((R - H).toNat : ℕ) : ℤ) = -1 * H + R := by have := h.2; omega
  rw [generator_eq_shifted_power h, taylor_mul, taylor_pow, taylor_pow, map_sub, taylor_X, taylor_C,
    add_sub_cancel_right, coeff_X_pow_mul']
  split_ifs
  · simp only [integer_indexed_coefficients, C_1, coeff_X_add_one_pow]
    rw [← hn, Ring.choose_natCast, Int.cast_natCast]
  · rfl
theorem bivariate_eval_sum (h : H ∈ Set.Icc (-R : ℤ) R) {t : K} (ht : t ≠ 0) :
    (cont_diff_and_polynomial_of_linear_generators K R m H).eval t = (t - 1) ^ m * t ^ R * t⁻¹ ^ H := by
  rw [generator_eq_shifted_power h, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_pow, eval_X, mul_assoc]
  congr 1
  rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 h.2), zpow_sub₀ ht, zpow_natCast, inv_zpow,
    div_eq_mul_inv]
variable (R m) in
def valuation_bound_of_derivation_stability (v : M.W) (i : Fin (2 * R + m + 1)) : M.W := (G.fif_100 fun H => (cont_diff_and_polynomial_of_linear_generators K R m H).coeff i).1 v

theorem sum_coeff_smul_eq_transformed_coeff (v : M.W) (T : K[X] →ₗ[K] K[X]) (r : ℕ) :
    ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r • valuation_bound_of_derivation_stability G R m v i =
      (G.fif_100 fun H => (T (cont_diff_and_polynomial_of_linear_generators K R m H)).coeff r).1 v := by
  have e : (fun H => (T (cont_diff_and_polynomial_of_linear_generators K R m H)).coeff r) = fun H =>
      ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r * (cont_diff_and_polynomial_of_linear_generators K R m H).coeff i := by
    funext H
    conv_lhs => rw [as_sum_range' _ _ generator_polynomial_degree]
    rw [map_sum, finset_sum_coeff, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, mul_comm]
  rw [e, family_map_linear_combination G]
  simp [valuation_bound_of_derivation_stability]
variable {b : M.F} {v : M.W}

theorem mem_filtered_section_of_step (low : ∀ n, compatible_subobject_action (fun l : ℤ => b.step l) n (G.fif_100 (integer_indexed_coefficients K (-1) (-1) n)))
    (wed_100 : (G.thi_100 (Set.Icc (-R : ℤ) R)).1 v = v) (hb : v ∈ bounded_aeval_of_common_denominator (b.step (R - m : ℤ))) :
    valuation_bound_of_derivation_stability G R m v ∈ (FilteredRationalSection (scaled_pair_sum G b R).A (scaled_pair_sum G b R).A' (scaled_pair_sum G b R).P (2 * R + m + 1) R).1 := by
  refine coefficient_filtration_bound.2 ⟨fun i => ⟨complexity_bound_mono (witt_level_representation_bound _ _) ?_, complexity_bound_mono (witt_level_representation_bound _ _) ?_⟩, fun j => ?_⟩
  · rw [transport_step_eq_ceil, Int.ceil_intCast]
    exact family_map_mem_rank_step G (fun H hH => coeff_eq_zero_of_lt_sub hH) v
  · rw [model_step_eq_reflected_ceil, Int.ceil_intCast]
    exact family_map_mem_weight_step G (fun H hH => generator_coeff_eq_zero_above_degree (by have := i.2; omega)) v
  have h := sum_coeff_smul_eq_transformed_coeff G v (taylor 1) j (R := R) (m := m)
  simp only [taylor_X_pow, C_1, coeff_X_add_one_pow,
    finite_family_apply_congr G wed_100 fun H hH => coeff_eq_ite_shift hH j] at h
  refine complexity_bound_mono (step_le_bounded_filtration b (m := R - j) (by omega)) ?_
  rw [co, h]
  by_cases hj : m ≤ j
  · have := compatible_integer_coeff_action G (fun x y hxy => b.anti (Int.cast_le.2 hxy)) low R (j - m) (R - m)
      ⟨fun _ => v, hb, rfl⟩
    rw [show (R - m : ℤ) - ((j - m : ℕ) : ℤ) = R - j by omega] at this
    simp only [hj]
    exact this
  · simp only [hj, if_false, finite_family_zero G]
    exact zero_mem _
theorem geometric_family_eval (wed_100 : (G.thi_100 (Set.Icc (-R : ℤ) R)).1 v = v) {t : K} (ht : t ≠ 0) :
    arithmeticAction_1 M.W (binary_monomial_row (t, 1) _) (valuation_bound_of_derivation_stability G R m v) () =
      ((t - 1) ^ m * t ^ R) • (G.fif_100 fun H => t⁻¹ ^ H).1 v := by
  have h := sum_coeff_smul_eq_transformed_coeff G v (taylor t) 0 (R := R) (m := m)
  simp only [taylor_coeff_zero, eval_pow, eval_X] at h
  simp only [binary_map_apply_eq_sum, binary_monomial_row, one_pow, mul_one]
  rw [h, finite_family_apply_congr G wed_100 (c' := ((t - 1) ^ m * t ^ R) • fun H : ℤ => t⁻¹ ^ H)
    fun H hH => bivariate_eval_sum hH ht, G.family_map_smul]
  rfl
theorem step_mem_of_compatible_action [Infinite K]
    (low : ∀ n, compatible_subobject_action (fun l : ℤ => b.step l) n (G.fif_100 (integer_indexed_coefficients K (-1) (-1) n)))
    (wed_100 : (G.thi_100 (Set.Icc (-R : ℤ) R)).1 v = v) {l : ℤ} (hl : l ≤ R) (hb : v ∈ bounded_aeval_of_common_denominator (b.step l))
    {t : K} (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    (G.fif_100 fun H => t⁻¹ ^ H).1 v ∈ bounded_aeval_of_common_denominator (((scaled_pair_sum G b R).valuation_estimate_of_local_coordinates.exi_107.exi_113 (t, 1)).step l) := by
  have hp : (scaled_pair_sum G b R).valuation_estimate_of_local_coordinates.uniform_polynomial_criterion (t, 1) := ⟨by simp, fun v => by
    fin_cases v <;> simp [Data_1.polynomial_expression_bound_map_of_monomials, ControlledDifferential.valuation_estimate_of_local_coordinates, ControlledDifferential.filtration_data_of_injective_cast, h₀, add_neg_eq_zero, h₁]⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = R - m := ⟨(R - l).toNat, by omega⟩
  have hidx : (scaled_pair_sum G b R).valuation_estimate_of_local_coordinates.exists_common_coordinate_indexing ↑(R - m : ℤ) = 2 * R + m + 1 := by
    simp [Data_1.exists_common_coordinate_indexing, ControlledDifferential.valuation_bound_eq_three_mul_radius, scaled_pair_sum]
    omega
  rw [Data_1.fiber_value_eq_of_criterion _ hp, Data_1.step_eq_map_binary_monomial _ hp, hidx, ← Submodule.smul_mem_iff _
    (mul_ne_zero (pow_ne_zero m (sub_ne_zero.2 h₁)) (pow_ne_zero R h₀)), ← geometric_family_eval G wed_100 h₀]
  exact ⟨_, valuation_estimate_le_filtration _ _ (mem_filtered_section_of_step G low wed_100 hb), rfl⟩
end Ari_102.Pri_101.PolynomialCongruences
