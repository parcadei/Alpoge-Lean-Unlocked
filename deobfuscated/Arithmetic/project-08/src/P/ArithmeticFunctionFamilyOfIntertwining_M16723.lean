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
    G.fif_100 (fun H => ∑ j ∈ s, a j * c j H) = ∑ j ∈ s, a j • G.fif_100 (c j) := G.ext_of_mul_proj_eq fun i => by
  simp only [G.spectral_sum_mul_projection, Finset.sum_mul, smul_mul_assoc, Finset.sum_smul, smul_smul]

theorem finite_family_zero : G.fif_100 (fun _ => 0) = 0 := G.ext_of_mul_proj_eq fun i => by rw [G.spectral_sum_mul_projection, zero_smul, zero_mul]

theorem finite_family_le_frame {c : ℤ → K} {s : Set ℤ} (h : ∀ H ∉ s, c H = 0) : res_100 (G.fif_100 c) ≤ res_100 (G.thi_100 s) := by
  rw [support_le_iff_idempotent_mul_eq (G.frame_matrix_idempotent s), SquareSummableGrading.thi_100, ← G.map_pointwise_mul]
  congr 1
  funext H
  by_cases hH : H ∈ s
  · simp [hH]
  · simp [h H hH]

theorem family_map_mem_rank_step {c : ℤ → K} {i : ℤ} (h : ∀ H < i, c H = 0) (v : M.W) : (G.fif_100 c).1 v ∈ bounded_aeval_of_common_denominator (G.finrank_le_sum_local_contributions i) := by
  rw [G.local_contribution_eq_tail_norm]
  exact finite_family_le_frame G (fun H hH => h H (by simpa using hH)) ⟨fun _ => v, trivial, rfl⟩

theorem family_map_mem_weight_step {c : ℤ → K} {i : ℤ} (h : ∀ H ≥ i, c H = 0) (v : M.W) : (G.fif_100 c).1 v ∈ bounded_aeval_of_common_denominator (G.weight_lt_of_boundary_bound i) := by
  rw [G.symmetric_theta_factorization]
  exact finite_family_le_frame G (fun H hH => h H (by simpa using hH)) ⟨fun _ => v, trivial, rfl⟩

theorem finite_family_apply_congr {s : Set ℤ} {v : M.W} (wed_100 : (G.thi_100 s).1 v = v) {c c' : ℤ → K} (h : ∀ H ∈ s, c H = c' H) :
    (G.fif_100 c).1 v = (G.fif_100 c').1 v := by
  have : G.fif_100 c * G.thi_100 s = G.fif_100 c' * G.thi_100 s := by
    rw [SquareSummableGrading.thi_100, ← G.map_pointwise_mul, ← G.map_pointwise_mul]
    congr 1
    funext H
    by_cases hH : H ∈ s
    · simp [hH, h H hH]
    · simp [hH]
  have := LinearMap.congr_fun (congrArg Subtype.val this) v
  change (G.fif_100 c).1 ((G.thi_100 s).1 v) = (G.fif_100 c').1 ((G.thi_100 s).1 v) at this
  rwa [wed_100] at this

theorem integer_coeff_succ (b : ℤ) (n : ℕ) :
    integer_indexed_coefficients K (-1) (b + 1) (n + 1) = integer_indexed_coefficients K (-1) b n + integer_indexed_coefficients K (-1) b (n + 1) := by
  funext i
  simp only [integer_indexed_coefficients, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ, add_assoc]

theorem compatible_integer_coeff_action {P : ℤ → M.Sub Unit} (anti : Antitone P)
    (h : ∀ n, compatible_subobject_action P n (G.fif_100 (integer_indexed_coefficients K (-1) (-1) n))) (R n : ℕ) : compatible_subobject_action P n (G.fif_100 (integer_indexed_coefficients K (-1) R n)) := by
  induction R generalizing n with
  | zero => exact integer_coefficients_family_condition G anti h n
  | succ R ih =>
    cases n with
    | zero => rw [integer_coeff_zero, G.finite_family_bound_one]; exact compatible_subobject_action.tendsto_of_flat_valuation_transfer
    | succ n =>
      rw [Nat.cast_succ, integer_coeff_succ, G.family_bound_add_2]
      exact ((ih n).mono anti n.le_succ).add (ih (n + 1))

def arithmetic_function_family_of_intertwining : M.F := G.coordinate_weight.represents_ultralimit_scalar_action (-(1 / 2))
def polynomial_model_element : M.F := G.w'.represents_ultralimit_scalar_action (1 / 2)

theorem transport_step_eq_ceil (a : ℝ) : (arithmetic_function_family_of_intertwining G).step a = G.finrank_le_sum_local_contributions ⌈a⌉ := by
  rw [arithmetic_function_family_of_intertwining, Mri_100.shift_step, G.coordinate_weight_step_eq_ceil]
  congr 2
  ring

theorem model_step_eq_reflected_ceil (a : ℝ) : (polynomial_model_element G).step a = G.weight_lt_of_boundary_bound (1 - ⌈a⌉) := by
  rw [polynomial_model_element, Mri_100.shift_step, G.step_eq_weight_neg_ceil, show a - 1 / 2 - 1 / 2 = a - 1 by ring, Int.ceil_sub_one, neg_sub]

theorem polynomial_model_add_eq_zero : (arithmetic_function_family_of_intertwining G).mul_volume_ball_le_lintegral_of_circle_average + (polynomial_model_element G).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  rw [arithmetic_function_family_of_intertwining, polynomial_model_element, Mri_100.first_moment_translate, Mri_100.first_moment_translate, G.paired_weights_add_eq_zero.mul_volume_ball_le_lintegral_of_circle_average]
  ring

theorem filtration_steps_complementary (R : ℕ) (m : ℤ) : IsCompl ((filtration_eq_self_of_bounded R (arithmetic_function_family_of_intertwining G)).step m) ((filtration_eq_self_of_bounded R (polynomial_model_element G)).step (1 - m)) := by
  rw [show 1 - (m : ℝ) = (1 - m : ℤ) by push_cast; rfl, truncate_step, truncate_step]
  rcases le_or_gt m (-R) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact isCompl_top_bot
  rcases le_or_gt m R with h' | h'
  · rw [ite_eq_right h.not_ge, ite_eq_left h', ite_eq_right (by omega), ite_eq_left (by omega), transport_step_eq_ceil, model_step_eq_reflected_ceil,
      Int.ceil_intCast, Int.ceil_intCast, sub_sub_cancel]
    exact G.is_compl_step_of_mass_zero m
  · rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge, ite_eq_left (by omega)]
    exact isCompl_bot_top

def scaled_pair_sum (b : M.F) (R : ℕ) : ControlledDifferential M :=
  ⟨filtration_eq_self_of_bounded R (arithmetic_function_family_of_intertwining G), filtration_eq_self_of_bounded R (polynomial_model_element G), filtration_eq_self_of_bounded R b, R, bounded_integral_filtration_of_element _ _, bounded_integral_filtration_of_element _ _, bounded_integral_filtration_of_element _ _,
    filtration_steps_complementary G R⟩

theorem valuation_estimate_le_filtration (T : ControlledDifferential M) (e : ℕ) : FilteredRationalSection T.A T.A' T.P e T.R ≤ T.valuation_estimate_of_local_coordinates.map_111 e := by
  intro f hf
  obtain ⟨h₀, h₁⟩ := coefficient_filtration_bound.1 hf
  refine Fin_101.mem_iinf_iff_1.2 fun v => ?_
  fin_cases v
  · refine ⟨f, (mem_coordinate_product_iff _ _).2 fun j => (h₀ j).1, ?_⟩
    change arithmeticAction_1 M.W (symmetric_power_matrix 1 e) f = f
    rw [symmetric_power_matrix_one, one_matrix_action]
  · refine ⟨fun j => f j.rev, (mem_coordinate_product_iff _ _).2 fun j => ?_, funext fun i => ?_⟩
    · have := (h₀ j.rev).2
      rwa [show e - 1 - j.rev = j by rw [Fin.val_rev]; omega] at this
    · exact (ControlledDifferential.symmetric_power_action_reverse e _ i).trans (by rw [Fin.rev_rev])
  · refine ⟨arithmeticAction_1 M.W (exists_unique_power_series_lift K e) f, (mem_coordinate_product_iff _ _).2 fun j => ?_, ?_⟩
    · have := h₁ j
      rwa [ControlledDifferential.P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
    · change arithmeticAction_1 M.W (symmetric_power_matrix (ControlledDifferential.filtration_data_of_injective_cast K 2) e) _ = f
      rw [matrix_action_comp_1, mul_eq_one_comm.1 (ControlledDifferential.power_series_mul_symmetric_power_eq_one e), one_matrix_action]

def cont_diff_and_polynomial_of_linear_generators (K : Type) [Field K] (R m : ℕ) (H : ℤ) : K[X] :=
  if H ∈ Set.Icc (-R : ℤ) R then (X - C 1) ^ m * X ^ (R - H).toNat else 0

variable {R m : ℕ} {H : ℤ}

theorem generator_eq_shifted_power (h : H ∈ Set.Icc (-R : ℤ) R) : cont_diff_and_polynomial_of_linear_generators K R m H = (X - C 1) ^ m * X ^ (R - H).toNat := ite_eq_left h

theorem coeff_eq_zero_of_lt_sub {i : ℕ} (h : H < R - i) : (cont_diff_and_polynomial_of_linear_generators K R m H).coeff i = 0 := by
  rw [cont_diff_and_polynomial_of_linear_generators]
  split_ifs with hH
  · rw [coeff_mul_X_pow', ite_eq_right (by omega)]
  · rfl

theorem generator_coeff_eq_zero_above_degree {i : ℕ} (h : (R + m : ℤ) - i < H) : (cont_diff_and_polynomial_of_linear_generators K R m H).coeff i = 0 := by
  rw [cont_diff_and_polynomial_of_linear_generators]
  split_ifs with hH
  · refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    rw [natDegree_pow, natDegree_X_sub_C, natDegree_X_pow]
    have := hH.2
    omega
  · rfl

theorem degree_lt_twice_add : (cont_diff_and_polynomial_of_linear_generators K R m H).degree < (2 * R + m + 1 : ℕ) := by
  refine (degree_lt_iff_coeff_zero _ _).2 fun i hi => ?_
  by_cases hH : H ∈ Set.Icc (-R : ℤ) R
  · exact generator_coeff_eq_zero_above_degree (by have := hH.1; omega)
  · rw [cont_diff_and_polynomial_of_linear_generators, ite_eq_right hH, coeff_zero]

theorem coeff_eq_ite_shift (h : H ∈ Set.Icc (-R : ℤ) R) (j : ℕ) : (taylor 1 (cont_diff_and_polynomial_of_linear_generators K R m H)).coeff j =
    if m ≤ j then integer_indexed_coefficients K (-1) R (j - m) H else 0 := by
  rw [generator_eq_shifted_power h, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right, taylor_X_pow,
    coeff_X_pow_mul', C_1, coeff_X_add_one_pow, integer_indexed_coefficients,
    show -1 * H + R = ((R - H).toNat : ℕ) by have := h.2; omega, Ring.choose_natCast, Int.cast_natCast]

theorem bivariate_eval_sum (h : H ∈ Set.Icc (-R : ℤ) R) {t : K} (ht : t ≠ 0) :
    (cont_diff_and_polynomial_of_linear_generators K R m H).eval t = (t - 1) ^ m * t ^ R * t⁻¹ ^ H := by
  rw [generator_eq_shifted_power h, eval_mul, eval_pow, eval_pow, eval_sub, eval_X, eval_C, mul_assoc, ← zpow_natCast t (R - H).toNat,
    Int.toNat_of_nonneg (by have := h.2; omega), zpow_sub₀ ht, zpow_natCast, inv_zpow, div_eq_mul_inv]

variable (R m) in
def valuation_bound_of_derivation_stability (v : M.W) (i : Fin (2 * R + m + 1)) : M.W := (G.fif_100 fun H => (cont_diff_and_polynomial_of_linear_generators K R m H).coeff i).1 v

theorem sum_coeff_smul_eq_transformed_coeff (v : M.W) (T : K[X] →ₗ[K] K[X]) (r : ℕ) :
    ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r • valuation_bound_of_derivation_stability G R m v i =
      (G.fif_100 fun H => (T (cont_diff_and_polynomial_of_linear_generators K R m H)).coeff r).1 v := by
  simp only [← NumberFieldGenerationBounds.sum_coeff_eq_map_coeff T degree_lt_twice_add r]
  rw [family_map_linear_combination]
  simp [valuation_bound_of_derivation_stability]

variable {b : M.F} {v : M.W}

theorem mem_filtered_section_of_step (low : ∀ n, compatible_subobject_action (fun l : ℤ => b.step l) n (G.fif_100 (integer_indexed_coefficients K (-1) (-1) n)))
    (wed_100 : (G.thi_100 (Set.Icc (-R : ℤ) R)).1 v = v) (hb : v ∈ bounded_aeval_of_common_denominator (b.step (R - m : ℤ))) :
    valuation_bound_of_derivation_stability G R m v ∈ (FilteredRationalSection (scaled_pair_sum G b R).A (scaled_pair_sum G b R).A' (scaled_pair_sum G b R).P (2 * R + m + 1) R).1 := by
  refine coefficient_filtration_bound.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  · refine complexity_bound_mono ?_ (family_map_mem_rank_step G (i := R - (i : ℕ)) (fun H => coeff_eq_zero_of_lt_sub) v)
    have := step_le_bounded_filtration (R := R) (arithmetic_function_family_of_intertwining G) (m := R - (i : ℕ)) (by omega)
    rwa [transport_step_eq_ceil, Int.ceil_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
  · refine complexity_bound_mono ?_ (family_map_mem_weight_step G (i := 1 - (R - (2 * R + m + 1 - 1 - i : ℕ)))
      (fun H hH => generator_coeff_eq_zero_above_degree (by have := i.2; omega)) v)
    have := step_le_bounded_filtration (R := R) (polynomial_model_element G) (m := R - (2 * R + m + 1 - 1 - i : ℕ)) (by omega)
    rwa [model_step_eq_reflected_ceil, Int.ceil_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
  · have coefficient_eq_mul_exp := sum_coeff_smul_eq_transformed_coeff G (R := R) (m := m) v (taylor 1) j
    simp only [taylor_X_pow, C_1, coeff_X_add_one_pow] at coefficient_eq_mul_exp
    rw [co, coefficient_eq_mul_exp, finite_family_apply_congr G wed_100 fun H hH => coeff_eq_ite_shift hH j]
    refine complexity_bound_mono (step_le_bounded_filtration b (by omega)) ?_
    split_ifs with hj
    · have anti : Antitone fun l : ℤ => b.step l := fun _ _ h => b.anti (Int.cast_le.2 h)
      have := compatible_integer_coeff_action G anti low R (j - m) (R - m) ⟨fun _ => v, hb, rfl⟩
      rwa [show (R - m - (j - m : ℕ) : ℤ) = R - j by omega] at this
    · rw [finite_family_zero]
      exact zero_mem _

theorem geometric_family_eval (wed_100 : (G.thi_100 (Set.Icc (-R : ℤ) R)).1 v = v) {t : K} (ht : t ≠ 0) :
    arithmeticAction_1 M.W (binary_monomial_row (t, 1) _) (valuation_bound_of_derivation_stability G R m v) () = ((t - 1) ^ m * t ^ R) • (G.fif_100 fun H => t⁻¹ ^ H).1 v := by
  have := sum_coeff_smul_eq_transformed_coeff G (R := R) (m := m) v (taylor t) 0
  simp only [taylor_coeff_zero, eval_pow, eval_X] at this
  simp only [binary_map_apply_eq_sum, binary_monomial_row, one_pow, mul_one]
  rw [this, finite_family_apply_congr G wed_100 (c' := ((t - 1) ^ m * t ^ R) • fun H => t⁻¹ ^ H) fun H hH => bivariate_eval_sum hH ht,
    G.family_map_smul]
  rfl

theorem step_mem_of_compatible_action [Infinite K] (low : ∀ n, compatible_subobject_action (fun l : ℤ => b.step l) n (G.fif_100 (integer_indexed_coefficients K (-1) (-1) n)))
    (wed_100 : (G.thi_100 (Set.Icc (-R : ℤ) R)).1 v = v) {l : ℤ} (hl : l ≤ R) (hb : v ∈ bounded_aeval_of_common_denominator (b.step l)) {t : K} (h₀ : t ≠ 0)
    (h₁ : t ≠ 1) : (G.fif_100 fun H => t⁻¹ ^ H).1 v ∈ bounded_aeval_of_common_denominator (((scaled_pair_sum G b R).valuation_estimate_of_local_coordinates.exi_107.exi_113 (t, 1)).step l) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = R - m := ⟨(R - l).toNat, by omega⟩
  have off : (scaled_pair_sum G b R).valuation_estimate_of_local_coordinates.uniform_polynomial_criterion (t, 1) := by
    refine ⟨by simp, fun v => ?_⟩
    fin_cases v <;> simp [Data_1.polynomial_expression_bound_map_of_monomials, ControlledDifferential.valuation_estimate_of_local_coordinates, ControlledDifferential.filtration_data_of_injective_cast, h₀, ← sub_eq_add_neg, sub_eq_zero, h₁]
  have idx : (scaled_pair_sum G b R).valuation_estimate_of_local_coordinates.exists_common_coordinate_indexing (R - m : ℤ) = 2 * R + m + 1 := by
    rw [Data_1.exists_common_coordinate_indexing, ControlledDifferential.valuation_bound_eq_three_mul_radius, Int.ceil_intCast, show (scaled_pair_sum G b R).R = R from rfl]
    omega
  have unit : (t - 1) ^ m * t ^ R ≠ 0 := mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h₁)) (pow_ne_zero _ h₀)
  rw [Data_1.fiber_value_eq_of_criterion _ off, Data_1.step_eq_map_binary_monomial _ off, idx, ← Submodule.smul_mem_iff _ unit, ← geometric_family_eval G wed_100 h₀]
  exact ⟨_, valuation_estimate_le_filtration (scaled_pair_sum G b R) _ (mem_filtered_section_of_step G low wed_100 hb), rfl⟩

end Ari_102.Pri_101.PolynomialCongruences
