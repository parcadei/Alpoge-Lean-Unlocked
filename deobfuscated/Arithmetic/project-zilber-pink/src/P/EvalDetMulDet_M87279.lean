import Mathlib
import P.ExistsCombinedThetaData_M07912

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PolynomialMatrix_4.AnalyticDegreeBounds
open Finset LinearApproximation LinearApproximation.A Real Matrix
variable {g : ℕ}

def exists_bounded_homogeneous_matrix (a : ℝ) : ℝ := a * (√(1 + a * a))⁻¹
def valuation_le_of_power_ratio_mem (a : ℝ) : ℝ := 1 / 3 + a + (1 + a * a) * (√(1 + a * a))⁻¹

theorem one_add_square_pos (a : ℝ) : 0 < 1 + a * a := by nlinarith [mul_self_nonneg a]
theorem filter_eq_gen_inf_comap (a : ℝ) : exists_bounded_homogeneous_matrix a = sin (arctan a) := by rw [sin_arctan, exists_bounded_homogeneous_matrix, sq, div_eq_mul_inv]
theorem ratio_eq_exp_arsinh (a : ℝ) : valuation_le_of_power_ratio_mem a = 1 / 3 + exp (arsinh a) := by
  rw [exp_arsinh, valuation_le_of_power_ratio_mem, sq, ← div_eq_mul_inv, div_sqrt, add_assoc]

theorem abs_normalized_parameter_lt_one (a : ℝ) : |exists_bounded_homogeneous_matrix a| < 1 := by
  have h := sqrt_pos.2 (one_add_square_pos a)
  rw [exists_bounded_homogeneous_matrix, ← div_eq_mul_inv, abs_div, abs_of_pos h, div_lt_one h]
  exact lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)

theorem bounded_coordinate_injective {a b : ℝ} (h : exists_bounded_homogeneous_matrix a = exists_bounded_homogeneous_matrix b) : a = b := by
  rw [filter_eq_gen_inf_comap, filter_eq_gen_inf_comap, sin_arctan, sin_arctan] at h
  exact arctan_injective (by rw [arctan_eq_arcsin, arctan_eq_arcsin, h])

theorem exists_scaled_coordinate_of_abs_lt {c u : ℝ} (h : |u| < c) : ∃ a, c * exists_bounded_homogeneous_matrix a = u := by
  have c0 := (abs_nonneg u).trans_lt h
  have k : |u / c| < 1 := by rwa [abs_div, abs_of_pos c0, div_lt_one c0]
  rw [abs_lt] at k
  refine ⟨tan (arcsin (u / c)), ?_⟩
  rw [filter_eq_gen_inf_comap, arctan_tan (neg_pi_div_two_lt_arcsin.2 k.1) (arcsin_lt_pi_div_two.2 k.2), sin_arcsin k.1.le k.2.le,
    mul_div_cancel₀ _ c0.ne']

theorem abs_scaled_coordinate_le {c : ℝ} (h : 0 ≤ c) (a : ℝ) : |c * exists_bounded_homogeneous_matrix a| ≤ c := by
  rw [abs_mul, abs_of_nonneg h]; exact mul_le_of_le_one_right h (abs_normalized_parameter_lt_one a).le

theorem one_third_lt_valuation_bound (a : ℝ) : 1 / 3 < valuation_le_of_power_ratio_mem a := by rw [ratio_eq_exp_arsinh]; linarith [exp_pos (arsinh a)]
theorem inverse_valuation_bounds (a : ℝ) : 0 < (valuation_le_of_power_ratio_mem a)⁻¹ ∧ (valuation_le_of_power_ratio_mem a)⁻¹ < 3 :=
  ⟨inv_pos.2 (by linarith [one_third_lt_valuation_bound a]), inv_lt_of_inv_lt₀ three_pos (by linarith [one_third_lt_valuation_bound a])⟩

def eva_110 (l : BoundedCoefficientFamily g) (a : ℝ) : ℝ :=
  l.elim (fun _ => 3 / 4 * exists_bounded_homogeneous_matrix a) fun p => if p.1.1 = p.1.2 then (valuation_le_of_power_ratio_mem a)⁻¹ / 2 - 1 else 3 / 4 * exists_bounded_homogeneous_matrix a
def mem_level_three_of_related (x : BoundedCoefficientFamily g → ℝ) : BoundedCoefficientFamily g → ℝ := fun l => tan (π / 2 * eva_110 l (x l))

theorem intertwiner_eval_det (x : BoundedCoefficientFamily g → ℝ) (l : BoundedCoefficientFamily g) : exists_rational_intertwiner_of_weight_vanishing (mem_level_three_of_related x l) = eva_110 l (x l) := by
  have h := fun a => (abs_scaled_coordinate_le (c := 3 / 4) (by norm_num) a).trans_lt (show (3 / 4 : ℝ) < 1 by norm_num)
  refine normalized_arctan_scaled_tan ?_
  rcases l with p | p
  · exact h _
  · simp only [eva_110, Sum.elim_inr]
    split_ifs
    exacts [abs_lt.2 ⟨by linarith [(inverse_valuation_bounds (x (.inr p))).1], by linarith [(inverse_valuation_bounds (x (.inr p))).2]⟩, h _]

theorem level_map_injective {x y : BoundedCoefficientFamily g → ℝ} (h : mem_level_three_of_related x = mem_level_three_of_related y) : x = y := funext fun l => by
  have k := (intertwiner_eval_det x l).symm.trans (h ▸ intertwiner_eval_det y l)
  rcases l with p | p
  · exact bounded_coordinate_injective (mul_left_cancel₀ (by norm_num) k)
  · simp only [eva_110, Sum.elim_inr] at k
    split_ifs at k
    · have : valuation_le_of_power_ratio_mem (x (.inr p)) = valuation_le_of_power_ratio_mem (y (.inr p)) := inv_injective (by linarith)
      rw [ratio_eq_exp_arsinh, ratio_eq_exp_arsinh] at this
      exact arsinh_injective (exp_injective (add_left_cancel this))
    · exact bounded_coordinate_injective (mul_left_cancel₀ (by norm_num) k)

theorem diagonal_parameter_formula (p : IndicatorDecomposition g) (x : BoundedCoefficientFamily g → ℝ) : indexed_univariate_polynomial p (mem_level_three_of_related x) = 3 / 4 * exists_bounded_homogeneous_matrix (x (.inl p)) := intertwiner_eval_det x _
theorem off_diagonal_parameter_formula {i j : Fin g} (h : i < j) (x : BoundedCoefficientFamily g → ℝ) : exists_fixed_tripotent_of_idempotent i j (mem_level_three_of_related x) = 3 / 4 * exists_bounded_homogeneous_matrix (x (.inr ⟨(i, j), h.le⟩)) := by
  rw [exists_fixed_tripotent_of_idempotent, dif_pos h]; exact (intertwiner_eval_det x _).trans (if_neg h.ne)
theorem diagonal_coordinate_inverse_formula (i : Fin g) (x : BoundedCoefficientFamily g → ℝ) : commute_or_bounded_common_multiple i (mem_level_three_of_related x) = (valuation_le_of_power_ratio_mem (x (.inr ⟨(i, i), le_rfl⟩)))⁻¹ := by
  rw [commute_or_bounded_common_multiple, dif_pos i.2]
  simp only [intertwiner_eval_det, eva_110, Sum.elim_inr, if_true, Fin.eta]
  ring

theorem comparison_product_eq_inverse (t : BoundedCoefficientFamily g → ℝ) (i : Fin g) : commute_or_bounded_common_multiple i t * exists_continuous_polynomial_divided_difference i t = (eval_product_coeff_relation i t)⁻¹ := by
  rw [exists_continuous_polynomial_divided_difference, coefficient_product_succ, mul_inv, mul_left_comm, mul_inv_cancel₀ (auxiliary_factor_pos_le_four _ t).1.ne', mul_one]

theorem first_diagonal_lower_bound (x : BoundedCoefficientFamily g → ℝ) : (∀ i j : Fin g, (i : ℕ) + 1 = j → exists_continuous_polynomial_divided_difference i (mem_level_three_of_related x) ≤ 3 * exists_continuous_polynomial_divided_difference j (mem_level_three_of_related x)) ∧
    ∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ exists_continuous_polynomial_divided_difference i (mem_level_three_of_related x) := by
  have k : ∀ j : Fin g, (eval_product_coeff_relation j (mem_level_three_of_related x))⁻¹ ≤ 3 * exists_continuous_polynomial_divided_difference j (mem_level_three_of_related x) := fun j => by
    rw [← comparison_product_eq_inverse, diagonal_coordinate_inverse_formula]; exact mul_le_mul_of_nonneg_right (inverse_valuation_bounds _).2.le ((exists_uniform_section_bound _).pos j).le
  refine ⟨fun i j h => by have := k j; rwa [← h] at this, fun i h => ?_⟩
  have := k i
  rw [h, show eval_product_coeff_relation 0 (mem_level_three_of_related x) = 1 from rfl, inv_one] at this
  linarith

theorem exists_reduced_triangular_decomposition {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : IndicatorDecomposition g → ℝ) (hX : ∀ p, |X p| < 3 / 4)
    (n1 : ∀ i, ν i i = 1) (power_growth_estimate_of_le_pow : ∀ i j, i < j → |ν i j| ≤ 1 / 2) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i)
    (hη : ∀ i, 8 * η ≤ d i) (h : ∀ i j, i ≤ j → |algebraic_dependence_over_tower Y i j - d i * ν i j| ≤ η) :
    ∃ x, (∀ p, indexed_univariate_polynomial p (mem_level_three_of_related x) = X p) ∧ ∀ i j, i ≤ j → derivation_expansion_with_integral_remainder i j (mem_level_three_of_related x) = Y i j := by
  obtain ⟨t, a1, a2, a3⟩ := reduced_matrix_estimate X (fun p => (hX p).trans (by norm_num)) n1 power_growth_estimate_of_le_pow d0 d1 d2 hη h
  have w : ∀ i, d i - η ≤ exists_continuous_polynomial_divided_difference i t ∧ exists_continuous_polynomial_divided_difference i t ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1, ← a2] at this
    constructor <;> linarith [this.1, this.2]
  have k : ∀ l, ∃ a, eva_110 l a = exists_rational_intertwiner_of_weight_vanishing (t l) := by
    rintro (p | ⟨⟨i, j⟩, hij⟩)
    · exact exists_scaled_coordinate_of_abs_lt (show |indexed_univariate_polynomial p t| < _ from a1 p ▸ hX p)
    rcases hij.eq_or_lt with e | l
    · obtain rfl : i = j := e
      have add_le_mul_add_div : commute_or_bounded_common_multiple i t < 3 := lt_of_mul_lt_mul_right (a := exists_continuous_polynomial_divided_difference i t) (by
        rw [comparison_product_eq_inverse]
        obtain ⟨_ | k, hk⟩ := i
        · rw [show eval_product_coeff_relation _ t = 1 from rfl, inv_one]; linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]
        · have hk' := Nat.lt_of_succ_lt hk
          change exists_continuous_polynomial_divided_difference ⟨k, hk'⟩ t < _
          linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩])
        ((exists_uniform_section_bound t).pos i).le
      have mul_pow_add_sq_le : 0 < (commute_or_bounded_common_multiple i t)⁻¹ - 1 / 3 := by rw [sub_pos, one_div]; exact inv_strictAnti₀ (auxiliary_factor_pos_le_four _ t).1 add_le_mul_add_div
      refine ⟨sinh (log ((commute_or_bounded_common_multiple i t)⁻¹ - 1 / 3)), ?_⟩
      simp only [eva_110, Sum.elim_inr, if_true]
      rw [ratio_eq_exp_arsinh, arsinh_sinh, exp_log mul_pow_add_sq_le, add_sub_cancel, inv_inv, commute_or_bounded_common_multiple, dif_pos i.2]
      ring
    · have l : i < j := l
      have e := theta_entry_eq_scaled (exists_universal_support_polynomial t) (exists_uniform_section_bound t).pos (fun i j l => (a3 i j l).symm) i j hij
      have b := abs_sub_abs_le_abs_sub (algebraic_dependence_over_tower Y i j) (d i * ν i j)
      have c := h i j hij
      rw [e] at b c
      rw [abs_mul, abs_mul, abs_of_pos (d0 i), abs_of_pos ((exists_uniform_section_bound t).pos i)] at b
      have : |exists_fixed_tripotent_of_idempotent i j t| < 3 / 4 := lt_of_mul_lt_mul_left (a := exists_continuous_polynomial_divided_difference i t) (by
        linarith [(w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (power_growth_estimate_of_le_pow i j l) (d0 i).le]) ((exists_uniform_section_bound t).pos i).le
      rw [exists_fixed_tripotent_of_idempotent, dif_pos l] at this
      simp only [eva_110, Sum.elim_inr, if_neg l.ne]
      exact exists_scaled_coordinate_of_abs_lt this
  choose x hx using k
  obtain rfl : mem_level_three_of_related x = t := funext fun l => parameter_injective ((intertwiner_eval_det x l).trans (hx l))
  exact ⟨x, a1, a3⟩

theorem coordinate_bound_of_mul_vec_bound {Y : Matrix (Fin g) (Fin g) ℝ} {N ε : ℝ} (is_compatible_lie_extension : 0 < N) (h1 : ∀ i, 1 < N * Y i i)
    (h2 : ∀ m : Fin g → ℝ, m ≠ 0 → ∑ i, Y i i * m i ^ 2 < N * (m ⬝ᵥ Y *ᵥ m)) {m : Fin g → ℝ} (h : ∀ i, |(Y *ᵥ m) i| ≤ ε)
    (i : Fin g) : |m i| ≤ N ^ 2 * (g * ε) := by
  obtain ⟨a, -, ha⟩ := exists_max_image univ (fun j => |m j|) ⟨i, mem_univ i⟩
  have e0 := (abs_nonneg _).trans (h i)
  refine (ha i (mem_univ i)).trans ?_
  rcases eq_or_ne (m a) 0 with z | z
  · rw [z, abs_zero]; positivity
  have shifted_commutator_sandwich_eq_zero := h2 m fun e => z (congrFun e a)
  have mul_106 := single_le_sum (f := fun i => Y i i * m i ^ 2) (fun i _ => mul_nonneg
    ((mul_pos_iff_of_pos_left is_compatible_lie_extension).1 (one_pos.trans (h1 i))).le (sq_nonneg _)) (mem_univ a)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : m ⬝ᵥ Y *ᵥ m ≤ g * (|m a| * ε) := (le_abs_self _).trans (abs_sum_le_dim_mul univ (by positivity) fun j _ =>
    (abs_mul _ _).trans_le (mul_le_mul (ha j (mem_univ j)) (h j) (abs_nonneg _) (abs_nonneg _)))
  have scaled_product_le_scaled_sq := mul_le_mul_of_nonneg_left ((mul_106.trans shifted_commutator_sandwich_eq_zero.le).trans (mul_le_mul_of_nonneg_left ad_mul_vec_eq_inclusion_mul_ad_mul_projection is_compatible_lie_extension.le)) is_compatible_lie_extension.le
  have connected_invariant_open_comparison := mul_le_mul_of_nonneg_right (h1 a).le (sq_nonneg (m a))
  rw [← sq_abs] at scaled_product_le_scaled_sq connected_invariant_open_comparison
  exact le_of_mul_le_mul_left (by linarith) (abs_pos.2 z)

section
variable {ι : Type} {L : List (Mie_100 ι)} (hL : ∀ l, (fun x : ι → ℝ => (√(1 + x l * x l))⁻¹) ∈ L)
include hL

theorem scaled_coordinate_mem_square (c : ℝ) (l : ι) : (fun x => c * exists_bounded_homogeneous_matrix (x l)) ∈ W L ^ 2 :=
  Submodule.smul_mem _ c (A.mul_mem_of_add_weights ((pow_one (W L)).ge (rat_linear_map_mem_lie_subalgebra l)) (tez_100 (hL l)))

theorem coordinate_function_mem_cube (l : ι) : (fun x => valuation_le_of_power_ratio_mem (x l)) ∈ W L ^ 3 :=
  have c := (pow_one (W L)).ge (rat_linear_map_mem_lie_subalgebra l)
  add_mem (add_mem (derivation_variable_mem_supported _) (up (by norm_num) c)) (A.mul_mem_of_add_weights (add_mem (derivation_variable_mem_supported 1) (A.mul_mem_of_add_weights c c)) (tez_100 (hL l)))

theorem remainder_mem_filtration (e : BoundedCoefficientFamily g → ι) (i j : Fin g) : (fun x => derivation_expansion_with_integral_remainder i j (mem_level_three_of_related (x ∘ e))) ∈ W L ^ (3 * g + 2 + 2) := by
  have a : ∀ i j, (fun x => exists_fixed_tripotent_of_idempotent i j (mem_level_three_of_related (x ∘ e))) ∈ W L ^ 2 := fun i j => by
    by_cases h : i < j
    · simp only [off_diagonal_parameter_formula h]; exact scaled_coordinate_mem_square hL _ _
    · rw [exists_fixed_tripotent_of_idempotent, dif_neg h]; exact derivation_variable_mem_supported _
  have b : ∀ k ≤ g, (fun x => (eval_product_coeff_relation k (mem_level_three_of_related (x ∘ e)))⁻¹) ∈ W L ^ (3 * k) := fun k hk => by
    induction k with
    | zero => exact derivation_variable_mem_supported (1 : ℝ)⁻¹
    | succ k ih =>
      simp only [coefficient_product_succ, mul_inv, diagonal_coordinate_inverse_formula ⟨k, hk⟩, inv_inv]
      exact A.mul_mem_of_add_weights (ih (Nat.le_of_succ_le hk)) (coordinate_function_mem_cube hL _)
  have c : (fun x => derivation_expansion_with_integral_remainder i j (mem_level_three_of_related (x ∘ e))) =
      ∑ k : Fin g, (fun x => (eval_product_coeff_relation (k + 1) (mem_level_three_of_related (x ∘ e)))⁻¹) * (fun x => exists_fixed_tripotent_of_idempotent k i (mem_level_three_of_related (x ∘ e))) * fun x => exists_fixed_tripotent_of_idempotent k j (mem_level_three_of_related (x ∘ e)) :=
    funext fun x => by simp [derivation_expansion_with_integral_remainder, matrix_mul_vec_eq_twice_component, exists_continuous_polynomial_divided_difference]
  rw [c]
  exact sum_mem fun k _ => A.mul_mem_of_add_weights (A.mul_mem_of_add_weights (up (Nat.mul_le_mul_left 3 k.2) (b _ k.2)) (a k i)) (a k j)

theorem word_condition_of_inv_sqrt_family [Fintype ι] [DecidableEq ι] (h : ∀ f ∈ L, ∃ l, (fun x : ι → ℝ => (√(1 + x l * x l))⁻¹) = f) : lie_word_list_condition 4 L := by
  intro f hf
  obtain ⟨l, rfl⟩ := h f hf
  have p := fun a => (sqrt_pos.2 (one_add_square_pos a)).ne'
  refine ⟨fun k => (ContDiff.sqrt (by fun_prop) fun x => (one_add_square_pos _).ne').inv fun x => p _, fun j => ?_⟩
  have d : ∀ a : ℝ, HasDerivAt (fun a : ℝ => (√(1 + a * a))⁻¹)
      (-(a * ((√(1 + a * a))⁻¹ * ((√(1 + a * a))⁻¹ * (√(1 + a * a))⁻¹)))) a := fun a =>
    (((((hasDerivAt_id' a).fun_mul (hasDerivAt_id' a)).const_add 1).sqrt (one_add_square_pos a).ne').fun_inv (p a)).congr_deriv (by
      have := p a
      field_simp
      ring)
  have w := tez_100 (hL l)
  refine Set.mem_of_eq_of_mem (funext fun x => (fderiv_scalar_comp_apply (u := fun x => x l) (differentiableAt_apply l x) (d (x l)) _).trans
    (congrArg _ (DFunLike.congr_fun (hasFDerivAt_apply l x).fderiv _))) ?_
  exact A.mul_mem_of_add_weights (D' := 0) (neg_mem (A.mul_mem_of_add_weights ((pow_one (W L)).ge (rat_linear_map_mem_lie_subalgebra l)) (A.mul_mem_of_add_weights w (A.mul_mem_of_add_weights w w)))) (derivation_variable_mem_supported _)
end

end PolynomialMatrix_4.AnalyticDegreeBounds
