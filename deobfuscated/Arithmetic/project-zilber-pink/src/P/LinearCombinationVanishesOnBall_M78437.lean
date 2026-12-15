import Mathlib
import P.FiniteClosureOfMulSubMul_M18561

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.A.PolynomialDifferentiation_3

open Complex Metric

theorem linear_combination_vanishes_on_ball {N δ : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (K : ℕ) (K0 : ℝ) (hK0 : 1 ≤ K0)
    (hS : ∀ c : Fin N → ℂ,
      ((∀ l ≤ K, complex_structure_intertwine l (fun q => ∑ j, c j * g j q) 0 = 0) →
          ∀ q ∈ ball (0 : ℂ) 1, ∑ j, c j * g j q = 0) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ l ≤ K, ‖complex_structure_intertwine l (fun q => ∑ j, c j * g j q) 0‖ ≤ M) →
        ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
          ‖(∑ j, c j * g j q) -
              ∑ k ∈ Finset.range (K + 1), complex_structure_intertwine k (fun q => ∑ j, c j * g j q) 0 * q ^ k‖ ≤
            2 * (K0 * M) * (2 * ‖q‖) ^ (K + 1))
    (μ1 : ℕ) (h_mem_1338 : ℝ)
    (hB : ∀ v : Fin ((δ + 1) * (K + 1)) → ℂ, ∀ ζ ∈ ({0} : Set ℂ),
      (v ≠ 0 → complex_function_growth_condition μ1 h_mem_1338 (1 / 4) (fun u => ∑ j, v j * finite_closure_of_mul_sub_mul δ K j u) ζ) ∧
        ∃ l ≤ μ1, ‖v‖ ≤ h_mem_1338 * ‖complex_structure_intertwine l (fun u => ∑ j, v j * finite_closure_of_mul_sub_mul δ K j u) ζ‖)
    (w : Fin (δ + 1) → Fin N → ℂ) (hw : ∃ u ∈ matrix_point_compatibility, weighted_complex_sum g w u ≠ 0)
    (ζ : ℂ) (hζ : 3 / 4 ≤ ζ.im)
    (tangent_size_one_of_height_axioms : Real.exp 2 * ‖eval_product_coeff_relation ζ‖ ≤ 1 / 4)
    (rat_norm_inv_two_le_one : (δ + 1) * (2 * K0 * (2 * Real.exp 2) ^ (K + 1)) * ‖eval_product_coeff_relation ζ‖ * |h_mem_1338| * 4 ^ μ1 ≤ 1 / 2) :
    complex_function_growth_condition μ1 (2 * h_mem_1338 + 1) (1 / 4) (weighted_complex_sum g w) ζ := by
  obtain ⟨w', hw'⟩ := exists_translated_weights g w ζ
  set q0 := eval_product_coeff_relation ζ with tan_101
  set Q := Real.exp 2 with hQ
  set C1 : ℝ := (δ + 1) * (2 * K0 * (2 * Q) ^ (K + 1)) with integral_finset
  have h_ne_zero_889 : q0 ≠ 0 := Complex.exp_ne_zero _
  have h_lt_1326 : 0 < ‖q0‖ := norm_pos_iff.2 h_ne_zero_889
  have h_loc_3705 : 1 ≤ Q := Real.one_le_exp (by norm_num)
  have h_le_7518 : ‖q0‖ ≤ 1 := by nlinarith
  have h_le_4153 : 0 ≤ K0 := by linarith
  have h_le_2855 : 0 ≤ C1 := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg zero_le_two h_le_4153)
    (by positivity))
  set x' : Fin ((δ + 1) * (K + 1)) → ℂ := fun i =>
    complex_structure_intertwine ((finProdFinEquiv.symm i).2 : ℕ) (weighted_function_value g w' (finProdFinEquiv.symm i).1) 0 with hx'
  set x : Fin ((δ + 1) * (K + 1)) → ℂ := fun i => x' i * q0 ^ ((finProdFinEquiv.symm i).2 : ℕ)
    with hx
  set H : ℂ → ℂ := fun v => weighted_complex_sum g w (ζ + v) with hH
  set E : ℂ → ℂ := fun v => ∑ i, x i * finite_closure_of_mul_sub_mul δ K i v with hE
  set M := ‖x'‖ with hM
  have h_le_69 : M * ‖q0‖ ^ K ≤ ‖x‖ := by
    have hp : 0 < ‖q0‖ ^ K := pow_pos h_lt_1326 K
    have h : M ≤ ‖x‖ / ‖q0‖ ^ K := by
      refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hp.le)).2 (fun i => ?_)
      rw [le_div_iff₀ hp]
      calc ‖x' i‖ * ‖q0‖ ^ K ≤ ‖x' i‖ * ‖q0‖ ^ ((finProdFinEquiv.symm i).2 : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) h_le_7518
              (Fin.is_le _)) (norm_nonneg _)
        _ = ‖x i‖ := by simp only [x, norm_mul, norm_pow]
        _ ≤ ‖x‖ := norm_le_pi_norm x i
    rwa [le_div_iff₀ hp] at h
  have h_loc_16179 : ∀ j : Fin (δ + 1), ∀ l ≤ K, ‖complex_structure_intertwine l (fun q => ∑ k, w' j k * g k q) 0‖ ≤ M := by
    intro j l hl
    have h := norm_le_pi_norm x' (finProdFinEquiv (j, ⟨l, by omega⟩))
    simp only [x', Equiv.symm_apply_apply] at h
    exact h
  have h_loc_7303 : x ≠ 0 := by
    intro hx0
    obtain ⟨u, hu, hfu⟩ := hw
    apply hfu
    have h_loc_10227 : ∀ j, ∀ q ∈ ball (0 : ℂ) 1, ∑ k, w' j k * g k q = 0 := by
      intro j
      refine (hS (w' j)).1 (fun l hl => ?_)
      have h := congrFun hx0 (finProdFinEquiv (j, ⟨l, by omega⟩))
      simp only [x, x', Pi.zero_apply, Equiv.symm_apply_apply] at h
      rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ h_ne_zero_889)
    have hu2 : ζ + (u - ζ) = u := by ring
    have h := hw' (u - ζ)
    rw [hu2] at h
    rw [h]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hmem : q0 * eval_product_coeff_relation (u - ζ) ∈ ball (0 : ℂ) 1 := by
      rw [tan_101, ← eval_add_eq_mul, hu2]
      exact place_parameter_mem_unit_ball hu
    simp only [weighted_function_value]
    rw [h_loc_10227 j _ hmem, mul_zero]
  obtain ⟨h_arg_352, exists_square_decomposition_of_quartic, exc_100, hxb⟩ := hB x 0 rfl
  obtain ⟨h_le_1469, -, l1, level_ne_one, -, h_loc_14878⟩ := h_arg_352 h_loc_7303
  have h_loc_20960 : DifferentiableOn ℂ H (ball 0 (1 / 2)) :=
    (differentiable_on_weighted_sum g hg w).comp (s := ball 0 (1 / 2)) (f := fun v => ζ + v) (by fun_prop)
      (fun v wed_100 => add_mem_of_mem_half_ball hζ wed_100)
  have h_le_3797 : Differentiable ℂ E := by
    simp only [E, finite_closure_of_mul_sub_mul, eval_product_coeff_relation]
    fun_prop
  have hT : ∀ t ∈ closedBall (0 : ℂ) (1 / 4), ‖H t - E t‖ ≤ C1 * ‖q0‖ * ‖x‖ := by
    intro t ht
    have ht' : ‖t‖ ≤ 1 / 4 := by simpa using ht
    have hee : ‖eval_product_coeff_relation t‖ ≤ Q := by
      rw [EllipticFunctionArithmetic.norm_q_param_1]
      apply Real.exp_le_exp.2
      have h1 := abs_le.1 (Complex.abs_im_le_norm t)
      have hpi := Real.pi_pos
      have h_loc_22461 := Real.pi_le_four
      nlinarith
    have hq : ‖q0 * eval_product_coeff_relation t‖ ≤ Q * ‖q0‖ := by
      rw [norm_mul]
      nlinarith [norm_nonneg q0, norm_nonneg (eval_product_coeff_relation t)]
    have hq4 : ‖q0 * eval_product_coeff_relation t‖ ≤ 1 / 4 := by linarith
    have h_mem_1411 : E t = ∑ j : Fin (δ + 1), t ^ (j : ℕ) * ∑ k ∈ Finset.range (K + 1),
        complex_structure_intertwine k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * eval_product_coeff_relation t) ^ k := by
      simp only [E, sum_basis_eq_double_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range (fun k => complex_structure_intertwine k (fun q => ∑ k', w' j k' * g k' q) 0 *
        (q0 * eval_product_coeff_relation t) ^ k) (K + 1)]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [x, x', Equiv.symm_apply_apply, mul_pow]
      rw [show weighted_function_value g w' j = fun q => ∑ k', w' j k' * g k' q from rfl]
      ring
    have h_loc_19150 : H t = ∑ j : Fin (δ + 1), t ^ (j : ℕ) * ∑ k', w' j k' * g k' (q0 * eval_product_coeff_relation t) := by
      simp only [H]
      rw [hw' t]
      rfl
    rw [h_loc_19150, h_mem_1411, ← Finset.sum_sub_distrib]
    have hj : ∀ j : Fin (δ + 1), ‖t ^ (j : ℕ) * ∑ k', w' j k' * g k' (q0 * eval_product_coeff_relation t) -
        t ^ (j : ℕ) * ∑ k ∈ Finset.range (K + 1),
          complex_structure_intertwine k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * eval_product_coeff_relation t) ^ k‖ ≤
        2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) := by
      intro j
      rw [← mul_sub, norm_mul, norm_pow]
      have h1 : ‖t‖ ^ (j : ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
      have hr := (hS (w' j)).2 M (norm_nonneg _) (h_loc_16179 j) (q0 * eval_product_coeff_relation t) hq4
      have hKM : 0 ≤ 2 * (K0 * M) := mul_nonneg zero_le_two (mul_nonneg h_le_4153 (norm_nonneg _))
      calc ‖t‖ ^ (j : ℕ) * ‖∑ k', w' j k' * g k' (q0 * eval_product_coeff_relation t) - ∑ k ∈ Finset.range (K + 1),
            complex_structure_intertwine k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * eval_product_coeff_relation t) ^ k‖
          ≤ 1 * (2 * (K0 * M) * (2 * ‖q0 * eval_product_coeff_relation t‖) ^ (K + 1)) :=
            mul_le_mul h1 hr (norm_nonneg _) zero_le_one
        _ ≤ 2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by linarith) _) hKM
    calc _ ≤ ∑ j : Fin (δ + 1), 2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun j _ => hj j))
      _ = C1 * ‖q0‖ * (M * ‖q0‖ ^ K) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_finset]
          push_cast
          ring
      _ ≤ C1 * ‖q0‖ * ‖x‖ := mul_le_mul_of_nonneg_left h_le_69 (mul_nonneg h_le_2855 (norm_nonneg _))
  have h_loc_10579 : DifferentiableOn ℂ (fun v => H v - E v) (ball 0 (1 / 2)) :=
    h_loc_20960.sub h_le_3797.differentiableOn
  have hsplit : ∀ l, complex_structure_intertwine l H 0 = complex_structure_intertwine l E 0 + complex_structure_intertwine l (fun v => H v - E v) 0 := by
    intro l
    calc complex_structure_intertwine l H 0 = complex_structure_intertwine l (fun v => E v + (H v - E v)) 0 := by
          congr 1
          funext v
          ring
      _ = _ := complex_operator_add isOpen_ball (mem_ball_self (by norm_num)) h_le_3797.differentiableOn h_loc_10579 l
  set τ := C1 * ‖q0‖ * ‖x‖ with hτ
  have hme_102 : ∀ l, ‖complex_structure_intertwine l (fun v => H v - E v) 0‖ * (1 / 4) ^ l ≤ τ := by
    intro l
    refine EllipticFunctionArithmetic.A.elliptic_differential_independence _ 0 (1 / 4) _ (by norm_num) ?_ hT l
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    exact h_loc_10579.mono (closedBall_subset_ball (by norm_num))
  obtain ⟨separating_coordinates_smul, hls, hmax⟩ := Finset.exists_max_image (Finset.range (μ1 + 1))
    (fun l => ‖complex_structure_intertwine l H 0‖ * (1 / 4 : ℝ) ^ l) ⟨0, by simp⟩
  set m := ‖complex_structure_intertwine separating_coordinates_smul H 0‖ * (1 / 4 : ℝ) ^ separating_coordinates_smul with hm
  have h_loc_1938 : ∀ l ≤ μ1, ‖complex_structure_intertwine l E 0‖ * (1 / 4 : ℝ) ^ l ≤ m + τ := by
    intro l hl
    have h1 : complex_structure_intertwine l E 0 = complex_structure_intertwine l H 0 - complex_structure_intertwine l (fun v => H v - E v) 0 := by
      rw [hsplit l]
      ring
    rw [h1]
    have hp : 0 ≤ (1 / 4 : ℝ) ^ l := by positivity
    calc ‖complex_structure_intertwine l H 0 - complex_structure_intertwine l (fun v => H v - E v) 0‖ * (1 / 4) ^ l
        ≤ (‖complex_structure_intertwine l H 0‖ + ‖complex_structure_intertwine l (fun v => H v - E v) 0‖) * (1 / 4) ^ l :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) hp
      _ = ‖complex_structure_intertwine l H 0‖ * (1 / 4) ^ l + ‖complex_structure_intertwine l (fun v => H v - E v) 0‖ * (1 / 4) ^ l := by ring
      _ ≤ m + τ := add_le_add (hmax l (Finset.mem_range.2 (by omega))) (hme_102 l)
  have hmt : 0 ≤ m + τ := le_trans (by positivity) (h_loc_1938 0 (Nat.zero_le _))
  have hx2 : ‖x‖ ≤ h_mem_1338 * 4 ^ μ1 * (m + τ) := by
    have h4 : ‖complex_structure_intertwine exists_square_decomposition_of_quartic E 0‖ ≤ (m + τ) * 4 ^ μ1 := by
      have ha := h_loc_1938 exists_square_decomposition_of_quartic exc_100
      have ten_101 : (4 : ℝ) ^ exists_square_decomposition_of_quartic ≤ 4 ^ μ1 := pow_le_pow_right₀ (by norm_num) exc_100
      calc ‖complex_structure_intertwine exists_square_decomposition_of_quartic E 0‖ = ‖complex_structure_intertwine exists_square_decomposition_of_quartic E 0‖ * (1 / 4 : ℝ) ^ exists_square_decomposition_of_quartic * 4 ^ exists_square_decomposition_of_quartic := by
            rw [mul_assoc, ← mul_pow]
            norm_num
        _ ≤ (m + τ) * 4 ^ exists_square_decomposition_of_quartic := mul_le_mul_of_nonneg_right ha (by positivity)
        _ ≤ (m + τ) * 4 ^ μ1 := mul_le_mul_of_nonneg_left ten_101 hmt
    calc ‖x‖ ≤ h_mem_1338 * ‖complex_structure_intertwine exists_square_decomposition_of_quartic E 0‖ := hxb
      _ ≤ h_mem_1338 * ((m + τ) * 4 ^ μ1) := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = h_mem_1338 * 4 ^ μ1 * (m + τ) := by ring
  have h_le_6863 : τ ≤ m := by
    have h1 : τ ≤ C1 * ‖q0‖ * (h_mem_1338 * 4 ^ μ1 * (m + τ)) :=
      mul_le_mul_of_nonneg_left hx2 (mul_nonneg h_le_2855 (norm_nonneg _))
    rw [abs_of_pos (by linarith : (0 : ℝ) < h_mem_1338)] at rat_norm_inv_two_le_one
    have h3 : (C1 * ‖q0‖ * h_mem_1338 * 4 ^ μ1) * (m + τ) ≤ 1 / 2 * (m + τ) :=
      mul_le_mul_of_nonneg_right rat_norm_inv_two_le_one hmt
    have h2 : C1 * ‖q0‖ * (h_mem_1338 * 4 ^ μ1 * (m + τ)) = (C1 * ‖q0‖ * h_mem_1338 * 4 ^ μ1) * (m + τ) := by ring
    linarith
  have h_lt_203 : 0 < m := by
    by_contra hle
    have hle' : m ≤ 0 := not_lt.1 hle
    have hx0 : ‖x‖ ≤ 0 := le_trans hx2 (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith) (by positivity)) (by linarith))
    exact h_loc_7303 (norm_le_zero_iff.1 hx0)
  have eva_108 : complex_structure_intertwine separating_coordinates_smul H 0 ≠ 0 := by
    intro h0
    rw [hm, h0, norm_zero, zero_mul] at h_lt_203
    exact lt_irrefl _ h_lt_203
  have differential_condition : complex_function_growth_condition μ1 (2 * h_mem_1338 + 1) (1 / 4) H 0 := by
    refine ⟨by linarith, ?_, separating_coordinates_smul, by simpa [Nat.lt_succ_iff] using hls, eva_108, fun t ht => ?_⟩
    · rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
      exact h_loc_20960
    · have h_mem_1411 : ‖E t‖ ≤ h_mem_1338 * (m + τ) := by
        calc ‖E t‖ ≤ h_mem_1338 * ‖complex_structure_intertwine l1 E 0‖ * (1 / 4) ^ l1 := h_loc_14878 t ht
          _ = h_mem_1338 * (‖complex_structure_intertwine l1 E 0‖ * (1 / 4) ^ l1) := by ring
          _ ≤ h_mem_1338 * (m + τ) := mul_le_mul_of_nonneg_left (h_loc_1938 l1 level_ne_one) (by linarith)
      have hsum : ‖H t‖ ≤ ‖E t‖ + ‖H t - E t‖ := by
        calc ‖H t‖ = ‖E t + (H t - E t)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      have h3 : h_mem_1338 * (m + τ) ≤ h_mem_1338 * (2 * m) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h4 := hT t ht
      calc ‖H t‖ ≤ (2 * h_mem_1338 + 1) * m := by nlinarith
        _ = (2 * h_mem_1338 + 1) * ‖complex_structure_intertwine separating_coordinates_smul H 0‖ * (1 / 4) ^ separating_coordinates_smul := by rw [hm]; ring
  exact growth_of_translate_zero differential_condition

end EllipticFunctionArithmetic.A.PolynomialDifferentiation_3

namespace EllipticFunctionArithmetic.A

open Complex Metric EllipticFunctionArithmetic.A.PolynomialDifferentiation_3

theorem elliptic_derivative_condition : EllipticFunctionArithmetic.A.derivative_rank_condition_1 := by
  intro N δ g hg
  obtain ⟨K, K0, hK0, hS⟩ := exists_uniform_jet_bound g hg
  obtain ⟨μ1, h_mem_1338, hB⟩ := EllipticFunctionArithmetic.A.differential_independence_holds_1 ((δ + 1) * (K + 1)) (finite_closure_of_mul_sub_mul δ K) {v : ℂ | -1 < v.im} {0}
    (1 / 4) is_open_shifted_half_plane is_connected_shifted_half_plane (fun i => (differentiable_exponential_monomial δ K i).differentiableOn) isCompact_singleton
    (by norm_num) (by norm_num)
    (fun ζ hζ => by rw [Set.mem_singleton_iff.1 hζ]; exact ball_subset_shifted_half_plane) (linear_independent_exponential_monomials δ K)
  set Q : ℝ := Real.exp 2 with hQ
  set C1 : ℝ := (δ + 1) * (2 * K0 * (2 * Q) ^ (K + 1)) with integral_finset
  set D : ℝ := 4 * Q + 2 * C1 * |h_mem_1338| * 4 ^ μ1 + 1 with hD
  have h_le_4153 : 0 ≤ K0 := by linarith
  have h_le_2855 : 0 ≤ C1 := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg zero_le_two h_le_4153)
    (by positivity))
  have h_ne_zero_368 : 0 < Q := Real.exp_pos _
  have hX : 0 ≤ 2 * C1 * |h_mem_1338| * 4 ^ μ1 := by positivity
  have hlt_101 : 0 < D := by linarith
  set r1 : ℝ := D⁻¹ with hr1
  have h_lt_621 : 0 < r1 := inv_pos.2 hlt_101
  set S : ℝ := -Real.log r1 / (2 * Real.pi) with h_loc_17124
  obtain ⟨μ2, h_le_5430, hC⟩ := EllipticFunctionArithmetic.A.finite_differential_criterion ((δ + 1) * N) (extended_function_family (δ := δ) g) matrix_point_compatibility (is_admissible_complex_vector S) (1 / 4)
    EllipticFunctionArithmetic.A.LogarithmicDerivative.is_open_matrix_compatibility is_preconnected_matrix_domain (differentiable_on_extended_family g hg) (is_compact_admissible_set S) (by norm_num) (by norm_num)
    (fun ζ hζ => ball_subset_compatible_domain S hζ)
  refine ⟨max μ1 μ2, max (2 * h_mem_1338 + 1) h_le_5430, fun w hw ζ hζ => ?_⟩
  obtain ⟨h_loc_16212, h_loc_14828, has_fderiv_at_im_of_has_deriv_at⟩ := hζ
  by_cases h_loc_18716 : ‖eval_product_coeff_relation ζ‖ ≤ r1
  · have h_le_7266 : ‖eval_product_coeff_relation ζ‖ * D ≤ 1 := by
      calc ‖eval_product_coeff_relation ζ‖ * D ≤ r1 * D := mul_le_mul_of_nonneg_right h_loc_18716 hlt_101.le
        _ = 1 := inv_mul_cancel₀ hlt_101.ne'
    have hn := norm_nonneg (eval_product_coeff_relation ζ)
    have tangent_size_one_of_height_axioms : Real.exp 2 * ‖eval_product_coeff_relation ζ‖ ≤ 1 / 4 := by
      have : ‖eval_product_coeff_relation ζ‖ * (4 * Q) ≤ ‖eval_product_coeff_relation ζ‖ * D := mul_le_mul_of_nonneg_left (by linarith) hn
      rw [← hQ]
      linarith
    have rat_norm_inv_two_le_one : (δ + 1) * (2 * K0 * (2 * Real.exp 2) ^ (K + 1)) * ‖eval_product_coeff_relation ζ‖ * |h_mem_1338| * 4 ^ μ1 ≤ 1 / 2 := by
      have : ‖eval_product_coeff_relation ζ‖ * (2 * C1 * |h_mem_1338| * 4 ^ μ1) ≤ ‖eval_product_coeff_relation ζ‖ * D :=
        mul_le_mul_of_nonneg_left (by linarith) hn
      rw [← hQ, ← integral_finset]
      nlinarith
    exact EllipticFunctionArithmetic.A.complex_differentiability _ _ _ _ _ _ _
      (linear_combination_vanishes_on_ball g hg K K0 hK0 hS μ1 h_mem_1338 hB w hw ζ has_fderiv_at_im_of_has_deriv_at tangent_size_one_of_height_axioms rat_norm_inv_two_le_one) (le_max_left _ _)
      (le_max_left _ _)
  · have hlt : r1 < Real.exp (-2 * Real.pi * ζ.im) := by
      rw [← EllipticFunctionArithmetic.norm_q_param_1]
      exact lt_of_not_ge h_loc_18716
    have exh_100 : Real.log r1 < -2 * Real.pi * ζ.im := by
      have := Real.log_lt_log h_lt_621 hlt
      rwa [Real.log_exp] at this
    have hpi := Real.pi_pos
    have hK : ζ ∈ is_admissible_complex_vector S := by
      refine ⟨h_loc_16212, h_loc_14828, has_fderiv_at_im_of_has_deriv_at, ?_⟩
      rw [h_loc_17124, le_div_iff₀ (by positivity)]
      linarith
    have hw' : ∃ u ∈ matrix_point_compatibility, ∑ p, w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 *
        extended_function_family (δ := δ) g p u ≠ 0 := by
      obtain ⟨u, hu, h⟩ := hw
      exact ⟨u, hu, by rwa [sum_extended_family_reindex]⟩
    have h := hC _ hw' ζ hK
    simp only [sum_extended_family_reindex] at h
    exact EllipticFunctionArithmetic.A.complex_differentiability _ _ _ _ _ _ _ h (le_max_right _ _) (le_max_right _ _)

end EllipticFunctionArithmetic.A
