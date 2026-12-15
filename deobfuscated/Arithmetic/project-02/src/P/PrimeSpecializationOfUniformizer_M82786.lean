import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace complex_log_identity

open Set Filter Topology Metric
open scoped ContDiff ComplexConjugate
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate mem_weight_subgroup_of_block_diagonal)

theorem scalar_of_frame_preserved {M c ε u K : ℝ} (hM : 0 < M) (hc : 0 < c) (hε : 0 < ε) (hu0 : 0 ≤ u)
    (hK : M ^ 3 / (c * ε ^ 2) ≤ K) : M * u ≤ c * K * u ^ 3 + ε := by
  have hK' : M ^ 3 / ε ^ 2 ≤ c * K := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hK
    nlinarith
  have hu3 : 0 ≤ u ^ 3 := by positivity
  by_cases h : M * u ≤ ε
  · have : 0 ≤ c * K * u ^ 3 := le_trans (mul_nonneg (by positivity) hu3)
      (mul_le_mul_of_nonneg_right hK' hu3)
    linarith
  · replace h := not_le.mp h
    have h2 : ε ^ 2 ≤ (M * u) ^ 2 := by nlinarith
    have h3 : M * u ≤ M ^ 3 / ε ^ 2 * u ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : M * u * ε ^ 2 ≤ M * u * (M * u) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      nlinarith [this]
    have h4 : M ^ 3 / ε ^ 2 * u ^ 3 ≤ c * K * u ^ 3 := mul_le_mul_of_nonneg_right hK' hu3
    linarith

theorem logarithmic_weight_bound (exists_map_of_projective_relations : NormalLevelSubgroup) {n : ℕ} (θ τ : Space_1 n → ℝ) (y v : Space_1 n) (P : ℝ)
    (hθ : ContDiffAt ℝ 2 θ y) (hτ : ContDiffAt ℝ 2 τ y) (h_ne_zero_1249 : 0 ≤ θ y) (h_le_5931 : θ y ≤ 1)
    (hP : 1 ≤ P) (h_le_4907 : 0 ≤ τ y) (h_loc_12494 : τ y ≤ P)
    (h_loc_9496 : ‖fderiv ℝ θ y‖ ≤ P) (h_le_5578 : ‖fderiv ℝ (fderiv ℝ θ) y‖ ≤ P)
    (h_arg_2089 : ‖fderiv ℝ τ y‖ ≤ P) (h_lt_665 : ‖fderiv ℝ (fderiv ℝ τ) y‖ ≤ P) :
    mem_weight_subgroup_of_block_diagonal (fun z => θ z ^ 3 * τ z) y v ≤ 16 * P ^ 3 * θ y * exists_bounded_radical_certificate v := by
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => t ^ 3) (θ y) :=
    (by fun_prop : ContDiff ℝ 2 (fun t : ℝ => t ^ 3)).contDiffAt
  have exists_normalized_moment_derivative : deriv (fun t : ℝ => t ^ 3) = fun t => 3 * t ^ 2 := by
    funext t; simp
  have has_deriv_at_linear_mul_difference : deriv (deriv (fun t : ℝ => t ^ 3)) (θ y) = 6 * θ y := by
    rw [exists_normalized_moment_derivative]; simp; ring
  have h_loc_7856 : ContDiffAt ℝ 2 (fun z => θ z ^ 3) y := hθ.pow 3
  have height_bound_prod := (exists_map_of_projective_relations.second.second_derivative_rule n (fun z => θ z ^ 3) τ 0 y v h_loc_7856 hτ).2.2.2.2
  have h_loc_14487 : mem_weight_subgroup_of_block_diagonal (fun z => θ z ^ 3) y v =
      3 * θ y ^ 2 * mem_weight_subgroup_of_block_diagonal θ y v + 6 * θ y * ‖complex_directional_term θ y v‖ ^ 2 := by
    have := exists_map_of_projective_relations.mem_weight_subgroup_of_block_diagonal.2.2.1 (Space_1 n) (fun t : ℝ => t ^ 3) θ y v hθ hχ
    rw [has_deriv_at_linear_mul_difference, exists_normalized_moment_derivative] at this
    exact this
  have hr : complex_directional_term (fun z => θ z ^ 3) y v = ((3 * θ y ^ 2 : ℝ) : ℂ) * complex_directional_term θ y v := by
    have := exists_map_of_projective_relations.first.real n (fun t : ℝ => t ^ 3) θ y v (hθ.differentiableAt (by simp))
      (hχ.differentiableAt (by simp))
    rw [exists_normalized_moment_derivative] at this
    exact this
  rw [h_loc_14487, hr] at height_bound_prod
  rw [height_bound_prod]
  have h_loc_10766 := (exists_map_of_projective_relations.second.real_function_condition n θ θ y v).1
  have h_loc_4608 := (exists_map_of_projective_relations.second.real_function_condition n τ τ y v).1
  have h_loc_23719 := (exists_map_of_projective_relations.first.bound n θ y v v).1
  have h_loc_1626 := (exists_map_of_projective_relations.first.bound n τ y v v).1
  have hN := (exists_map_of_projective_relations.first.bound n θ y v v).2.2.1
  have twisted_real_part_cosine_bound : (((3 * θ y ^ 2 : ℝ) : ℂ) * complex_directional_term θ y v * conj (complex_directional_term τ y v)).re ≤
      3 * θ y ^ 2 * (‖complex_directional_term θ y v‖ * ‖complex_directional_term τ y v‖) := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    ring
  set a := θ y
  set T := τ y
  set s := ‖v‖
  set X := ‖complex_directional_term θ y v‖
  set Y := ‖complex_directional_term τ y v‖
  have hs : 0 ≤ s := norm_nonneg _
  have h_loc_24386 : 0 ≤ X := norm_nonneg _
  have h_mem_1528 : 0 ≤ Y := norm_nonneg _
  clear_value a T s X Y
  have hP0 : 0 ≤ P := by linarith
  have h_le_8345 : X ≤ P * s := h_loc_23719.trans (mul_le_mul_of_nonneg_right h_loc_9496 hs)
  have h_loc_12612 : Y ≤ P * s := h_loc_1626.trans (mul_le_mul_of_nonneg_right h_arg_2089 hs)
  have h_le_2346 : |mem_weight_subgroup_of_block_diagonal θ y v| ≤ P * s ^ 2 := h_loc_10766.trans (mul_le_mul_of_nonneg_right h_le_5578 (by positivity))
  have h_le_6704 : |mem_weight_subgroup_of_block_diagonal τ y v| ≤ P * s ^ 2 := h_loc_4608.trans (mul_le_mul_of_nonneg_right h_lt_665 (by positivity))
  have analytic_germ_condition_holds : a ^ 3 ≤ a := by nlinarith [mul_nonneg h_ne_zero_1249 h_ne_zero_1249]
  have polynomial_differentiation : a ^ 2 ≤ a := by nlinarith
  have hPs : 0 ≤ P * s ^ 2 := by positivity
  have t1 : a ^ 3 * mem_weight_subgroup_of_block_diagonal τ y v ≤ a * (P * s ^ 2) :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h_le_6704) (by positivity)).trans
      (mul_le_mul_of_nonneg_right analytic_germ_condition_holds hPs)
  have h_ne_zero_522 : mem_weight_subgroup_of_block_diagonal θ y v * T ≤ P * s ^ 2 * P :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h_le_2346) h_le_4907).trans
      (mul_le_mul_of_nonneg_left h_loc_12494 hPs)
  have t2 : 3 * a ^ 2 * mem_weight_subgroup_of_block_diagonal θ y v * T ≤ a * (3 * P ^ 2 * s ^ 2) := by
    have h := mul_le_mul_of_nonneg_left h_ne_zero_522 (by positivity : (0 : ℝ) ≤ 3 * a ^ 2)
    have h' : 3 * a ^ 2 * (P * s ^ 2 * P) ≤ 3 * a * (P * s ^ 2 * P) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc 3 * a ^ 2 * mem_weight_subgroup_of_block_diagonal θ y v * T = 3 * a ^ 2 * (mem_weight_subgroup_of_block_diagonal θ y v * T) := by ring
      _ ≤ 3 * a ^ 2 * (P * s ^ 2 * P) := h
      _ ≤ 3 * a * (P * s ^ 2 * P) := h'
      _ = a * (3 * P ^ 2 * s ^ 2) := by ring
  have hX2 : X ^ 2 ≤ (P * s) ^ 2 := pow_le_pow_left₀ h_loc_24386 h_le_8345 2
  have matrix_submodule_bound_combined : 6 * a * X ^ 2 * T ≤ a * (6 * P ^ 3 * s ^ 2) := by
    have h := mul_le_mul hX2 h_loc_12494 h_le_4907 (by positivity)
    have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 6 * a)
    calc 6 * a * X ^ 2 * T = 6 * a * (X ^ 2 * T) := by ring
      _ ≤ 6 * a * ((P * s) ^ 2 * P) := h'
      _ = a * (6 * P ^ 3 * s ^ 2) := by ring
  have hXY : X * Y ≤ (P * s) * (P * s) := mul_le_mul h_le_8345 h_loc_12612 h_mem_1528 (by positivity)
  have integral_base_of_positive_level : 2 * (3 * a ^ 2 * (X * Y)) ≤ a * (6 * P ^ 2 * s ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hXY (by positivity : (0 : ℝ) ≤ 6 * a ^ 2)
    have h' : 6 * a ^ 2 * ((P * s) * (P * s)) ≤ 6 * a * ((P * s) * (P * s)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc 2 * (3 * a ^ 2 * (X * Y)) = 6 * a ^ 2 * (X * Y) := by ring
      _ ≤ 6 * a ^ 2 * ((P * s) * (P * s)) := h
      _ ≤ 6 * a * ((P * s) * (P * s)) := h'
      _ = a * (6 * P ^ 2 * s ^ 2) := by ring
  have hsum : a ^ 3 * mem_weight_subgroup_of_block_diagonal τ y v + (3 * a ^ 2 * mem_weight_subgroup_of_block_diagonal θ y v + 6 * a * X ^ 2) * T +
      2 * (((3 * a ^ 2 : ℝ) : ℂ) * complex_directional_term θ y v * conj (complex_directional_term τ y v)).re ≤
      a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) := by
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : a ^ 3 * mem_weight_subgroup_of_block_diagonal τ y v + (3 * a ^ 2 * mem_weight_subgroup_of_block_diagonal θ y v + 6 * a * X ^ 2) * T +
        2 * (((3 * a ^ 2 : ℝ) : ℂ) * complex_directional_term θ y v * conj (complex_directional_term τ y v)).re =
        a ^ 3 * mem_weight_subgroup_of_block_diagonal τ y v + 3 * a ^ 2 * mem_weight_subgroup_of_block_diagonal θ y v * T + 6 * a * X ^ 2 * T +
        2 * (((3 * a ^ 2 : ℝ) : ℂ) * complex_directional_term θ y v * conj (complex_directional_term τ y v)).re := by ring
    have h_le_3087 : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) = a * (P * s ^ 2) +
        a * (3 * P ^ 2 * s ^ 2) + a * (6 * P ^ 3 * s ^ 2) + a * (6 * P ^ 2 * s ^ 2) := by ring
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, h_le_3087]
    linarith [t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, twisted_real_part_cosine_bound]
  have hP2 : P ^ 2 ≤ P ^ 3 := by nlinarith
  have hP1 : P ≤ P ^ 3 := by nlinarith
  have hfin : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ 16 * P ^ 3 * a * exists_bounded_radical_certificate v := by
    have h1 : P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2 ≤ 16 * P ^ 3 := by linarith
    have h2 : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ a * s ^ 2 * (16 * P ^ 3) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : a * s ^ 2 * (16 * P ^ 3) ≤ a * exists_bounded_radical_certificate v * (16 * P ^ 3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN h_ne_zero_1249) (by positivity)
    calc a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ a * s ^ 2 * (16 * P ^ 3) := h2
      _ ≤ a * exists_bounded_radical_certificate v * (16 * P ^ 3) := h3
      _ = 16 * P ^ 3 * a * exists_bounded_radical_certificate v := by ring
  have : a ^ 3 * mem_weight_subgroup_of_block_diagonal τ y v + (3 * a ^ 2 * mem_weight_subgroup_of_block_diagonal θ y v + 6 * a * X ^ 2) * T +
      2 * (((3 * a ^ 2 : ℝ) : ℂ) * complex_directional_term θ y v * conj (complex_directional_term τ y v)).re ≤ 16 * P ^ 3 * a * exists_bounded_radical_certificate v :=
    hsum.trans hfin
  exact this

theorem prime_specialization_of_uniformizer : auxiliary_comparison_condition := by
  intro exists_map_of_projective_relations finite_set_weight_2 n B Q τ hB hQ h_loc_7348 hτ hpos
  obtain ⟨G, h_ne_zero_319, hG, h_loc_4582, hco_100, h_le_2615, hκs, h_loc_21299, h_arg_6368, h_arg_9694⟩ := finite_set_weight_2 n B Q hB hQ h_loc_7348
  have h_loc_490 : IsOpen B := hB.1
  obtain ⟨δ, hδ, h_loc_22406⟩ := hco_100.exists_cthickening_subset_open h_loc_490 h_le_2615
  obtain ⟨θ, hθs, h_le_2273, h_arg_1998, h_le_5931⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (Metric.isOpen_thickening (δ := δ / 2) (E := closure G)) isClosed_closure
    (Metric.self_subset_thickening (half_pos hδ) _)
  set W := Metric.thickening δ (closure G) with h_loc_14994
  have h_subset_118 : tsupport θ ⊆ W := by
    rw [tsupport, h_arg_1998]
    exact (Metric.closure_thickening_subset_cthickening _ _).trans
      (Metric.cthickening_subset_thickening' hδ (by linarith) _)
  have h_cont_42 : IsCompact (closure W) :=
    (hco_100.cthickening (r := δ)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening _ _)
  have h_loc_4403 : closure W ⊆ B := (Metric.closure_thickening_subset_cthickening _ _).trans h_loc_22406
  have h_subset : W ⊆ B := subset_closure.trans h_loc_4403
  have h_loc_8218 : G ⊆ W := subset_closure.trans (Metric.self_subset_thickening hδ _)
  have h_le_5700 : ∀ y, 0 ≤ θ y ∧ θ y ≤ 1 := fun y => h_le_2273 ⟨y, rfl⟩
  have h_loc_7608 : ∀ y, y ∉ B → θ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy (h_subset (h_subset_118 h)))
  set τ' : Space_1 n → ℝ := fun z => θ z ^ 3 * τ z with h_arg_1740
  have h_subset_51 : tsupport τ' ⊆ W := by
    refine (tsupport_mul_subset_left).trans (Set.Subset.trans ?_ h_subset_118)
    refine closure_mono fun x hx => ?_
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    simp [h0]
  have h_loc_24962 : ContDiff ℝ ∞ τ' := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ B
    · exact (hθs.contDiffAt.pow 3).mul (hτ.contDiffAt (h_loc_490.mem_nhds hy))
    · have hy' : y ∉ tsupport τ' := fun h => hy (h_subset (h_subset_51 h))
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy')
  have h_le_904 : ∀ y, 0 ≤ τ' y := by
    intro y
    by_cases hy : y ∈ B
    · exact mul_nonneg (pow_nonneg (h_le_5700 y).1 3) (hpos y hy).le
    · simp [τ', h_loc_7608 y hy]
  have h_loc_10752 : preserves_valuation_coloring W τ' :=
    ⟨h_loc_24962, h_cont_42.of_isClosed_subset (isClosed_tsupport _) (h_subset_51.trans subset_closure),
      h_subset_51, h_le_904⟩
  have h_loc_5482 : EqOn τ' τ G := by
    intro y hy
    have : θ y = 1 := (h_le_5931 y).mp (subset_closure hy)
    simp [τ', this]
  have h_loc_8640 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have h_loc_21247 : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  obtain ⟨C1, integral_finset⟩ := h_cont_42.exists_bound_of_continuousOn
    ((hτ.continuousOn_fderiv_of_isOpen h_loc_490 h_loc_8640).mono h_loc_4403)
  obtain ⟨card_common_zeros_le_of_not_dvd, finite_group_eq⟩ := h_cont_42.exists_bound_of_continuousOn
    (((hτ.fderiv_of_isOpen h_loc_490 h_loc_21247).continuousOn_fderiv_of_isOpen h_loc_490 le_rfl).mono h_loc_4403)
  obtain ⟨vanishing_of_many_curve_points_2, matrix_geometry_identity⟩ := h_cont_42.exists_bound_of_continuousOn (hτ.continuousOn.mono h_loc_4403)
  obtain ⟨exists_small_kernel_vector_3, submodule_geometry_eq⟩ := h_cont_42.exists_bound_of_continuousOn
    (hθs.continuous_fderiv (by simp)).continuousOn
  obtain ⟨curve_point_bound_3, submodule_geometry⟩ := h_cont_42.exists_bound_of_continuousOn
    ((hθs.fderiv_right h_loc_21247).continuous_fderiv (by simp)).continuousOn
  obtain ⟨degree_bound_of_mem_box_1, h_le_2747⟩ := h_cont_42.exists_bound_of_continuousOn
    ((hτ.continuousOn.mono h_loc_4403).inv₀ fun y hy => (hpos y (h_loc_4403 hy)).ne')
  set P : ℝ := |C1| + |card_common_zeros_le_of_not_dvd| + |vanishing_of_many_curve_points_2| + |exists_small_kernel_vector_3| + |curve_point_bound_3| + 1 with h_loc_20177
  have hPs := abs_nonneg C1; have := abs_nonneg card_common_zeros_le_of_not_dvd; have := abs_nonneg vanishing_of_many_curve_points_2
  have := abs_nonneg exists_small_kernel_vector_3; have := abs_nonneg curve_point_bound_3
  have hP1 : 1 ≤ P := by linarith
  clear_value P
  set D : ℝ := |degree_bound_of_mem_box_1| + 1 with h_arg_1973
  have hD : 0 < D := by positivity
  clear_value D
  have h_loc_6168 : ∀ y ∈ closure W, D⁻¹ ≤ τ y := by
    intro y hy
    have abv_100 := h_le_2747 y hy
    have h_loc_18247 := hpos y (h_loc_4403 hy)
    rw [Pi.inv_apply, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h_loc_18247)] at abv_100
    exact (inv_le_comm₀ h_loc_18247 hD).mp (abv_100.trans (by linarith [le_abs_self degree_bound_of_mem_box_1]))
  refine ⟨G, W, τ', hG, Metric.isOpen_thickening, h_loc_4582, h_loc_8218, h_cont_42, h_loc_4403, h_loc_10752, h_loc_5482, ?_⟩
  intro ε hε
  set M : ℝ := 16 * P ^ 3 with h_arg_5284
  have hM : 0 < M := by positivity
  clear_value M
  set K : ℝ := M ^ 3 / (D⁻¹ * ε ^ 2) + |Real.log ε| with h_loc_10744
  have hK0 : 0 ≤ K := by positivity
  have h_le_8329 : |Real.log ε| ≤ K := by
    have : 0 ≤ M ^ 3 / (D⁻¹ * ε ^ 2) := by positivity
    linarith
  have hKM : M ^ 3 / (D⁻¹ * ε ^ 2) ≤ K := by
    have := abs_nonneg (Real.log ε)
    linarith
  clear_value K
  have h_mem_1841 : ∀ y ∈ B, ContDiffAt ℝ 2 h_ne_zero_319 y := fun y hy =>
    (hκs.contDiffAt (h_loc_490.mem_nhds hy)).of_le (by simp)
  have h_mem_69 : ∀ y ∈ B, ∀ v, mem_weight_subgroup_of_block_diagonal (fun z => K * h_ne_zero_319 z) y v = K * mem_weight_subgroup_of_block_diagonal h_ne_zero_319 y v := fun y hy v =>
    (exists_map_of_projective_relations.second.second_derivative_rule n h_ne_zero_319 h_ne_zero_319 K y v (h_mem_1841 y hy) (h_mem_1841 y hy)).2.2.1
  refine ⟨fun z => K * h_ne_zero_319 z, contDiffOn_const.mul hκs, fun y hy => by simp [h_loc_21299 y hy],
    fun y hy => ⟨mul_nonneg hK0 (h_arg_6368 y hy).1, fun v => ?_⟩, fun y hy => ⟨?_, fun v => ?_⟩⟩
  · rw [h_mem_69 y hy v]; exact mul_nonneg hK0 ((h_arg_6368 y hy).2 v)
  · have h_mem_824 : y ∈ B \ G := ⟨h_subset hy.1, hy.2⟩
    have h1 := (h_arg_9694 y h_mem_824).1
    have : -(K * h_ne_zero_319 y) ≤ Real.log ε := by
      have : K * 1 ≤ K * h_ne_zero_319 y := mul_le_mul_of_nonneg_left h1 hK0
      have : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
      linarith
    calc Real.exp (-(K * h_ne_zero_319 y)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr this
      _ = ε := Real.exp_log hε
  · have h_mem_824 : y ∈ B := h_subset hy.1
    have h_loc_1835 : y ∈ closure W := subset_closure hy.1
    have h_cont_15 : ContDiffAt ℝ 2 θ y := hθs.contDiffAt.of_le (by simp)
    have h_loc_7416 : ContDiffAt ℝ 2 τ y :=
      (hτ.contDiffAt (h_loc_490.mem_nhds h_mem_824)).of_le (by simp)
    have hT := matrix_geometry_identity y h_loc_1835
    rw [Real.norm_eq_abs] at hT
    have hbound := logarithmic_weight_bound exists_map_of_projective_relations θ τ y v P h_cont_15 h_loc_7416 (h_le_5700 y).1 (h_le_5700 y).2 hP1
      (hpos y h_mem_824).le (by linarith [le_abs_self (τ y), le_abs_self vanishing_of_many_curve_points_2])
      (by linarith [submodule_geometry_eq y h_loc_1835, le_abs_self exists_small_kernel_vector_3]) (by linarith [submodule_geometry y h_loc_1835, le_abs_self curve_point_bound_3])
      (by linarith [integral_finset y h_loc_1835, le_abs_self C1]) (by linarith [finite_group_eq y h_loc_1835, le_abs_self card_common_zeros_le_of_not_dvd])
    have hN : 0 ≤ exists_bounded_radical_certificate v := le_trans (sq_nonneg _) (exists_map_of_projective_relations.first.bound n θ y v v).2.2.1
    have aev_102 := scalar_of_frame_preserved (u := θ y) (K := K) hM (inv_pos.mpr hD) hε (h_le_5700 y).1
      hKM
    have hlv := (h_arg_9694 y ⟨h_mem_824, hy.2⟩).2 v
    rw [h_mem_69 y h_mem_824 v]
    have e1 : D⁻¹ * K * θ y ^ 3 * exists_bounded_radical_certificate v ≤ τ' y * (K * mem_weight_subgroup_of_block_diagonal h_ne_zero_319 y v) := by
      have h := mul_le_mul (h_loc_6168 y h_loc_1835) hlv hN (hpos y h_mem_824).le
      have h' := mul_le_mul_of_nonneg_left h (mul_nonneg hK0 (pow_nonneg (h_le_5700 y).1 3))
      simp only [τ']
      nlinarith [h']
    have e2 := mul_le_mul_of_nonneg_right aev_102 hN
    have : mem_weight_subgroup_of_block_diagonal τ' y v ≤ M * θ y * exists_bounded_radical_certificate v := by
      simpa [h_arg_5284] using hbound
    nlinarith [e1, e2, this]

end complex_log_identity

theorem complex_log_identity : auxiliary_comparison_condition := complex_log_identity.prime_specialization_of_uniformizer

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
