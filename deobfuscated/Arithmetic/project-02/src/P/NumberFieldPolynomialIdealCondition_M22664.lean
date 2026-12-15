import P.IsDedekindOrder_M64888
import P.LinearDifferentialOperatorIdentity_M18947

noncomputable section

namespace w_arith.EffectiveForm_1

open ValuedFieldExtensions_5 ValuedFieldExtensions_5.valued_extension_condition
open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val
open scoped NNReal Classical

theorem number_field_polynomial_ideal_condition : dedekind_arithmetic_condition_27 := by
  intro pl local_congruence_of_intertwining ⟨c₁, t₁, hc₁⟩ ⟨c₂, t₂, hc₂⟩
  refine ⟨fun p => c₂ (p.1, p.2.2) * (∑ s ∈ Finset.range (p.2.1 + 1), c₁ (p.1, s) + 1), .bounded_sum_absolute_value_mul (by fun_prop)
    ((FiniteNaturalSets.logarithmic_size_estimate (f := fun q : (ℕ × ℕ × ℕ) × ℕ => c₁ (q.1.1, q.2)) (by fun_prop) (by fun_prop)).bounded_sum_absolute_value_add
      (.const _)), fun d N₀ J => ?_⟩
  obtain ⟨A, eA, hA, hce⟩ := hc₂ d J
  choose Cb assemble_modular_levels h_loc_3918 h_loc_9509 using fun s => hc₁ d s
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s := Finset.sum_nonneg fun s _ => h_loc_3918 s
  refine ⟨A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1), by simp only [eA, assemble_modular_levels], by positivity, ?_⟩
  clear eA assemble_modular_levels hc₁ hc₂
  intro F K _ _ _ _ _ _ n C hd P X s r g n₀ n₁ b u η B e R hex_100 hmo hgen hg h₀ h₁ hodd log_height_rat_cast_le_1 h_le_8740 hR
  obtain ⟨S₀, h_loc_5334, h_loc_23147⟩ := h_loc_9509 s F hd b hex_100.points
  have hν : ∀ l, ∃ κ : exponent_vector_bound g J, R l < 2 * g - 2 → wronskian_product_bound_condition C X g l κ.ν κ.m ∧ κ.weighted_product_le_of_bounds ≤ R l := fun l =>
    (hR l).elim (fun h => ⟨0, fun h' => (h'.not_ge h).elim⟩) fun ⟨κ, h⟩ => ⟨κ, fun _ => h⟩
  choose ν hν using hν
  obtain ⟨c, q, ⟨hq, hq', hc⟩, h_loc_16015⟩ := hce F K n C hd P X s r N₀ g n₀ n₁ b u η B e
    (S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) ν hex_100 hmo hgen hg h₀ h₁ hodd log_height_rat_cast_le_1 h_le_8740
    fun l hl => ⟨(Finset.mem_filter.1 hl).2.2, (hν l (Finset.mem_filter.1 hl).2.1).1⟩
  have hh : A * (B + ∑ l ∈ S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1, sum_sq_norm_inner_matrix_mul_vec_eq l + algebraic_dependence_over_tower F + 1) ≤
      A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1) * (B + ht b + algebraic_dependence_over_tower F + 1) := by
    have analytic_polynomial_condition_of_special_linear : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
    have hL := (pl.plain F).2.2.2.1
    have hB : 0 ≤ B := by obtain ⟨κ, _, h, _⟩ := h_le_8740; simpa using h ∅
    have mixed_anticommutator_eq_scaled_delta : Cb s ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s :=
      Finset.single_le_sum (fun s _ => h_loc_3918 s) (Finset.mem_range.2 (by have := hex_100.le; omega))
    have y2 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
      (fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) S₀) fun l _ _ => (P.coordinate_bound_pos_and_attained l).le).trans h_loc_5334
    have h_le_4472 : Cb s * (ht b + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), Cb s) * (B + ht b + algebraic_dependence_over_tower F + 1) :=
      mul_le_mul mixed_anticommutator_eq_scaled_delta (by linarith) (by positivity) hS
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hA
  refine ⟨c, q, ⟨hq, hq'.trans hh, fun k w hw => ⟨(hc k w hw).1, fun i => ((hc k w hw).2 i).trans hh⟩⟩, ?_⟩
  clear hh hc hq' hce h_loc_9509
  intro v l t wed_100 ht e
  have ha : UniformSectionFrameBounds v l := ⟨wed_100, t, ht, e⟩
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  obtain ⟨-, p1, p2⟩ := local_congruence_of_intertwining.pole v s r b u
  obtain ⟨p2, projection_eq_of_bracket_eq_zero⟩ := p2 wed_100 _ (P.prime l).ne_zero (hmo.fin v wed_100 _ (P.prime l) (ha.lt_one_of_frame_bound (P.lt l)))
  have hn := P.coordinate_bound_pos_and_attained l
  have hr := P.finite_place_parameter_nonneg l
  have lie_103 : 0 < l (N₀.factorial : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
  have hN1 : l (N₀.factorial : F) ≤ 1 := (ha.finite_place_le_one_of_mem _).1 (by simpa using nat_cast_le_one_of_nonarchimedean_1 wed_100 N₀.factorial)
  have hN := Real.log_nonpos lie_103.le hN1
  have hlo_118 : 0 ≤ R l * sum_sq_norm_inner_matrix_mul_vec_eq l := mul_nonneg ((hR l).elim hχ.trans fun ⟨κ, _, h⟩ => le_trans (add_nonneg
    (mul_nonneg hχ (sub_nonneg.2 κ.alpha_le_one)) (mul_nonneg zero_le_three κ.z_nonneg)) h) hn.le
  have e1 : v (up (P.π l / P.p l)) = Real.exp (t * P.exists_integral_tuple_nonvanishing l) := by
    rw [e, FinitePlaceParameters.exists_integral_tuple_nonvanishing, Real.rpow_def_of_pos (by rw [map_div₀]; exact div_pos (P.localized_indicator_weight_sub_eq l) (P.finite_place_prime_pos l)), mul_comm]
  have all : coordinate_pow_mem_of_homogeneous_system v b u 1 ≤ t * (P.exists_integral_tuple_nonvanishing l + sum_sq_norm_inner_matrix_mul_vec_eq l) := by
    refine p1 _ (by positivity) fun a π => ?_
    have e2 : v (P.p l) = Real.exp (-(t * (P.exists_integral_tuple_nonvanishing l + sum_sq_norm_inner_matrix_mul_vec_eq l))) := by
      have := e (P.p l)
      rw [Real.rpow_def_of_pos (P.finite_place_prime_pos l), up, map_natCast (algebraMap F base_field)] at this
      rw [this, P.bounded_interpolation_coordinate_bound]; congr 1; ring
    have := projection_eq_of_bracket_eq_zero a π
    rw [map_mul, e2, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at this
    exact this
  have all' := mul_le_mul_of_nonneg_left (p2.trans all) hχ
  have map_zeta_ratio_inv_action := mul_nonneg ht.le (mul_nonneg hχ (neg_nonneg.2 hN))
  have determinant_product_equations_of_fintype := mul_nonneg ht.le hlo_118
  by_cases c1 : R l < 2 * g - 2
  swap
  · have := not_lt.1 c1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hn.le) ht.le
    exact .inl (by nlinarith)
  by_cases c2 : l (N₀.factorial : F) = 1
  swap
  · have h1 := Real.log_le_log lie_103 (P.top l _ (hN1.lt_of_ne c2))
    rw [P.size, Real.log_exp] at h1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hχ) ht.le
    exact .inl (by nlinarith)
  by_cases curve_point_vanishing_of_fiber_hypotheses : l ∈ S₀
  swap
  · have h1 := h_loc_23147 l curve_point_vanishing_of_fiber_hypotheses v ha
    have h2 := local_congruence_of_intertwining.unit F P s r b u η v l hex_100.points hmo ha h1
    have h3 : coordinate_pow_mem_of_homogeneous_system v b u r ≤ t * P.exists_integral_tuple_nonvanishing l := p2.trans (p1 _ (by positivity) fun a π => by
      by_cases hπ : π.1 = π.2
      · simp [arithmetic_function_family_of_intertwining, hπ, (Real.exp_pos _).le]
      · rw [arithmetic_function_family_of_intertwining, map_div₀, h1.2 _ _ hπ, div_one, ← e1, sub_eq_add_neg]
        exact (wed_100 _ _).trans (max_le (h2 a _) (by rw [v.map_neg]; exact h2 a _)))
    have := mul_le_mul_of_nonneg_left h3 hχ
    exact .inl (by nlinarith)
  obtain ⟨h1, h2⟩ := h_loc_16015 l (Finset.mem_filter.2 ⟨curve_point_vanishing_of_fiber_hypotheses, c1, c2⟩)
  obtain ⟨h3, h_loc_24669⟩ := h2 v ha ⟨0, by omega⟩
  rw [e1, Real.log_exp] at h3
  refine .inr ⟨ha.nat_cast_eq_prime_pow_mul_unit c2, _, ν l, _, by positivity, h3, h_loc_24669, ?_⟩
  have h4 : local_component_lifting v (up q) = t * sum_sq_norm_inner_matrix_mul_vec_eq l := by
    rw [local_component_lifting, e, h1, P.size, Real.log_rpow (Real.exp_pos _), Real.log_exp, mul_neg, neg_neg]
    exact max_eq_right (by positivity)
  have h5 := mul_le_mul_of_nonneg_right (hν l c1).2 (mul_pos ht hn).le
  have abv_100 := mul_nonneg (sub_nonneg.2 (ν l).alpha_le_one) (mul_pos ht hn).le
  have h7 := mul_le_mul_of_nonneg_left p2 hχ
  have h_loc_9582 : max (t * P.exists_integral_tuple_nonvanishing l) (coordinate_pow_mem_of_homogeneous_system v b u 1 - (ν l).α * (t * sum_sq_norm_inner_matrix_mul_vec_eq l)) ≤ t * P.exists_integral_tuple_nonvanishing l + (1 - (ν l).α) * (t * sum_sq_norm_inner_matrix_mul_vec_eq l) :=
    max_le (by linarith) (by linarith)
  have h_loc_102 := mul_le_mul_of_nonneg_left h_loc_9582 hχ
  rw [exponent_vector_bound.weighted_product_le_of_bounds] at h5
  rw [h4]
  linarith

end w_arith.EffectiveForm_1
