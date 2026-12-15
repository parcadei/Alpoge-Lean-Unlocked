module
public import P.SelectedPolynomialValues_M28522
public import P.ComputablePolynomialPartPow_M48687

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

private theorem cast_mul_le_of_le_1 {b a : ℕ} {X k : ℝ} (hb : b ≤ a) (hX : 0 ≤ X)
    (hk : (a : ℝ) * X ≤ k) : (b : ℝ) * X ≤ k :=
  le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hX) hk

theorem polynomial_extension_bound_spec {A R : ℕ → ℕ → ℕ → ℕ} {extension_set_of_finset : ℕ → ℕ} (hS : linear_independence_bound_spec A)
    (hR : abc_bound_condition_2 R) (hL : nontorsion_height_lower_bound_spec extension_set_of_finset) (hP : polynomial_condition_over_number_fields_3) (hSub : selected_values_exponent_criterion)
    (hH : polynomial_height_term_estimates) (hC : weighted_height_error_criterion) : quaternary_bound_condition (polynomial_extension_bound_2 A R extension_set_of_finset) := by
  intro n e d t hn K _ _ hd α P hnd exists_weighted_homogeneous_monic_relation k hk w i hi
  obtain ⟨h_ne_zero_861, hAD⟩ := linear_independence_condition_holds_2.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [field_tuple_height] at hAD; linarith
  have h_le_506 : 0 ≤ abc_polynomial_bound e α P := by
    simp only [abc_polynomial_bound]; exact add_nonneg h_ne_zero_861 (Finset.sum_nonneg fun l _ => (linear_independence_condition_holds_2.1 K _ _).1)
  set X : ℝ := 1 + abc_polynomial_bound e α P + Real.log |(discr K : ℝ)| with hX
  have hX1 : 1 ≤ X := by linarith
  have exists_normalized_moment_derivative : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have h_loc_23653 : ((polynomial_degree_bound_9 R n e d : ℝ) + 1) * X ≤ k := by
    have h := cast_mul_le_of_le_1 (b := polynomial_degree_bound_9 R n e d + 1) (by simp only [polynomial_extension_bound_2]; omega) (by linarith) hk
    push_cast at h; exact h
  obtain ⟨m, ι, hinj, h_loc_25131, hsupp, hsum, hy0, hu0, h_loc_21909⟩ := hSub R hR K n e d hd α P hnd exists_weighted_homogeneous_monic_relation k h_loc_23653 ⟨i, hi⟩
  obtain ⟨analytic_at_of_local_condition, rfl⟩ := hsupp i hi
  obtain ⟨h_loc_20700, hhy, h_loc_646, ⟨T, hT, h_loc_17465⟩, h_le_5674, -, h_loc_1940, h_loc_16937⟩ :=
    hH extension_set_of_finset hL K n e d hd hn α P hnd exists_weighted_homogeneous_monic_relation k m ι hinj h_loc_25131
  set y := selected_polynomial_values α P ι k with hy
  set E := polynomial_height_term e α P k with hE
  have hm1 : 1 ≤ m := analytic_at_of_local_condition.pos
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective ι hinj
  have ha0 : 0 ≤ affineHeight_1 α := by
    by_contra h; push_neg at h; nlinarith [show (0 : ℝ) ≤ extension_set_of_finset d from Nat.cast_nonneg _]
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h_loc_9143 : number_field_polynomial_complexity_bound (polynomial_complexity_bound_from_ternary_map A n d t) (extension_set_of_finset d) n e d t ≤ polynomial_extension_bound_2 A R extension_set_of_finset n e d t := by
    simp only [polynomial_extension_bound_2]; omega
  have h_loc_4519 : (d : ℝ) * E ≤ 1 / ((t : ℝ) + 1) * k * affineHeight_1 α := by
    have h := (hC _ _ (extension_set_of_finset d) n e d t 1 k X E 0 (affineHeight_1 α) 0 0 h_loc_9143 hk exists_normalized_moment_derivative le_rfl (by omega) hX1 h_loc_1940 le_rfl
      (by linarith) h_loc_20700 (by push_cast; nlinarith) (fun h => absurd h (by norm_num))
      (mul_nonneg (by positivity) (by linarith))).2
    simp only [mul_zero, zero_div, add_zero] at h; exact h
  rw [hsum]
  have hu : 0 < w (∑ l, y l) := InfinitePlace.pos_iff.mpr hu0
  have uniform_points_of_field_descent : 0 < w (y analytic_at_of_local_condition) := InfinitePlace.pos_iff.mpr (hy0 analytic_at_of_local_condition)
  have h_loc_6076 : w (y analytic_at_of_local_condition) ≤ infiniteNorm_1 w y := le_ciSup (f := fun j => w (y j)) (Set.finite_range _).bddAbove analytic_at_of_local_condition
  have h_le_1119 : 0 < infiniteNorm_1 w y := lt_of_lt_of_le uniform_points_of_field_descent h_loc_6076
  set Λ := Real.log (infiniteNorm_1 w y / w (∑ l, y l)) with hΛ
  have hfin : (d : ℝ) * E + Λ ≤ 1 / ((t : ℝ) + 1) * k * affineHeight_1 α := by
    rcases le_or_gt Λ 0 with h_le_3902 | h_le_3902
    · linarith
    have par_101 : 2 ≤ m := by
      by_contra hm
      obtain rfl : m = 1 := by omega
      have h1 : infiniteNorm_1 w y = w (∑ l, y l) := by
        simp only [infiniteNorm_1, Fin.sum_univ_one]; exact ciSup_unique
      rw [hΛ, h1, div_self (ne_of_gt hu), Real.log_one] at h_le_3902
      exact lt_irrefl _ h_le_3902
    set x : Fin (m + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
    have hxs : (fun j : Fin m => x j.succ) = y := funext fun j => by simp [hx]
    have hx0 : ∑ j, x j = 0 := by simp [hx, Fin.sum_cons]
    have h_loc_22623 := hC _ _ (extension_set_of_finset d) n e d t m k X E 0 (affineHeight_1 α) (affineHeight_1 y) (Real.log (finite_place_finset_weight T)) h_loc_9143 hk exists_normalized_moment_derivative hm1 hmn
      hX1 h_loc_1940 le_rfl (by linarith) h_loc_20700 hhy h_loc_646 (by linarith)
    have hAs : (A m d (4 * d * (t + 1)) : ℝ) * log_height_linear_family (successor_vector_family (K := K) m) <
        affineHeight_1 (fun j : Fin m => x j.succ) := by
      rw [hxs, fueter_polya_condition_holds_1 K m]
      have hle : A m d (4 * d * (t + 1)) ≤ polynomial_complexity_bound_from_ternary_map A n d t :=
        Finset.le_sup (f := fun m => A m d (4 * d * (t + 1))) (Finset.mem_range.mpr (by omega))
      have hle' : (A m d (4 * d * (t + 1)) : ℝ) ≤ polynomial_complexity_bound_from_ternary_map A n d t := by exact_mod_cast hle
      calc (A m d (4 * d * (t + 1)) : ℝ) * (1 + Real.log |(discr K : ℝ)|)
          ≤ (polynomial_complexity_bound_from_ternary_map A n d t : ℝ) * X := mul_le_mul hle' (by linarith) (by linarith) (Nat.cast_nonneg _)
        _ < affineHeight_1 y := h_loc_22623.1 par_101
    obtain ⟨h_loc_6440, arithmetic_parameter_bound_3, h_le_5518, h_exists_126⟩ := hP K m par_101 y hy0 hu0 T hT w
    have hs1 := hS m d (4 * d * (t + 1)) par_101 K hd x hx0 h_loc_21909 hAs T h_loc_6440 arithmetic_parameter_bound_3 h_le_5518
    rw [hxs] at hs1
    have h_loc_1026 : (Module.finrank ℚ K : ℝ) = d := by rw [hd]
    rw [h_loc_1026] at h_exists_126 hs1
    have has_matrix_derivative_at_ratio : (0 : ℝ) < d := by exact_mod_cast exists_normalized_moment_derivative
    have h_le_3240 : (d : ℝ) ≠ 0 := has_matrix_derivative_at_ratio.ne'
    set q : ℝ := ((4 * d * (t + 1) : ℕ) : ℝ) + 1 with hq
    have tan_101 : q ≠ 0 := by rw [hq]; positivity
    have h1 : (w.mult : ℝ) / d * Λ ≤ affineHeight_1 y / q + (m.choose 2 : ℝ) * (Real.log (finite_place_finset_weight T) / d) := by
      have e1 : ((m : ℝ) + 1 / q) * affineHeight_1 y = m * affineHeight_1 y + affineHeight_1 y / q := by ring
      linarith
    have h2 : (w.mult : ℝ) * Λ ≤ d * affineHeight_1 y / q + (m.choose 2 : ℝ) * Real.log (finite_place_finset_weight T) := by
      have h3 := mul_le_mul_of_nonneg_left h1 has_matrix_derivative_at_ratio.le
      have e2 : (d : ℝ) * ((w.mult : ℝ) / d * Λ) = w.mult * Λ := by field_simp
      have spe_100 : (d : ℝ) * (affineHeight_1 y / q + (m.choose 2 : ℝ) * (Real.log (finite_place_finset_weight T) / d)) =
          d * affineHeight_1 y / q + (m.choose 2 : ℝ) * Real.log (finite_place_finset_weight T) := by field_simp
      linarith
    have h4 : Λ ≤ (w.mult : ℝ) * Λ := le_mul_of_one_le_left h_le_3902.le InfinitePlace.one_le_mult
    linarith [h_loc_22623.2]
  have key : w (α (ι analytic_at_of_local_condition)) ^ k * Real.exp (-(d * E)) ≤ infiniteNorm_1 w y := by
    have h1 : w (y analytic_at_of_local_condition) = w ((P (ι analytic_at_of_local_condition)).eval (k : K)) * w (α (ι analytic_at_of_local_condition)) ^ k := by
      simp only [hy, selected_polynomial_values, map_mul, map_pow]
    calc w (α (ι analytic_at_of_local_condition)) ^ k * Real.exp (-(d * E)) ≤ w (α (ι analytic_at_of_local_condition)) ^ k * w ((P (ι analytic_at_of_local_condition)).eval (k : K)) :=
          mul_le_mul_of_nonneg_left (h_le_5674 w analytic_at_of_local_condition) (pow_nonneg (apply_nonneg _ _) _)
      _ = w (y analytic_at_of_local_condition) := by rw [h1]; ring
      _ ≤ infiniteNorm_1 w y := h_loc_6076
  have hwu : w (∑ l, y l) = infiniteNorm_1 w y * Real.exp (-Λ) := by
    rw [Real.exp_neg, hΛ, Real.exp_log (div_pos h_le_1119 hu)]; field_simp
  rw [hwu]
  calc w (α (ι analytic_at_of_local_condition)) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * affineHeight_1 α)
      ≤ w (α (ι analytic_at_of_local_condition)) ^ k * Real.exp (-(d * E)) * Real.exp (-Λ) := by
        rw [mul_assoc (w (α (ι analytic_at_of_local_condition)) ^ k), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg (apply_nonneg _ _) _)
    _ ≤ infiniteNorm_1 w y * Real.exp (-Λ) := mul_le_mul_of_nonneg_right key (Real.exp_pos _).le


open Classical in
theorem intermediate_bound_of_log_bound {A R : ℕ → ℕ → ℕ → ℕ} {extension_set_of_finset : ℕ → ℕ} (hS : linear_independence_bound_spec A)
    (hR : abc_bound_condition_2 R) (hL : nontorsion_height_lower_bound_spec extension_set_of_finset) (hP : number_field_root_condition_2) (hSub : selected_values_exponent_criterion)
    (hH : polynomial_height_term_estimates) (hC : weighted_height_error_criterion) : abc_relative_threshold_bound_1 (polynomial_extension_bound_2 A R extension_set_of_finset) := by
  intro n e d t hn K _ _ hd α P hnd exists_weighted_homogeneous_monic_relation v k hk i hi
  obtain ⟨h_ne_zero_861, hAD⟩ := linear_independence_condition_holds_2.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [field_tuple_height] at hAD; linarith
  have h_le_506 : 0 ≤ abc_polynomial_bound e α P := by
    simp only [abc_polynomial_bound]; exact add_nonneg h_ne_zero_861 (Finset.sum_nonneg fun l _ => (linear_independence_condition_holds_2.1 K _ _).1)
  set Y : ℝ := Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) with h_le_8416
  have h_mem_1528 : 0 ≤ Y := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h => v.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  set X : ℝ := 1 + abc_polynomial_bound e α P + Real.log |(discr K : ℝ)| + Y with hX
  have hX1 : 1 ≤ X := by linarith
  have exists_normalized_moment_derivative : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have h_loc_23653 : ((polynomial_degree_bound_9 R n e d : ℝ) + 1) * (1 + abc_polynomial_bound e α P + Real.log |(discr K : ℝ)|) ≤ k := by
    have h := cast_mul_le_of_le_1 (b := polynomial_degree_bound_9 R n e d + 1) (by simp only [polynomial_extension_bound_2]; omega) (by linarith) hk
    push_cast at h
    have h' : ((polynomial_degree_bound_9 R n e d : ℝ) + 1) * (1 + abc_polynomial_bound e α P + Real.log |(discr K : ℝ)|) ≤
        ((polynomial_degree_bound_9 R n e d : ℝ) + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  obtain ⟨m, ι, hinj, h_loc_25131, hsupp, hsum, hy0, hu0, h_loc_21909⟩ := hSub R hR K n e d hd α P hnd exists_weighted_homogeneous_monic_relation k h_loc_23653 ⟨i, hi⟩
  obtain ⟨analytic_at_of_local_condition, rfl⟩ := hsupp i hi
  obtain ⟨h_loc_20700, hhy, h_loc_646, ⟨T, hT, h_loc_17465⟩, -, h_loc_24748, h_loc_1940, h_loc_16937⟩ :=
    hH extension_set_of_finset hL K n e d hd hn α P hnd exists_weighted_homogeneous_monic_relation k m ι hinj h_loc_25131
  set y := selected_polynomial_values α P ι k with hy
  set E := polynomial_height_term e α P k with hE
  have hm1 : 1 ≤ m := analytic_at_of_local_condition.pos
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective ι hinj
  have ha0 : 0 ≤ affineHeight_1 α := by
    by_contra h; push_neg at h; nlinarith [show (0 : ℝ) ≤ extension_set_of_finset d from Nat.cast_nonneg _]
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have h_le_6658 : E ≤ (1 + e) * X + e * Real.log ((k : ℝ) + 1) := by
    have : (1 + (e : ℝ)) * X = (1 + e) * (1 + abc_polynomial_bound e α P + Real.log |(discr K : ℝ)|) + (1 + e) * Y := by
      rw [hX]; ring
    nlinarith [mul_nonneg he0 h_mem_1528]
  have h_loc_17103 : E + Y ≤ (1 + e) * X + e * Real.log ((k : ℝ) + 1) := by
    have : (1 + (e : ℝ)) * X = (1 + e) * (1 + abc_polynomial_bound e α P + Real.log |(discr K : ℝ)|) + Y + e * Y := by
      rw [hX]; ring
    nlinarith [mul_nonneg he0 h_mem_1528]
  have h_loc_9143 : number_field_polynomial_complexity_bound (polynomial_complexity_bound_from_ternary_map A n d t) (extension_set_of_finset d) n e d t ≤ polynomial_extension_bound_2 A R extension_set_of_finset n e d t := by
    simp only [polynomial_extension_bound_2]; omega
  have h_loc_4519 : (d : ℝ) * E ≤ 1 / ((t : ℝ) + 1) * k * affineHeight_1 α := by
    have h := (hC _ _ (extension_set_of_finset d) n e d t 1 k X E 0 (affineHeight_1 α) 0 0 h_loc_9143 hk exists_normalized_moment_derivative le_rfl (by omega) hX1 h_loc_1940 le_rfl
      (by linarith) h_loc_20700 (by push_cast; nlinarith) (fun h => absurd h (by norm_num))
      (mul_nonneg (by positivity) (by linarith))).2
    simp only [mul_zero, zero_div, add_zero] at h; exact h
  rw [hsum]
  have hu : 0 < v (∑ l, y l) := FinitePlace.pos_iff.mpr hu0
  have uniform_points_of_field_descent : 0 < v (y analytic_at_of_local_condition) := FinitePlace.pos_iff.mpr (hy0 analytic_at_of_local_condition)
  have h_loc_6076 : v (y analytic_at_of_local_condition) ≤ finite_place_vector_value v y := le_ciSup (f := fun j => v (y j)) (Set.finite_range _).bddAbove analytic_at_of_local_condition
  have h_le_1119 : 0 < finite_place_vector_value v y := lt_of_lt_of_le uniform_points_of_field_descent h_loc_6076
  set Λ := Real.log (finite_place_vector_value v y / v (∑ l, y l)) with hΛ
  have hfin : (d : ℝ) * E + Λ ≤ 1 / ((t : ℝ) + 1) * k * affineHeight_1 α := by
    rcases le_or_gt Λ 0 with h_le_3902 | h_le_3902
    · linarith
    have par_101 : 2 ≤ m := by
      by_contra hm
      obtain rfl : m = 1 := by omega
      have h1 : finite_place_vector_value v y = v (∑ l, y l) := by
        simp only [finite_place_vector_value, Fin.sum_univ_one]; exact ciSup_unique
      rw [hΛ, h1, div_self (ne_of_gt hu), Real.log_one] at h_le_3902
      exact lt_irrefl _ h_le_3902
    set x : Fin (m + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
    have hxs : (fun j : Fin m => x j.succ) = y := funext fun j => by simp [hx]
    have hx0 : ∑ j, x j = 0 := by simp [hx, Fin.sum_cons]
    obtain ⟨h_loc_6440, arithmetic_parameter_bound_3, h_le_5518, h_exists_126, hnorm⟩ := hP K m par_101 y hy0 hu0 T hT v
    have has_matrix_derivative_at_ratio : (0 : ℝ) < d := by exact_mod_cast exists_normalized_moment_derivative
    have h_le_3240 : (d : ℝ) ≠ 0 := has_matrix_derivative_at_ratio.ne'
    have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h_loc_16465 : Y ≤ 4 * d * m * Y := by
      have h_loc_21462 : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
      have h_loc_10309 : (1 : ℝ) ≤ 4 * d * m := by
        calc (1 : ℝ) ≤ 4 * 1 * 1 := by norm_num
          _ ≤ 4 * d * m := by gcongr
      exact le_mul_of_one_le_left h_mem_1528 h_loc_10309
    have h_loc_22623 := hC _ _ (extension_set_of_finset d) n e d t m k X E Y (affineHeight_1 α) (affineHeight_1 y) (Real.log (finite_place_finset_weight (insert v T))) h_loc_9143 hk
      exists_normalized_moment_derivative hm1 hmn hX1 h_loc_1940 h_mem_1528 h_loc_17103 h_loc_20700 hhy h_loc_646 (by linarith)
    have hAs : (A m d (4 * d * (t + 1)) : ℝ) * log_height_linear_family (successor_vector_family (K := K) m) <
        affineHeight_1 (fun j : Fin m => x j.succ) := by
      rw [hxs, fueter_polya_condition_holds_1 K m]
      have hle : A m d (4 * d * (t + 1)) ≤ polynomial_complexity_bound_from_ternary_map A n d t :=
        Finset.le_sup (f := fun m => A m d (4 * d * (t + 1))) (Finset.mem_range.mpr (by omega))
      have hle' : (A m d (4 * d * (t + 1)) : ℝ) ≤ polynomial_complexity_bound_from_ternary_map A n d t := by exact_mod_cast hle
      calc (A m d (4 * d * (t + 1)) : ℝ) * (1 + Real.log |(discr K : ℝ)|)
          ≤ (polynomial_complexity_bound_from_ternary_map A n d t : ℝ) * X := mul_le_mul hle' (by linarith) (by linarith) (Nat.cast_nonneg _)
        _ < affineHeight_1 y := h_loc_22623.1 par_101
    have hs1 := hS m d (4 * d * (t + 1)) par_101 K hd x hx0 h_loc_21909 hAs _ h_loc_6440 arithmetic_parameter_bound_3 h_le_5518
    rw [hxs] at hs1
    have h_loc_1026 : (Module.finrank ℚ K : ℝ) = d := by rw [hd]
    rw [h_loc_1026] at h_exists_126 hs1
    set q : ℝ := ((4 * d * (t + 1) : ℕ) : ℝ) + 1 with hq
    have tan_101 : q ≠ 0 := by rw [hq]; positivity
    have h1 : Λ / d ≤ affineHeight_1 y / q + (m.choose 2 : ℝ) * (Real.log (finite_place_finset_weight (insert v T)) / d) := by
      have e1 : ((m : ℝ) + 1 / q) * affineHeight_1 y = m * affineHeight_1 y + affineHeight_1 y / q := by ring
      linarith
    have h2 : Λ ≤ d * affineHeight_1 y / q + (m.choose 2 : ℝ) * Real.log (finite_place_finset_weight (insert v T)) := by
      have h3 := mul_le_mul_of_nonneg_left h1 has_matrix_derivative_at_ratio.le
      have e2 : (d : ℝ) * (Λ / d) = Λ := by field_simp
      have spe_100 : (d : ℝ) * (affineHeight_1 y / q + (m.choose 2 : ℝ) * (Real.log (finite_place_finset_weight (insert v T)) / d)) =
          d * affineHeight_1 y / q + (m.choose 2 : ℝ) * Real.log (finite_place_finset_weight (insert v T)) := by field_simp
      linarith
    linarith [h_loc_22623.2]
  have key : v (α (ι analytic_at_of_local_condition)) ^ k * Real.exp (-(d * E)) ≤ finite_place_vector_value v y := by
    have h1 : v (y analytic_at_of_local_condition) = v ((P (ι analytic_at_of_local_condition)).eval (k : K)) * v (α (ι analytic_at_of_local_condition)) ^ k := by
      simp only [hy, selected_polynomial_values, map_mul, map_pow]
    calc v (α (ι analytic_at_of_local_condition)) ^ k * Real.exp (-(d * E)) ≤ v (α (ι analytic_at_of_local_condition)) ^ k * v ((P (ι analytic_at_of_local_condition)).eval (k : K)) :=
          mul_le_mul_of_nonneg_left (h_loc_24748 v analytic_at_of_local_condition) (pow_nonneg (apply_nonneg _ _) _)
      _ = v (y analytic_at_of_local_condition) := by rw [h1]; ring
      _ ≤ finite_place_vector_value v y := h_loc_6076
  have hvu : v (∑ l, y l) = finite_place_vector_value v y * Real.exp (-Λ) := by
    rw [Real.exp_neg, hΛ, Real.exp_log (div_pos h_le_1119 hu)]; field_simp
  rw [hvu]
  calc v (α (ι analytic_at_of_local_condition)) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * affineHeight_1 α)
      ≤ v (α (ι analytic_at_of_local_condition)) ^ k * Real.exp (-(d * E)) * Real.exp (-Λ) := by
        rw [mul_assoc (v (α (ι analytic_at_of_local_condition)) ^ k), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg (apply_nonneg _ _) _)
    _ ≤ finite_place_vector_value v y * Real.exp (-Λ) := mul_le_mul_of_nonneg_right key (Real.exp_pos _).le


theorem intermediate_field_bound_of_log {A : ℕ → ℕ → ℕ → ℕ} (hS : linear_independence_bound_spec A) (hP : polynomial_condition_over_number_fields_3)
    (hSub : selected_values_exponent_criterion) (hH : polynomial_height_term_estimates) (hC : weighted_height_error_criterion) : rational_abc_condition_1 :=
  fun n e d t hn => ⟨_, polynomial_extension_bound_spec hS (abc_bound_of_linear_independence_bound hS)
    degree_complexity_bound_spec hP hSub hH hC n e d t hn⟩

theorem auxiliary_field_bound_of_log {A : ℕ → ℕ → ℕ → ℕ} (hS : linear_independence_bound_spec A) (hP : number_field_root_condition_2)
    (hSub : selected_values_exponent_criterion) (hH : polynomial_height_term_estimates) (hC : weighted_height_error_criterion) : rational_abc_bound_7 :=
  fun n e d t hn => ⟨_, intermediate_bound_of_log_bound hS (abc_bound_of_linear_independence_bound hS)
    degree_complexity_bound_spec hP hSub hH hC n e d t hn⟩

private theorem computable_sup_range {σ : Type} [Primcodable σ] {F : σ × ℕ → ℕ} (hF : Computable F)
    {g : σ → ℕ} (hg : Computable g) :
    Computable fun a : σ => (Finset.range (g a + 1)).sup fun m => F (a, m) := by
  have exists_square_parameter_configuration : Computable fun x : σ × ℕ × ℕ => max (F (x.1, x.2.1)) x.2.2 :=
    Primrec.nat_max.to_comp.comp (hF.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (σ := ℕ) (Primrec.succ.to_comp.comp hg) (computable_const_nat 0) exists_square_parameter_configuration.to₂).of_eq fun a =>
    (sup_range_eq_rec (fun m => F (a, m)) (g a + 1)).symm

theorem ideal_bound_of_polynomial_bounds {A R : ℕ × ℕ × ℕ → ℕ} {extension_set_of_finset : ℕ → ℕ} (hA : Computable A) (hR : Computable R)
    (hc : Computable extension_set_of_finset) : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      polynomial_extension_bound_2 (fun n d t => A (n, d, t)) (fun n e d => R (n, e, d)) extension_set_of_finset p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hn : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have he : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have h_mem_2241 : Computable fun x : (ℕ × ℕ × ℕ × ℕ) × ℕ =>
      A (x.2, x.1.2.2.1, 4 * x.1.2.2.1 * (x.1.2.2.2 + 1)) :=
    hA.comp (Computable.snd.pair ((hd.comp Computable.fst).pair
      (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 4) (hd.comp Computable.fst)) (add_residue_representatives (ht.comp Computable.fst) (computable_const_nat 1)))))
  have hS : Computable fun p : ℕ × ℕ × ℕ × ℕ => polynomial_complexity_bound_from_ternary_map (fun n d t => A (n, d, t)) p.1 p.2.2.1 p.2.2.2 :=
    (computable_sup_range h_mem_2241 hn).of_eq fun p => rfl
  have hne_107 : Computable fun x : (ℕ × ℕ × ℕ × ℕ) × ℕ => R (x.2, x.1.2.1, x.1.2.2.1) :=
    hR.comp (Computable.snd.pair ((he.comp Computable.fst).pair (hd.comp Computable.fst)))
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ => polynomial_degree_bound_9 (fun n e d => R (n, e, d)) p.1 p.2.1 p.2.2.1 :=
    (computable_sup_range hne_107 hn).of_eq fun p => rfl
  have hc' : Computable fun p : ℕ × ℕ × ℕ × ℕ => extension_set_of_finset p.2.2.1 := hc.comp hd
  have abv_100 : Computable fun p : ℕ × ℕ × ℕ × ℕ => 6 * extension_set_of_finset p.2.2.1 * (p.2.2.2 + 1) * p.2.2.1 * p.1 ^ 3 :=
    coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 6) hc') (add_residue_representatives ht (computable_const_nat 1))) hd) (cartier_operator_pow_sub_pow hn (computable_const_nat 3))
  have hB1 := coeff_mul_sub_extremes_mem abv_100 (add_residue_representatives (computable_const_nat 1) he)
  have submodule_independence := coeff_mul_sub_extremes_mem abv_100 he
  have hp1 := add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) hB1) (cartier_operator_pow_sub_pow submodule_independence (computable_const_nat 2))) (computable_const_nat 1)
  have h_loc_20682 := add_residue_representatives (coeff_mul_sub_extremes_mem hc' hS) (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) hc') (add_residue_representatives (computable_const_nat 1) he))
  have h_loc_22625 := coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) hc') he
  have hp2 := add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) h_loc_20682) (cartier_operator_pow_sub_pow h_loc_22625 (computable_const_nat 2))) (computable_const_nat 1)
  exact (add_residue_representatives (add_residue_representatives (add_residue_representatives hp1 hp2) hM) (computable_const_nat 1)).of_eq fun p => rfl

theorem computable_bound_of_log (hS : exists_computable_independence_bound_1) (hP : polynomial_condition_over_number_fields_3) (hSub : selected_values_exponent_criterion)
    (hH : polynomial_height_term_estimates) (hC : weighted_height_error_criterion) : rational_abc_inequality_6 := by
  obtain ⟨A, hA, hW⟩ := hS
  have h_le_7125 := number_field_uniformity_condition_holds _ degree_complexity_bound (number_field_embedding_condition_holds_1 A hA) computable_degree_complexity_bound
  exact ⟨_, ideal_bound_of_polynomial_bounds hA h_le_7125 computable_degree_complexity_bound,
    polynomial_extension_bound_spec hW (abc_bound_of_linear_independence_bound hW) degree_complexity_bound_spec hP hSub hH hC⟩

theorem computable_auxiliary_bound_of_log (hS : exists_computable_independence_bound_1) (hP : number_field_root_condition_2) (hSub : selected_values_exponent_criterion)
    (hH : polynomial_height_term_estimates) (hC : weighted_height_error_criterion) : rational_abc_inequality_2 := by
  obtain ⟨A, hA, hW⟩ := hS
  have h_le_7125 := number_field_uniformity_condition_holds _ degree_complexity_bound (number_field_embedding_condition_holds_1 A hA) computable_degree_complexity_bound
  exact ⟨_, ideal_bound_of_polynomial_bounds hA h_le_7125 computable_degree_complexity_bound,
    intermediate_bound_of_log_bound hW (abc_bound_of_linear_independence_bound hW) degree_complexity_bound_spec hP hSub
      hH hC⟩

end w_arith.Roth_1.Subspace_1
