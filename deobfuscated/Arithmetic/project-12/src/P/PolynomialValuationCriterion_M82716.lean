import P.ValuationQuadruplePerm_M14349

namespace w_arith.LevelSeven_1
open w_arith.PolyValuations Classical

theorem polynomial_valuation_criterion_8 : valuation_compatibility_condition_14 := by
  rintro ⟨hL, -, hO, hP, -, -, -, -, -, hE⟩ hM K F _ _ _ _ _ D u s - B hB C ⟨-, ty⟩ ⟨x0, h0⟩ k hk hd
  have := C.finite
  have sub : ∀ δ q, valuation_monomial_lt_comparison D δ u ⊆ valuation_locus D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, FinitelyIndexedField (C.S x) t := fun x => have ⟨t, h, _⟩ := C.empty_set_condition x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (directional_valuation_two_lt_one _).1 (C.S x).mul_vec_projection h.1
  choose q0 hq using hq
  have low := fun x => (directional_quadratic_estimate_1 hL hE s _ (bs x) (hq x) (C.frob x) (ty x) (C.differentiable_on_fderiv_apply s hB x).some).1
  have out := C.eventually_transfer_to_alg_closed_fields (fun x => ¬ exists_transformed_value_lt_threshold D (C.S x).wei_121 u) (fun e e' he h ⟨i, hi⟩ => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have z : exists_transformed_value_lt_threshold D ((C.S e.1).w e.2) u :=
      ⟨i, (strict_bound_iff_change_valuation s.ne (fun g hg => (t g (sub _ _ hg)).2.2) _).2 (directional_strict_comparison_1 s.ne _ e'.2 _ hi)⟩
    by_cases o : pair_sum_valuation_lt_threshold (C.S e.1).wei_121 u
    · exact (hP K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1 _ z
    · exact ((hO K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1).1 _ z) h0
  obtain ⟨x, m, least⟩ := Set.exists_min_image {x | TranslatedFrame u (C.S x)} C.height (Set.toFinite _) (C.mat_109 s hB)
  obtain ⟨n, eventually_eq_of_equal_invariants, hn, mv⟩ := id m
  set S := C.S x
  have pos : ∀ (w : Valuation F Γ) {a : F}, a ≠ 0 → 0 < w a := fun w _ h => zero_lt_iff.2 (by simpa)
  have no : ¬ pair_sum_valuation_lt_threshold S.wei_121 u := fun o => mv (-1) <| by
    rw [show u eventually_eq_of_equal_invariants / u n - algebraMap K F (-1) = (u eventually_eq_of_equal_invariants + u n) / u n by simp; field_simp [s.ne n], map_div₀,
      div_lt_one₀ (pos _ (s.ne n)), hn]
    exact o _ _
  have eq := ((hO K F D u s _ _ _ (bs x) (hq x) (C.frob x) (low x) (out x) no).2 (ty x).1).2 m
  obtain ⟨d0⟩ := C.differentiable_on_fderiv_apply s hB x
  set b := u 0 + u 3
  have exi_122 : b ≠ 0 := s.off 0 3 (by decide)
  have antilinear_part_eq : ∀ i j, i ≠ j → S.wei_121 (u i + u j) = S.wei_121 b := fun i j h =>
    le_antisymm (DirectionalValuationData.weight_gap_mono S d0 (eq d0 i j 0 3 h (by decide)).le) (DirectionalValuationData.weight_gap_mono S d0 (eq d0 i j 0 3 h (by decide)).ge)
  have homogeneous_span_bound_of_nullstellensatz : ∀ i, S.wei_121 (u i + u i) < S.wei_121 (u n) := fun i => by
    rw [← two_mul, map_mul]
    exact (mul_lt_of_lt_one_left (pos _ (s.ne i)) (directional_valuation_two_lt_one S).1).trans_le (valuation_max_four_eq.1 hn i)
  have nb : S.wei_121 (u n) = S.wei_121 b := by
    refine le_antisymm ?_ (S.wei_121.map_add_le (valuation_max_four_eq.1 hn 0) (valuation_max_four_eq.1 hn 3))
    by_contra c
    refine no fun i j => hn ▸ ?_
    rcases eq_or_ne i j with rfl | h
    exacts [homogeneous_span_bound_of_nullstellensatz i, antilinear_part_eq i j h ▸ not_le.1 c]
  have valuation_eval_var_lt_one : ∀ a, S.wei_121 (a / b) < 1 ↔ S.wei_121 a < S.wei_121 b := fun a => by rw [map_div₀, div_lt_one₀ (pos _ exi_122)]
  have diagonal_exponent_le_add_one : ∀ i, S.wei_121 (u i / b) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (pos _ exi_122), ← nb]; exact valuation_max_four_eq.1 hn i
  have hc : ∀ i, ∃ c : K, S.wei_121 ((u i + u 3) / b - algebraMap K F c) < 1 := fun i => by
    rcases eq_or_ne i 3 with rfl | h
    · exact ⟨0, by rw [map_zero, sub_zero, valuation_eval_var_lt_one, ← nb]; exact homogeneous_span_bound_of_nullstellensatz 3⟩
    · exact S.regular _ fun d => by rw [map_div₀, eq d i 3 0 3 h (by decide), div_self (pos _ exi_122).ne']
  choose c hc using hc
  have hc' : ∀ i, S.wei_121 (u 3 / b - algebraMap K F (c i) - -(u i / b)) < 1 := fun i => by
    convert hc i using 2; ring
  have not_countable_image_ball : ∀ a : K, ¬ S.wei_121 (u 3 / b - algebraMap K F a) < 1 := fun a ha => by
    have v : ∀ i, S.wei_121 (u i / b - algebraMap K F (c i - a)) < 1 := fun i => by
      convert S.wei_121.map_sub_lt (hc' i) ha using 2; rw [map_sub]; ring
    have un : S.wei_121 (u n / b) = 1 := by rw [map_div₀, nb, div_self (pos _ exi_122).ne']
    have cn : S.wei_121 (algebraMap K F (c n - a)) = 1 := by
      rw [← un]; exact S.wei_121.map_eq_of_sub_lt (by rw [un, Valuation.map_sub_swap]; exact v n)
    have c0 : algebraMap K F (c n - a) ≠ 0 := fun z => by simp [z] at cn
    refine mv ((c eventually_eq_of_equal_invariants - a) / (c n - a)) ?_
    have e : u eventually_eq_of_equal_invariants / u n - algebraMap K F ((c eventually_eq_of_equal_invariants - a) / (c n - a)) = ((u eventually_eq_of_equal_invariants / b - algebraMap K F (c eventually_eq_of_equal_invariants - a)) * (u n / b) -
        (u n / b - algebraMap K F (c n - a)) * (u eventually_eq_of_equal_invariants / b)) / (u n / b * algebraMap K F (c n - a)) := by
      rw [map_div₀]; field_simp [s.ne n]; ring
    rw [e, map_div₀, map_mul, un, cn, mul_one, div_one]
    refine S.wei_121.map_sub_lt ?_ ?_ <;> rw [map_mul] <;> exact (mul_le_of_le_one_right' (diagonal_exponent_le_add_one _)).trans_lt (v _)
  have c1 : ∀ i, S.wei_121 (algebraMap K F (c i)) ≤ 1 := fun i => by
    have := S.wei_121.map_sub_le (S.wei_121.map_add_le (diagonal_exponent_le_add_one i) (diagonal_exponent_le_add_one 3)) (hc i).le
    rwa [← add_div, sub_sub_cancel] at this
  have key := hM K F D u s S (C.eventually_common_zero_condition x) (u 3 / b) 4 c k 1 (C.empty_set_condition x)
    (le_antisymm (diagonal_exponent_le_add_one 3) (by simpa using not_countable_image_ball 0)) not_countable_image_ball hk.1 odd_one (fun i => ⟨c1 i, fun j h => ?_⟩) (by norm_num)
    (fun d hd' => ⟨fun _ => by simp, fun i hi => ?_⟩)
  · have := hk.2.1; norm_num at key this; linarith
  · have one : S.wei_121 ((u i + u j) / b) = 1 := by rw [map_div₀, antilinear_part_eq i j h, div_self (pos _ exi_122).ne']
    rw [← one]
    refine S.wei_121.map_eq_of_sub_lt ?_
    rw [one]
    convert S.wei_121.map_sub_lt (S.wei_121.map_sub_lt (hc j) (hc i)) ((valuation_eval_var_lt_one _).2 (nb ▸ homogeneous_span_bound_of_nullstellensatz j)) using 2
    simp; ring
  · have one : S.wei_121 (u 3 / b - algebraMap K F (c i)) = 1 :=
      le_antisymm (S.wei_121.map_sub_le (diagonal_exponent_le_add_one 3) (c1 i)) (not_lt.1 (not_countable_image_ball _))
    have e1 : S.w d (u i / b) = S.w d (u 3 / b - algebraMap K F (c i)) := by
      rw [← Valuation.map_neg]
      exact (S.w d).map_eq_of_sub_lt (DirectionalValuationData.dir_102 S d (by rw [one, Valuation.map_sub_swap]; exact hc' i))
    have cont_diff_at_smul_fderiv_apply : S.w d (u i) < S.w d b := by
      rw [← div_lt_one₀ (pos _ exi_122), ← map_div₀, lt_iff_lex_of_ne_zero (pos _ (div_ne_zero (s.ne i) exi_122)).ne' one_ne_zero, e1, S.size, one,
        order_one_of_is_big_o]
      exact .inr ⟨rfl, hi⟩
    have submodule_estimate_of_analytic_bounds : ∀ j, j ≠ i → S.w d (u j) = S.w d b := fun j h => by
      rw [← eq d j i 0 3 h (by decide)] at cont_diff_at_smul_fderiv_apply ⊢
      exact (S.w d).map_eq_of_sub_lt (by simpa using cont_diff_at_smul_fderiv_apply)
    obtain ⟨j, hj⟩ := exists_ne i
    rw [← e1, map_div₀, ← submodule_estimate_of_analytic_bounds j hj, ← map_div₀]
    have m := fun δ a => mem_generated_set_mono (M := 200) (by norm_num) (mem_generated_set_of_mem_list one_pos (coordinate_mem_relation_space D δ u a))
    refine C.galois_prime_set_estimate (u i / u j) (fun δ q => sub δ q (quotient_mem_bounded_indices (by norm_num) (coordinate_mem_relation_space D δ u i) (coordinate_mem_relation_space D δ u j)
      (s.ne j))) _ (fun e => (C.S e.1).w e.2 (u j) = n746359 ((C.S e.1).w e.2) u ∧ C.height e.1 ≤ C.height x)
      (fun e e' he lt p a => ?_) (fun e p => (C.kinds e.1 e.2).imp_right ?_) x d hd' ⟨valuation_max_four_eq.2 fun a => ?_, le_rfl⟩
    · obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      exact ⟨directional_max_of_base_max s.ne _ (fun mm => absurd (least _ mm) (not_le.2 (lt.trans_le p.2))) (valuation_max_four_eq.2 fun r => DirectionalValuationData.weight_gap_mono _ e'.2
        ((valuation_le_iff_bounded_tests (fun g hg => (t g (sub _ _ hg)).2.2) (m _ r) (m _ j)).1 (valuation_max_four_eq.1 p.1 r))) a, lt.le.trans p.2⟩
    · rw [sum_compl_coordinates_map_div (s.ne i) (s.ne j)]
      rintro (h | h)
      · simp [secondary_value_eq_zero_on_set h (hB (.inl ⟨i, rfl⟩)), secondary_value_eq_zero_on_set h (hB (.inl ⟨j, rfl⟩))]
      · rw [p.1]; exact hd e.1 e.2 h i
    · rcases eq_or_ne a i with rfl | h
      exacts [(cont_diff_at_smul_fderiv_apply.trans_eq (submodule_estimate_of_analytic_bounds j hj).symm).le, ((submodule_estimate_of_analytic_bounds a h).trans (submodule_estimate_of_analytic_bounds j hj).symm).le]

end w_arith.LevelSeven_1
