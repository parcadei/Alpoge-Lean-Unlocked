import P.GramFormOfUnitBounds_M72635

namespace w_arith.LevelSeven_1
open w_arith.PolyValuations Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem pair_sum_mem_relations (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : u i + u j ∈ exists_finite_bihomogeneous_relations D δ u := by
  unfold exists_finite_bihomogeneous_relations
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨j, rfl⟩))⟩))

theorem quadratic_valuation_bound [IsAlgClosed K] [CharZero K] (hS : valuation_extension_hypothesis) {u : Fin 4 → F} (s : Com_101 D u) {w : Valuation F Γ}
    {δ q : F → F} (h2 : w 2 < 1) (ap : WeightedFiberEstimate 2 w δ) (fr : QuadraticValuationEstimates w δ q) (N : SquareCornerBounds D w u) (un : ∀ i, w (u i) = n746359 w u)
    (hX : arithmetic_compatibility_of_three_comparisons D w δ u < f670928 D w u ^ 14) :
    exists_fixed_tripotent_of_idempotent w u (valuation_test_element D δ q u / u 0 - u 3 / u 2 * (exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1) / u 2)) < arithmetic_compatibility_of_three_comparisons D w δ u := by
  have auxiliary_polynomial_substitution_1 := hS K F D u s w δ q h2 ap fr
  have power_growth_estimate_of_le_pow : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have mem_subfield_of_algebraic_sequence := un 2; have triple_sub_one_mul_eq_zero := un 3
  have v0 := s.ne 0; have v1 := s.ne 1; have v2 := s.ne 2; have v3 := s.ne 3
  have P : ∏ i, u i = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have pos : ∀ {a : F}, a ≠ 0 → 0 < w a := fun h => zero_lt_iff.2 (by simpa)
  have lt : ∀ {a b : F}, b ≠ 0 → w a < w b → w (a / b) < 1 := fun h c => by rwa [map_div₀, div_lt_one₀ (pos h)]
  have h_ne_zero_100 : w (u 3 / u 2) = 1 := by rw [map_div₀, triple_sub_one_mul_eq_zero.trans mem_subfield_of_algebraic_sequence.symm, div_self (pos v2).ne']
  have small : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f < 1 → w k ^ 7 ≤ arithmetic_compatibility_of_three_comparisons D w δ u → exists_fixed_tripotent_of_idempotent w u G < arithmetic_compatibility_of_three_comparisons D w δ u :=
    fun e hf hk => by
      rw [exists_fixed_tripotent_of_idempotent, e, map_mul, mul_pow]
      exact (mul_le_mul_right hk _).trans_lt
        (mul_lt_of_lt_one_left (zero_lt_iff.2 auxiliary_polynomial_substitution_1.1) (pow_lt_one₀ zero_le' hf (by norm_num)))
  have valuation_eq_uniformizer_pow_2 : ∀ G, exists_fixed_tripotent_of_idempotent w u G = (w ((∏ i, u i) ^ 2 / u 0) * w G ^ 7) ^ 7 := valuation_permuted_product w u 1
  have h_ne_zero_720 := s.off 0 1 (by decide)
  have h_loc_17818 : w (u 0) = w (u 1) := dyadic_valuation_eq (by rw [add_comm]; exact N.2.1)
  have gamma_le_two_pow_index : w (u 1 / u 0) = 1 := by rw [map_div₀, h_loc_17818, div_self (pos v1).ne']
  have permuted_coordinate_valuation_gap : (u 0 + u 1) / u 3 * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3) + u 0 * exists_integral_adjoint_separator D (u 0 / u 1) / u 3 := by
    rw [adjoint_order_div h_ne_zero_720 v3, adjoint_order_div v1 v3, adjoint_order_div v0 v1, map_add]; field_simp; ring
  have evr_100 : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by field_simp; linear_combination s.exists_admissible_scale_index
  have on : exists_integral_adjoint_separator D (-(u 1 / u 3)) = exists_integral_adjoint_separator D (u 1 / u 3) := by simp [exists_integral_adjoint_separator, neg_div_neg_eq]
  have e : valuation_test_element D δ q u / u 0 - u 3 / u 2 * (exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1) / u 2) =
      ((u 0 + u 1) / u 3) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-(u 1 / u 3)) ((u 0 + u 1) / u 3) * (u 3 ^ 2 / (u 0 * u 2 ^ 2)) := by
    simp only [valuation_test_element, neg_div, evr_100, on]
    rw [show ∀ b x y : F, b * x * (y - x) = x * (b * y - b * x) from fun _ _ _ => by ring, permuted_coordinate_valuation_gap]
    generalize gram_form_eq_quadratic_of_sum D δ q _ _ = f; generalize exists_integral_adjoint_separator D (u 1 / u 3) = x; generalize exists_integral_adjoint_separator D (u 0 / u 1) = y
    field_simp; ring
  have Z := auxiliary_polynomial_substitution_1.2.2 N.1
  have key : ∀ y : F, exists_fixed_tripotent_of_idempotent w u (y ^ 2 * (u 3 ^ 2 / (u 0 * u 2 ^ 2))) < arithmetic_compatibility_of_three_comparisons D w δ u → w (u 1 * distinguished_field_element_5 D δ u) ≤ w y →
      w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3)) ≤ w y → w (u 0 * exists_integral_adjoint_separator D (u 0 / u 1) / u 3) ≤ w y →
      exists_fixed_tripotent_of_idempotent w u (valuation_test_element D δ q u / u 0 - u 3 / u 2 * (exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1) / u 2)) < arithmetic_compatibility_of_three_comparisons D w δ u := fun y h a b c => by
    have := gram_form_of_unit_bounds (D := D) ap fr power_growth_estimate_of_le_pow (div_ne_zero v1 v3) (div_ne_zero h_ne_zero_720 v3) (c := (u 0 + u 1) / u 3)
      (by convert a using 2; unfold distinguished_field_element_5; generalize sec_103 D δ _ _ = j; field_simp) b (permuted_coordinate_valuation_gap ▸ w.map_add_le b c)
    refine lt_of_le_of_lt ?_ h
    rw [e, valuation_eq_uniformizer_pow_2, valuation_eq_uniformizer_pow_2, map_mul, map_mul w (y ^ 2), map_pow w y]; gcongr
  have h_loc_12842 : w (u 0 / u 2) = 1 := by rw [map_div₀, (un 0).trans mem_subfield_of_algebraic_sequence.symm, div_self (pos v2).ne']
  have one : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f = 1 → w k ^ 7 < arithmetic_compatibility_of_three_comparisons D w δ u →
      exists_fixed_tripotent_of_idempotent w u G < arithmetic_compatibility_of_three_comparisons D w δ u := fun e hf hk => by rwa [exists_fixed_tripotent_of_idempotent, e, map_mul, hf, one_mul]
  have field_tower_derivation_property_of_uniformity : ∀ {a e : Γ} (i j : ℕ), a < e → e ^ (i + 1) * a ^ (j + 1) ≤ arithmetic_compatibility_of_three_comparisons D w δ u →
      a ^ (i + 1) * a ^ (j + 1) < arithmetic_compatibility_of_three_comparisons D w δ u := fun {a e} i j h c => by
    rcases eq_or_ne a 0 with rfl | n
    · simpa [zero_lt_iff] using auxiliary_polynomial_substitution_1.1
    · exact (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h zero_le' (by omega)) (pow_pos (zero_lt_iff.2 n) _)).trans_le c
  have shifted_commutator_sandwich_eq_zero := key (u 1 * distinguished_field_element_5 D δ u) (one (f := (u 0 / u 2) ^ 6 * ((u 1 / u 0) ^ 14 * (u 3 / u 2) ^ 8))
    (k := ((∏ i, u i) * distinguished_field_element_5 D δ u ^ 7 * u 3 ^ 3) ^ 2) (by generalize distinguished_field_element_5 D δ u = j; field_simp)
    (by simp only [map_mul, map_pow, gamma_le_two_pow_index, h_ne_zero_100, h_loc_12842, one_pow, mul_one])
    (by have j : w ((∏ i, u i) * distinguished_field_element_5 D δ u ^ 7 * u 3 ^ 3) = valuation_threshold_1 D w δ u := by
          rw [valuation_threshold_1, if_pos N, map_mul, map_pow w (u 3), triple_sub_one_mul_eq_zero]
        have a : valuation_threshold_1 D w δ u ^ 14 ≤ arithmetic_compatibility_of_three_comparisons D w δ u := Z ▸ le_max_of_le_right (le_max_right _ _)
        have b : (scaled_from_cols_weight_le w u * f670928 D w u) ^ 6 * valuation_threshold_1 D w δ u ^ 8 ≤ arithmetic_compatibility_of_three_comparisons D w δ u := Z ▸ le_max_of_le_right (le_max_left _ _)
        rw [scaled_from_cols_weight_le, un 0, un 1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, max_self, min_self, div_self (triple_sub_one_mul_eq_zero ▸ (pos v3).ne'), one_mul] at b
        rw [map_pow, j, ← pow_mul, show 2 * 7 = 6 + 8 from rfl, pow_add]
        exact field_tower_derivation_property_of_uniformity 5 7 (lt_of_pow_lt_pow_left₀ 14 zero_le' (a.trans_lt hX)) b)) le_rfl
  have mul_106 := key ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))
    (small (f := (u 0 + u 1) / u 1 * ((u 0 + u 1) / u 3) ^ 6 * ((u 1 / u 0) ^ 6 * (u 3 / u 2) ^ 12))
    (k := ((u 0 + u 1) / u 3) ^ 7 * bounded_aeval_of_common_denominator D u 1 3 3 ^ 2 / (u 1 / u 3) ^ 5)
    (by rw [P]; unfold bounded_aeval_of_common_denominator; generalize exists_integral_adjoint_separator D (u 1 / u 3) = x; generalize u 0 + u 1 = β; field_simp)
    (by simp only [map_mul, map_pow, gamma_le_two_pow_index, h_ne_zero_100, one_pow, mul_one]
        exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le' (lt v3 N.2.2).le)).trans_lt (lt v1 N.2.1))
    (by rw [Z]
        refine le_max_of_le_left (le_max_of_le_right ?_)
        rw [scaled_from_cols_weight_le, un 0, un 1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, max_self, min_self, map_div₀, map_mul, map_pow, map_pow, map_pow,
          map_div₀, map_div₀, triple_sub_one_mul_eq_zero, un 1, ← valuation_approximation_eq triple_sub_one_mul_eq_zero]
        have := scale_weight_bound_1 (D := D) w u 1 3
        refine pow_le_pow_left₀ zero_le' ?_ 7
        rw [div_eq_mul_inv, div_eq_mul_inv (_ * f670928 D w u ^ 2)]
        exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ zero_le' this 2) _) _))
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := key (u 0 * exists_integral_adjoint_separator D (u 0 / u 1) / u 3) (one (f := (u 0 / u 2) ^ 6 * (u 3 / u 2) ^ 6)
    (k := bounded_aeval_of_common_denominator D u 0 1 3 * bounded_aeval_of_common_denominator D u 0 1 3) (by rw [P]; unfold bounded_aeval_of_common_denominator; generalize exists_integral_adjoint_separator D (u 0 / u 1) = x; field_simp)
    (by simp only [map_mul, map_pow, h_ne_zero_100, h_loc_12842, one_pow, mul_one])
    (by have a : (f670928 D w u * o153732 D w u) ^ 7 ≤ arithmetic_compatibility_of_three_comparisons D w δ u := Z ▸ le_max_of_le_left (le_max_left _ _)
        have b : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
        rw [mul_pow] at a
        rw [map_mul, ← valuation_approximation_eq triple_sub_one_mul_eq_zero, mul_pow]
        exact lt_of_le_of_lt (by gcongr) (field_tower_derivation_property_of_uniformity 6 6 N.1 a)))
  by_contra c
  have c1 := fun a b => c (shifted_commutator_sandwich_eq_zero a b); have c2 := fun a b => c (mul_106 a le_rfl b); have curve_point_vanishing_of_fiber_hypotheses := fun a b => c (ad_mul_vec_eq_inclusion_mul_ad_mul_projection a b le_rfl)
  generalize w (u 1 * distinguished_field_element_5 D δ u) = x at c1 c2 curve_point_vanishing_of_fiber_hypotheses
  generalize w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3)) = y at c1 c2 curve_point_vanishing_of_fiber_hypotheses
  generalize w (u 0 * exists_integral_adjoint_separator D (u 0 / u 1) / u 3) = z at c1 c2 curve_point_vanishing_of_fiber_hypotheses
  rcases le_total x y with a | a
  · exact (le_total z y).elim (c2 a) fun b => curve_point_vanishing_of_fiber_hypotheses (a.trans b) b
  · exact (le_total z x).elim (c1 a) fun b => curve_point_vanishing_of_fiber_hypotheses b (a.trans b)

theorem exists_adjacent_direction {u : Fin 4 → F} (s : Com_101 D u) {B : Set F} (hB : exists_valuation_adapted_coordinates u ⊆ B)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (sub : ∀ δ q, valuation_monomial_lt_comparison D δ u ⊆ valuation_locus D δ q u) (e : Σ x, (C.S x).Dir)
    {i j : Fin 4} (h : i ≠ j) : (∃ e', C.Edge e e') ∨
      min (sum_109 ((C.S e.1).w e.2 (u i))) (sum_109 ((C.S e.1).w e.2 (u j))) ≤ sum_109 ((C.S e.1).w e.2 (u i + u j)) := by
  refine (C.kinds e.1 e.2).imp_right ?_
  rintro (f | ⟨v, complex_coordinate_components, -, -, -, h3⟩)
  · simp [secondary_value_eq_zero_on_set f (hB (.inl ⟨i, rfl⟩)), secondary_value_eq_zero_on_set f (hB (.inr ⟨i, j, rfl⟩))]
  · have m := fun a ha => (h3 a (sub _ _ (mem_generated_set_of_mem_list (by norm_num) ha))).1
    rw [m _ (coordinate_mem_relation_space D _ u i), m _ (coordinate_mem_relation_space D _ u j), m _ (pair_sum_mem_relations _ u i j)]
    have o : ∀ k, v (u i + u j) ≤ v (u k) → sum_109 (v (u k)) ≤ sum_109 (v (u i + u j)) := fun k c =>
      (((weight_le_of_valuation_le (by simp [s.off i j h]) (by simp [s.ne])).1 c).resolve_left (by simp [complex_coordinate_components.1])).2
    exact min_le_iff.2 ((le_max_iff.1 (v.map_add _ _)).imp (o i) (o j))

end w_arith.LevelSeven_1
