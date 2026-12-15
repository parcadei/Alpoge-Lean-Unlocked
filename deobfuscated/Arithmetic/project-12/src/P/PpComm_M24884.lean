import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical


namespace ValuedDerivation

theorem coordinate_max_ne_zero {F : Type} [Field F] (w : Valuation F Γ)
    (v : Fin 4 → F) (wed_100 : ∀ k, v k ≠ 0) : n746359 w v ≠ 0 := by
  have hle : w (v 0) ≤ n746359 w v :=
    Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 0)
  intro h0
  rw [h0] at hle
  exact (w.ne_zero_iff.mpr (wed_100 0)) (le_antisymm hle zero_le)

theorem derivative_height_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4)
    (hi : v i ≠ 0) (hj : v j ≠ 0) (hD : D (v i / v j) ≠ 0) (hn : n746359 w v ≠ 0) :
    f670928 D w v ≠ 0 := by
  have hom : exists_integral_adjoint_separator D (v i / v j) ≠ 0 := div_ne_zero hD (div_ne_zero hi hj)
  have hp : pp D w v i j ≠ 0 :=
    div_ne_zero (w.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hi hj) (pow_ne_zero _ hom)))
      (pow_ne_zero _ hn)
  have hle : pp D w v i j ≤ f670928 D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hp) hle)

theorem strict_product_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (wed_100 : ∀ k, v k ≠ 0) (hei_103 : v 0 + v 1 ≠ 0) (he : f670928 D w v ≠ 0) : strict_valuation_product_bounds D w δ v ≠ 0 := by
  have hn := coordinate_max_ne_zero w v wed_100
  have hpos : ∀ k, 0 < w (v k) := fun k => zero_lt_iff.mpr (w.ne_zero_iff.mpr (wed_100 k))
  have hm : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≠ 0 :=
    ne_of_gt (lt_min (lt_of_lt_of_le (hpos 0) (le_max_left _ _))
      (lt_of_lt_of_le (hpos 2) (le_max_left _ _)))
  have aev_102 : scaled_from_cols_weight_le w v ≠ 0 := div_ne_zero hm hn
  have hB : ((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / scaled_from_cols_weight_le w v ^ 5) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero
      (w.ne_zero_iff.mpr hei_103) hn)) (pow_ne_zero _ he)) (pow_ne_zero _ aev_102))
  have hle : ((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / scaled_from_cols_weight_le w v ^ 5) ^ 7 ≤ strict_valuation_product_bounds D w δ v :=
    le_max_of_le_left (le_max_right _ _)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hB) hle)

theorem pair_norm_gap_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hu : Com_101 D u)
    (hB : ∀ i j : Fin 3, o153732 D w (mul_eq_map_inv_of_inv_eq i u) < f670928 D w u → o153732 D w (mul_eq_map_inv_of_inv_eq j u) < f670928 D w u → i = j) :
    arithmetic_compatibility_of_three_comparisons D w δ u ≠ 0 ∧ (o153732 D w u < f670928 D w u → arithmetic_compatibility_of_three_comparisons D w δ u = strict_valuation_product_bounds D w δ u) := by
  obtain ⟨i, j, hij⟩ := hu.mat_109
  have eva_108 := hu.ne
  have hu0 := coordinate_max_ne_zero w u eva_108
  have hep : f670928 D w u ≠ 0 := derivative_height_ne_zero D w u i j (eva_108 i) (eva_108 j) hij hu0
  have t0 : mul_eq_map_inv_of_inv_eq 0 u = u := by
    funext k
    simp [mul_eq_map_inv_of_inv_eq]
  refine ⟨?_, ?_⟩
  · unfold arithmetic_compatibility_of_three_comparisons
    split_ifs with hz
    · set c := hz.choose
      set σ := Equiv.swap (1 : Fin 4) c.succ
      have hσ : ∀ k, mul_eq_map_inv_of_inv_eq c u (σ k) = u k := by
        intro k
        simp [mul_eq_map_inv_of_inv_eq, σ]
      have wed_100 : ∀ k, mul_eq_map_inv_of_inv_eq c u k ≠ 0 := fun k => by
        simp only [mul_eq_map_inv_of_inv_eq, Function.comp_apply]
        exact eva_108 _
      have h0 : mul_eq_map_inv_of_inv_eq c u 0 = u 0 := by
        simp only [mul_eq_map_inv_of_inv_eq, Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero c).symm]
      have h1 : mul_eq_map_inv_of_inv_eq c u 1 = u c.succ := by
        simp only [mul_eq_map_inv_of_inv_eq, Function.comp_apply, Equiv.swap_apply_left]
      have hei_103 : mul_eq_map_inv_of_inv_eq c u 0 + mul_eq_map_inv_of_inv_eq c u 1 ≠ 0 := by
        rw [h0, h1]
        exact hu.off 0 c.succ (Fin.succ_ne_zero c).symm
      have exi_115 : f670928 D w (mul_eq_map_inv_of_inv_eq c u) ≠ 0 := by
        apply derivative_height_ne_zero D w (mul_eq_map_inv_of_inv_eq c u) (σ i) (σ j) (wed_100 _) (wed_100 _)
        · rw [hσ, hσ]
          exact hij
        · exact coordinate_max_ne_zero w _ wed_100
      exact strict_product_ne_zero D w δ (mul_eq_map_inv_of_inv_eq c u) wed_100 hei_103 exi_115
    · exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hep) (le_max_left _ _)))
  · intro hn
    have form_nonneg_of_mem : o153732 D w (mul_eq_map_inv_of_inv_eq 0 u) < f670928 D w u := by
      rw [t0]
      exact hn
    have hz : exists_transformed_value_lt_threshold D w u := ⟨0, form_nonneg_of_mem⟩
    have hc : hz.choose = 0 := hB _ _ hz.choose_spec form_nonneg_of_mem
    unfold arithmetic_compatibility_of_three_comparisons
    split_ifs
    rw [hc, t0]

theorem log_deriv_div_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    exists_integral_adjoint_separator D (g / h) = exists_integral_adjoint_separator D g - exists_integral_adjoint_separator D h := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem norm_comp_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  conv_rhs => rw [← Finset.map_univ_equiv σ, Finset.sup_map]
  rfl

theorem pair_weight_comp_perm_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i j : Fin 4) : pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [norm_comp_perm]
  rfl

theorem weighted_log_deriv_difference_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4)
    (hi : u i ≠ 0) (hj : u j ≠ 0) :
    pp D w u i j = w (u i * u j * (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u j)) ^ 7) / n746359 w u ^ 2 := by
  unfold pp
  rw [log_deriv_div_10 D _ _ hi hj]

theorem pp_comm_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  by_cases hi : u i = 0
  · simp [pp, hi]
  by_cases hj : u j = 0
  · simp [pp, hj]
  rw [weighted_log_deriv_difference_1 D w u i j hi hj, weighted_log_deriv_difference_1 D w u j i hj hi]
  congr 1
  rw [show u j * u i * (exists_integral_adjoint_separator D (u j) - exists_integral_adjoint_separator D (u i)) ^ 7 =
    -(u i * u j * (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u j)) ^ 7) by ring, Valuation.map_neg]

theorem pair_weight_self_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    pp D w u i i = 0 := by
  by_cases hi : u i = 0
  · simp [pp, hi]
  · simp [pp, exists_integral_adjoint_separator, div_self hi]

theorem product_threshold_estimate (eventually_zero_of_wronskian_eq_zero singleton_height_bound_iff polynomial_differentiation_condition_1 is_adjoint_weight_basis h_ne_zero_217 h_loc_12842 h_loc_13107 first_threshold_lower_bound h_le_3729 : Γ)
    (h0 : eventually_zero_of_wronskian_eq_zero ≠ 0) (h3 : is_adjoint_weight_basis ≠ 0)
    (t1 : h_loc_13107 ≤ max h_ne_zero_217 first_threshold_lower_bound) (t2 : h_loc_13107 ≤ max h_loc_12842 h_le_3729)
    (mul_vec_eq_zero_of_det_ne_zero : eventually_zero_of_wronskian_eq_zero * h_loc_13107 ≤ max (singleton_height_bound_iff * first_threshold_lower_bound) (polynomial_differentiation_condition_1 * h_le_3729)) (s0 : is_adjoint_weight_basis * h_loc_13107 ≤ max (singleton_height_bound_iff * h_ne_zero_217) (polynomial_differentiation_condition_1 * h_loc_12842))
    (hei_103 : eventually_zero_of_wronskian_eq_zero * singleton_height_bound_iff * h_ne_zero_217 ^ 7 < eventually_zero_of_wronskian_eq_zero * is_adjoint_weight_basis * h_loc_13107 ^ 7) (h_ne_143 : eventually_zero_of_wronskian_eq_zero * polynomial_differentiation_condition_1 * h_loc_12842 ^ 7 < eventually_zero_of_wronskian_eq_zero * is_adjoint_weight_basis * h_loc_13107 ^ 7)
    (h13 : singleton_height_bound_iff * is_adjoint_weight_basis * first_threshold_lower_bound ^ 7 < eventually_zero_of_wronskian_eq_zero * is_adjoint_weight_basis * h_loc_13107 ^ 7) (h23 : polynomial_differentiation_condition_1 * is_adjoint_weight_basis * h_le_3729 ^ 7 < eventually_zero_of_wronskian_eq_zero * is_adjoint_weight_basis * h_loc_13107 ^ 7) :
    False := by
  have p0 : 0 < eventually_zero_of_wronskian_eq_zero ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ h0)
  have projection_eq_of_bracket_eq_zero : 0 < is_adjoint_weight_basis ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ h3)
  have e1 : singleton_height_bound_iff < is_adjoint_weight_basis ∨ singleton_height_bound_iff < eventually_zero_of_wronskian_eq_zero := by
    rcases le_max_iff.mp t1 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      exact absurd hei_103 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' le_rfl hc) (pow_le_pow_left₀ zero_le h 7)))
    · right; refine lt_of_not_ge fun hc => ?_
      exact absurd h13 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' hc le_rfl) (pow_le_pow_left₀ zero_le h 7)))
  have e2 : polynomial_differentiation_condition_1 < is_adjoint_weight_basis ∨ polynomial_differentiation_condition_1 < eventually_zero_of_wronskian_eq_zero := by
    rcases le_max_iff.mp t2 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      exact absurd h_ne_143 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' le_rfl hc) (pow_le_pow_left₀ zero_le h 7)))
    · right; refine lt_of_not_ge fun hc => ?_
      exact absurd h23 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' hc le_rfl) (pow_le_pow_left₀ zero_le h 7)))
  have e0 : eventually_zero_of_wronskian_eq_zero < singleton_height_bound_iff ∨ eventually_zero_of_wronskian_eq_zero < polynomial_differentiation_condition_1 := by
    rcases le_max_iff.mp mul_vec_eq_zero_of_det_ne_zero with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      refine absurd h13 (not_lt.mpr ((mul_le_mul_iff_right₀ p0).mp ?_))
      calc eventually_zero_of_wronskian_eq_zero ^ 6 * (eventually_zero_of_wronskian_eq_zero * is_adjoint_weight_basis * h_loc_13107 ^ 7) = is_adjoint_weight_basis * (eventually_zero_of_wronskian_eq_zero * h_loc_13107) ^ 7 := by
            rw [mul_pow, pow_succ eventually_zero_of_wronskian_eq_zero 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ is_adjoint_weight_basis * (singleton_height_bound_iff * first_threshold_lower_bound) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = singleton_height_bound_iff ^ 6 * (singleton_height_bound_iff * is_adjoint_weight_basis * first_threshold_lower_bound ^ 7) := by
            rw [mul_pow, pow_succ singleton_height_bound_iff 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ eventually_zero_of_wronskian_eq_zero ^ 6 * (singleton_height_bound_iff * is_adjoint_weight_basis * first_threshold_lower_bound ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
    · right; refine lt_of_not_ge fun hc => ?_
      refine absurd h23 (not_lt.mpr ((mul_le_mul_iff_right₀ p0).mp ?_))
      calc eventually_zero_of_wronskian_eq_zero ^ 6 * (eventually_zero_of_wronskian_eq_zero * is_adjoint_weight_basis * h_loc_13107 ^ 7) = is_adjoint_weight_basis * (eventually_zero_of_wronskian_eq_zero * h_loc_13107) ^ 7 := by
            rw [mul_pow, pow_succ eventually_zero_of_wronskian_eq_zero 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ is_adjoint_weight_basis * (polynomial_differentiation_condition_1 * h_le_3729) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = polynomial_differentiation_condition_1 ^ 6 * (polynomial_differentiation_condition_1 * is_adjoint_weight_basis * h_le_3729 ^ 7) := by
            rw [mul_pow, pow_succ polynomial_differentiation_condition_1 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ eventually_zero_of_wronskian_eq_zero ^ 6 * (polynomial_differentiation_condition_1 * is_adjoint_weight_basis * h_le_3729 ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
  have spe_100 : is_adjoint_weight_basis < singleton_height_bound_iff ∨ is_adjoint_weight_basis < polynomial_differentiation_condition_1 := by
    rcases le_max_iff.mp s0 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      refine absurd hei_103 (not_lt.mpr ((mul_le_mul_iff_right₀ projection_eq_of_bracket_eq_zero).mp ?_))
      calc is_adjoint_weight_basis ^ 6 * (eventually_zero_of_wronskian_eq_zero * is_adjoint_weight_basis * h_loc_13107 ^ 7) = eventually_zero_of_wronskian_eq_zero * (is_adjoint_weight_basis * h_loc_13107) ^ 7 := by
            rw [mul_pow, pow_succ is_adjoint_weight_basis 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ eventually_zero_of_wronskian_eq_zero * (singleton_height_bound_iff * h_ne_zero_217) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = singleton_height_bound_iff ^ 6 * (eventually_zero_of_wronskian_eq_zero * singleton_height_bound_iff * h_ne_zero_217 ^ 7) := by
            rw [mul_pow, pow_succ singleton_height_bound_iff 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ is_adjoint_weight_basis ^ 6 * (eventually_zero_of_wronskian_eq_zero * singleton_height_bound_iff * h_ne_zero_217 ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
    · right; refine lt_of_not_ge fun hc => ?_
      refine absurd h_ne_143 (not_lt.mpr ((mul_le_mul_iff_right₀ projection_eq_of_bracket_eq_zero).mp ?_))
      calc is_adjoint_weight_basis ^ 6 * (eventually_zero_of_wronskian_eq_zero * is_adjoint_weight_basis * h_loc_13107 ^ 7) = eventually_zero_of_wronskian_eq_zero * (is_adjoint_weight_basis * h_loc_13107) ^ 7 := by
            rw [mul_pow, pow_succ is_adjoint_weight_basis 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ eventually_zero_of_wronskian_eq_zero * (polynomial_differentiation_condition_1 * h_loc_12842) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = polynomial_differentiation_condition_1 ^ 6 * (eventually_zero_of_wronskian_eq_zero * polynomial_differentiation_condition_1 * h_loc_12842 ^ 7) := by
            rw [mul_pow, pow_succ polynomial_differentiation_condition_1 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ is_adjoint_weight_basis ^ 6 * (eventually_zero_of_wronskian_eq_zero * polynomial_differentiation_condition_1 * h_loc_12842 ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
  rcases e0 with a | a <;> rcases e1 with b | b <;> rcases e2 with c | c <;>
    rcases spe_100 with d | d <;> order

theorem pair_norm_swap_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (k : Fin 3) :
    o153732 D w (mul_eq_map_inv_of_inv_eq k u) = max (pp D w u (swap 1 k.succ 0) (swap 1 k.succ 1))
      (pp D w u (swap 1 k.succ 2) (swap 1 k.succ 3)) := by
  unfold o153732 mul_eq_map_inv_of_inv_eq
  rw [pair_weight_comp_perm_1, pair_weight_comp_perm_1]

theorem pair_dominance_constraint {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : Com_101 D u) (a b c d : Fin 4)
    (h1 : pp D w u a b < pp D w u a d) (h2 : pp D w u a c < pp D w u a d)
    (h3 : pp D w u b d < pp D w u a d) (h4 : pp D w u c d < pp D w u a d)
    (hs : u a + u b + u c + u d = 0) : False := by
  have eva_108 := hu.ne
  have hN : 0 < n746359 w u ^ 2 := by
    refine zero_lt_iff.mpr (pow_ne_zero _ fun h => eva_108 a ?_)
    have hle : w (u a) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ a)
    rw [h] at hle
    exact (Valuation.zero_iff w).mp (le_antisymm hle zero_le)
  have q : ∀ i j, pp D w u i j =
      w (u i) * w (u j) * w (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u j)) ^ 7 / n746359 w u ^ 2 := fun i j => by
    rw [weighted_log_deriv_difference_1 D w u i j (eva_108 i) (eva_108 j)]
    simp only [map_mul, map_pow]
  rw [q, q, div_lt_div_iff_of_pos_right hN] at h1 h2 h3 h4
  have hx : ∀ i, D (u i) = u i * exists_integral_adjoint_separator D (u i) := fun i => by
    unfold exists_integral_adjoint_separator
    field_simp [eva_108 i]
  have hD : u a * exists_integral_adjoint_separator D (u a) + u b * exists_integral_adjoint_separator D (u b) + u c * exists_integral_adjoint_separator D (u c) + u d * exists_integral_adjoint_separator D (u d) = 0 := by
    rw [← hx, ← hx, ← hx, ← hx, ← map_add, ← map_add, ← map_add, hs, map_zero]
  have t1 : w (exists_integral_adjoint_separator D (u a) - exists_integral_adjoint_separator D (u d)) ≤
      max (w (exists_integral_adjoint_separator D (u a) - exists_integral_adjoint_separator D (u b))) (w (exists_integral_adjoint_separator D (u b) - exists_integral_adjoint_separator D (u d))) := by
    rw [show exists_integral_adjoint_separator D (u a) - exists_integral_adjoint_separator D (u d) = (exists_integral_adjoint_separator D (u a) - exists_integral_adjoint_separator D (u b)) + (exists_integral_adjoint_separator D (u b) - exists_integral_adjoint_separator D (u d)) by
      ring]
    exact Valuation.map_add _ _ _
  have t2 : w (exists_integral_adjoint_separator D (u a) - exists_integral_adjoint_separator D (u d)) ≤
      max (w (exists_integral_adjoint_separator D (u a) - exists_integral_adjoint_separator D (u c))) (w (exists_integral_adjoint_separator D (u c) - exists_integral_adjoint_separator D (u d))) := by
    rw [show exists_integral_adjoint_separator D (u a) - exists_integral_adjoint_separator D (u d) = (exists_integral_adjoint_separator D (u a) - exists_integral_adjoint_separator D (u c)) + (exists_integral_adjoint_separator D (u c) - exists_integral_adjoint_separator D (u d)) by
      ring]
    exact Valuation.map_add _ _ _
  have mul_vec_eq_zero_of_det_ne_zero : w (u a) * w (exists_integral_adjoint_separator D (u a) - exists_integral_adjoint_separator D (u d)) ≤
      max (w (u b) * w (exists_integral_adjoint_separator D (u b) - exists_integral_adjoint_separator D (u d))) (w (u c) * w (exists_integral_adjoint_separator D (u c) - exists_integral_adjoint_separator D (u d))) := by
    have e : u a * (exists_integral_adjoint_separator D (u a) - exists_integral_adjoint_separator D (u d)) =
        -(u b * (exists_integral_adjoint_separator D (u b) - exists_integral_adjoint_separator D (u d))) + -(u c * (exists_integral_adjoint_separator D (u c) - exists_integral_adjoint_separator D (u d))) := by
      linear_combination hD - exists_integral_adjoint_separator D (u d) * hs
    rw [← map_mul, ← map_mul, ← map_mul, e]
    refine le_trans (Valuation.map_add _ _ _) ?_
    rw [Valuation.map_neg, Valuation.map_neg]
  have s0 : w (u d) * w (exists_integral_adjoint_separator D (u a) - exists_integral_adjoint_separator D (u d)) ≤
      max (w (u b) * w (exists_integral_adjoint_separator D (u a) - exists_integral_adjoint_separator D (u b))) (w (u c) * w (exists_integral_adjoint_separator D (u a) - exists_integral_adjoint_separator D (u c))) := by
    have e : u d * (exists_integral_adjoint_separator D (u a) - exists_integral_adjoint_separator D (u d)) =
        -(u b * (exists_integral_adjoint_separator D (u a) - exists_integral_adjoint_separator D (u b))) + -(u c * (exists_integral_adjoint_separator D (u a) - exists_integral_adjoint_separator D (u c))) := by
      linear_combination exists_integral_adjoint_separator D (u a) * hs - hD
    rw [← map_mul, ← map_mul, ← map_mul, e]
    refine le_trans (Valuation.map_add _ _ _) ?_
    rw [Valuation.map_neg, Valuation.map_neg]
  exact product_threshold_estimate (w (u a)) (w (u b)) (w (u c)) (w (u d)) _ _ _ _ _
    ((Valuation.ne_zero_iff w).mpr (eva_108 a)) ((Valuation.ne_zero_iff w).mpr (eva_108 d))
    t1 t2 mul_vec_eq_zero_of_det_ne_zero s0 h1 h2 h3 h4

theorem four_term_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : Com_101 D u) (a b c d : Fin 4)
    (szp_100 : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d) (hs : u a + u b + u c + u d = 0)
    (c1 c2 : Fin 4) (h1 : pp D w u a c < pp D w u c1 c2) (h2 : pp D w u a d < pp D w u c1 c2)
    (h3 : pp D w u b c < pp D w u c1 c2) (h4 : pp D w u b d < pp D w u c1 c2) : False := by
  rcases szp_100 c1 with e | e | e | e <;> rcases szp_100 c2 with e' | e' | e' | e' <;>
    rw [e, e'] at h1 h2 h3 h4 <;>
    first
      | (rw [pair_weight_self_1] at h1; exact absurd h1 (not_lt.mpr zero_le))
      | exact absurd h1 (lt_irrefl _)
      | exact absurd h2 (lt_irrefl _)
      | exact absurd h3 (lt_irrefl _)
      | exact absurd h4 (lt_irrefl _)
      | exact absurd h1 (by rw [pp_comm_4 D w u]; exact lt_irrefl _)
      | exact absurd h2 (by rw [pp_comm_4 D w u]; exact lt_irrefl _)
      | exact absurd h3 (by rw [pp_comm_4 D w u]; exact lt_irrefl _)
      | exact absurd h4 (by rw [pp_comm_4 D w u]; exact lt_irrefl _)
      | exact pair_dominance_constraint D w u hu a c d b h1 h2 (by rw [pp_comm_4 D w u c b]; exact h3)
          (by rw [pp_comm_4 D w u d b]; exact h4) (by linear_combination hs)
      | exact pair_dominance_constraint D w u hu b c d a h3 h4 (by rw [pp_comm_4 D w u c a]; exact h1)
          (by rw [pp_comm_4 D w u d a]; exact h2) (by linear_combination hs)
      | exact pair_dominance_constraint D w u hu c a b d (by rw [pp_comm_4 D w u c a]; exact h1)
          (by rw [pp_comm_4 D w u c b]; exact h3) h2 h4 (by linear_combination hs)
      | exact pair_dominance_constraint D w u hu d a b c (by rw [pp_comm_4 D w u d a]; exact h2)
          (by rw [pp_comm_4 D w u d b]; exact h4) h1 h3 (by linear_combination hs)

theorem pair_gap_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : Com_101 D u) (i j : Fin 3)
    (hi : o153732 D w (mul_eq_map_inv_of_inv_eq i u) < f670928 D w u) (hj : o153732 D w (mul_eq_map_inv_of_inv_eq j u) < f670928 D w u) : i = j := by
  by_contra hij
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hep : f670928 D w u = pp D w u c.1 c.2 := hc
  rw [hep, pair_norm_swap_formula, max_lt_iff] at hi hj
  obtain ⟨hi1, norm_inv_two_mul_i_le_one⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp [Equiv.swap_apply_def] at hi1 norm_inv_two_mul_i_le_one hj1 hj2
  · exact four_term_sum_bound D w u hu 0 3 2 1 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      (by rw [pp_comm_4 D w u 3 2]; exact norm_inv_two_mul_i_le_one)
      (by rw [pp_comm_4 D w u 3 1]; exact hj2)
  · exact four_term_sum_bound D w u hu 0 2 1 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      hj2
      norm_inv_two_mul_i_le_one
  · exact four_term_sum_bound D w u hu 0 3 2 1 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      (by rw [pp_comm_4 D w u 3 2]; exact hj2)
      (by rw [pp_comm_4 D w u 3 1]; exact norm_inv_two_mul_i_le_one)
  · exact four_term_sum_bound D w u hu 0 1 2 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      (by rw [pp_comm_4 D w u 1 2]; exact hj2)
      norm_inv_two_mul_i_le_one
  · exact four_term_sum_bound D w u hu 0 2 1 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      norm_inv_two_mul_i_le_one
      hj2
  · exact four_term_sum_bound D w u hu 0 1 2 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      (by rw [pp_comm_4 D w u 1 2]; exact norm_inv_two_mul_i_le_one)
      hj2

theorem log_deriv_inv {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : exists_integral_adjoint_separator D g⁻¹ = -exists_integral_adjoint_separator D g := by
  by_cases hg : g = 0
  · simp [exists_integral_adjoint_separator, hg]
  · unfold exists_integral_adjoint_separator
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem pair_weight_comm_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    w_arith.LevelSeven_1.pp D w u i j = w_arith.LevelSeven_1.pp D w u j i := by
  unfold w_arith.LevelSeven_1.pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], log_deriv_inv, neg_pow,
    show (-1 : F) ^ 7 = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg, mul_comm (u j)]

theorem norm_perm_invariant {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : w_arith.PolyValuations.n746359 w (u ∘ σ) = w_arith.PolyValuations.n746359 w u := by
  unfold w_arith.PolyValuations.n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem pair_value_comp_perm_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i j : Fin 4) : w_arith.LevelSeven_1.pp D w (u ∘ σ) i j = w_arith.LevelSeven_1.pp D w u (σ i) (σ j) := by
  unfold w_arith.LevelSeven_1.pp
  rw [norm_perm_invariant]
  rfl

theorem level_seven_perm_invariant {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    w_arith.LevelSeven_1.f670928 D w (u ∘ σ) = w_arith.LevelSeven_1.f670928 D w u := by
  unfold w_arith.LevelSeven_1.f670928
  simp only [pair_value_comp_perm_2]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

def index_quadruple_relation (a b c d a' b' c' d' : Fin 4) : Prop :=
  (((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) ∧ ((c = c' ∧ d = d') ∨ (c = d' ∧ d = c'))) ∨
  (((a = c' ∧ b = d') ∨ (a = d' ∧ b = c')) ∧ ((c = a' ∧ d = b') ∨ (c = b' ∧ d = a')))

theorem pair_max_of_partition {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (a b c d a' b' c' d' : Fin 4)
    (h : index_quadruple_relation a b c d a' b' c' d') :
    max (w_arith.LevelSeven_1.pp D w u a b) (w_arith.LevelSeven_1.pp D w u c d) =
      max (w_arith.LevelSeven_1.pp D w u a' b') (w_arith.LevelSeven_1.pp D w u c' d') := by
  rcases h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [pair_weight_comm_5 D w u, max_comm]

theorem swap_tuple_entries : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ i : Fin 3, ∃ j : Fin 3, index_quadruple_relation
      (![a, b, c, d] (Equiv.swap 1 i.succ 0)) (![a, b, c, d] (Equiv.swap 1 i.succ 1))
      (![a, b, c, d] (Equiv.swap 1 i.succ 2)) (![a, b, c, d] (Equiv.swap 1 i.succ 3))
      (Equiv.swap 1 j.succ 0) (Equiv.swap 1 j.succ 1) (Equiv.swap 1 j.succ 2)
      (Equiv.swap 1 j.succ 3) := by
  unfold index_quadruple_relation
  decide

theorem permuted_coordinate_weight {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i : Fin 3) : ∃ j : Fin 3,
      w_arith.LevelSeven_1.o153732 D w (w_arith.PolyValuations.mul_eq_map_inv_of_inv_eq i (u ∘ σ)) =
        w_arith.LevelSeven_1.o153732 D w (w_arith.PolyValuations.mul_eq_map_inv_of_inv_eq j u) := by
  have hf : (σ : Fin 4 → Fin 4) = ![σ 0, σ 1, σ 2, σ 3] := by
    funext k
    fin_cases k <;> rfl
  have hd : ∀ k l : Fin 4, k ≠ l → σ k ≠ σ l := fun k l h => σ.injective.ne h
  obtain ⟨j, hj⟩ := swap_tuple_entries (σ 0) (σ 1) (σ 2) (σ 3) (hd 0 1 (by decide))
    (hd 0 2 (by decide)) (hd 0 3 (by decide)) (hd 1 2 (by decide)) (hd 1 3 (by decide))
    (hd 2 3 (by decide)) i
  refine ⟨j, ?_⟩
  rw [← hf] at hj
  unfold w_arith.LevelSeven_1.o153732 w_arith.PolyValuations.mul_eq_map_inv_of_inv_eq
  rw [pair_value_comp_perm_2 D w (u ∘ σ) (Equiv.swap 1 i.succ) 0 1,
    pair_value_comp_perm_2 D w (u ∘ σ) (Equiv.swap 1 i.succ) 2 3, pair_value_comp_perm_2 D w u σ,
    pair_value_comp_perm_2 D w u σ, pair_value_comp_perm_2 D w u (Equiv.swap 1 j.succ) 0 1,
    pair_value_comp_perm_2 D w u (Equiv.swap 1 j.succ) 2 3]
  exact pair_max_of_partition D w u _ _ _ _ _ _ _ _ hj

theorem valuation_invariants_perm {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    f670928 D w (u ∘ σ) = f670928 D w u ∧ (exists_transformed_value_lt_threshold D w (u ∘ σ) ↔ exists_transformed_value_lt_threshold D w u) ∧ (Com_101 D u → Com_101 D (u ∘ σ)) := by
  refine ⟨level_seven_perm_invariant D w u σ, ?_, ?_⟩
  · constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := permuted_coordinate_weight D w u σ i
      refine ⟨j, ?_⟩
      rw [← hj, ← level_seven_perm_invariant D w u σ]
      exact hi
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := permuted_coordinate_weight D w (u ∘ σ) σ⁻¹ i
      have hlo_120 : (u ∘ σ) ∘ ⇑σ⁻¹ = u := by
        funext k
        simp
      rw [hlo_120] at hj
      refine ⟨j, ?_⟩
      rw [← hj, level_seven_perm_invariant D w u σ]
      exact hi
  · intro hu
    refine ⟨?_, fun i => hu.ne (σ i), fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij), ?_⟩
    · rw [← hu.eq]
      exact Equiv.sum_comp σ u
    · obtain ⟨i, j, h⟩ := hu.mat_109
      exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem symbol_log_deriv_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * exists_integral_adjoint_separator D h - δ h / h * exists_integral_adjoint_separator D g := by
  unfold symbol exists_integral_adjoint_separator
  field_simp

theorem log_deriv_div_eq_sub_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem log_product_error_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have hgh : g * h ≠ 0 := mul_ne_zero hg hh
  have key : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hw0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr hgh
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw0), map_mul]
  simpa only [Nat.cast_ofNat] using hap.mul g h

theorem valuation_half_le_one {F : Type} [Field F] (w : Valuation F Γ) (e : F) (he : w e ≤ w 2) :
    w (e / 2) ≤ 1 := by
  rw [map_div₀]
  exact div_le_of_le_mul₀ zero_le zero_le (by rwa [one_mul])


theorem three_term_symbol_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (a b c : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (sec_103 D δ (a / c) (b / c) - sec_103 D δ (b / a) (c / a)) ≤
      max (w (exists_integral_adjoint_separator D (a / b))) (max (w (exists_integral_adjoint_separator D (b / c))) (w (exists_integral_adjoint_separator D (c / a)))) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have E : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 :=
    fun g h hg hh => log_product_error_le w δ hap g h hg hh
  have e1 := E (a / c) c (div_ne_zero ha hc) hc
  have e2 := E (b / c) c (div_ne_zero hb hc) hc
  have spe_100 := E (b / a) a (div_ne_zero hb ha) ha
  have finite_prime_condition_of_max_valuation_diff := E (c / a) a (div_ne_zero hc ha) ha
  have bracket_quadratic_form_le : a / c * c = a := by field_simp
  have definable_formula_exists_arrays : b / c * c = b := by field_simp
  have eva_104 : b / a * a = b := by field_simp
  have definable_exists_finite_coefficient_data : c / a * a = c := by field_simp
  rw [bracket_quadratic_form_le] at e1
  rw [definable_formula_exists_arrays] at e2
  rw [eva_104] at spe_100
  rw [definable_exists_finite_coefficient_data] at finite_prime_condition_of_max_valuation_diff
  obtain ⟨decode_assignment, number_field_polynomial_4, e1⟩ : ∃ x, x = δ a / a - δ (a / c) / (a / c) - δ c / c ∧ w x ≤ w 2 :=
    ⟨_, rfl, e1⟩
  obtain ⟨E2, double_block_equiv_1, e2⟩ : ∃ x, x = δ b / b - δ (b / c) / (b / c) - δ c / c ∧ w x ≤ w 2 :=
    ⟨_, rfl, e2⟩
  obtain ⟨indexed_polynomial_row, specialize_rename_eq_aeval, spe_100⟩ : ∃ x, x = δ b / b - δ (b / a) / (b / a) - δ a / a ∧ w x ≤ w 2 :=
    ⟨_, rfl, spe_100⟩
  obtain ⟨finitary_prime_condition, submodule_criterion_eq, finite_prime_condition_of_max_valuation_diff⟩ : ∃ x, x = δ c / c - δ (c / a) / (c / a) - δ a / a ∧ w x ≤ w 2 :=
    ⟨_, rfl, finite_prime_condition_of_max_valuation_diff⟩
  have key : sec_103 D δ (a / c) (b / c) - sec_103 D δ (b / a) (c / a) =
      -decode_assignment / 2 * exists_integral_adjoint_separator D (b / c) + (indexed_polynomial_row - E2) / 2 * exists_integral_adjoint_separator D (c / a) + finitary_prime_condition / 2 * exists_integral_adjoint_separator D (a / b) := by
    unfold sec_103
    rw [symbol_log_deriv_formula D δ _ _ (div_ne_zero ha hc) (div_ne_zero hb hc),
      symbol_log_deriv_formula D δ _ _ (div_ne_zero hb ha) (div_ne_zero hc ha),
      log_deriv_div_eq_sub_2 D a c ha hc, log_deriv_div_eq_sub_2 D b c hb hc,
      log_deriv_div_eq_sub_2 D b a hb ha, log_deriv_div_eq_sub_2 D c a hc ha,
      log_deriv_div_eq_sub_2 D a b ha hb, number_field_polynomial_4, double_block_equiv_1, specialize_rename_eq_aeval, submodule_criterion_eq]
    ring
  have hb1 : w (-decode_assignment / 2) ≤ 1 := by
    rw [neg_div, Valuation.map_neg]
    exact valuation_half_le_one w decode_assignment e1
  have hb2 : w ((indexed_polynomial_row - E2) / 2) ≤ 1 :=
    valuation_half_le_one w _ ((Valuation.map_sub w _ _).trans (max_le spe_100 e2))
  have h_mem_2364 : w (finitary_prime_condition / 2) ≤ 1 := valuation_half_le_one w finitary_prime_condition finite_prime_condition_of_max_valuation_diff
  rw [key]
  refine (Valuation.map_add w _ _).trans
    (max_le ((Valuation.map_add w _ _).trans (max_le ?_ ?_)) ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hb1).trans (le_max_of_le_right (le_max_left _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hb2).trans (le_max_of_le_right (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' h_mem_2364).trans (le_max_left _ _)

theorem max_weighted_pow_congr (E A B X Y m : Γ) (hX : X ≤ max Y m) (hY : Y ≤ max X m)
    (hm : A * m ^ 7 / B ≤ E) : max E (A * X ^ 7 / B) = max E (A * Y ^ 7 / B) := by
  have mono : ∀ s t : Γ, s ≤ t → A * s ^ 7 / B ≤ A * t ^ 7 / B := by
    intro s t h
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) le_rfl
  have key : ∀ s t : Γ, s ≤ max t m → A * s ^ 7 / B ≤ max E (A * t ^ 7 / B) := by
    intro s t h
    have h' := mono _ _ h
    rcases max_choice t m with hc | hc <;> rw [hc] at h'
    · exact le_trans h' (le_max_right _ _)
    · exact le_trans h' (le_trans hm (le_max_left _ _))
  exact le_antisymm (max_le (le_max_left _ _) (key X Y hX)) (max_le (le_max_left _ _) (key Y X hY))

theorem automorphy_factor_skew {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : sec_103 D δ g h = -sec_103 D δ h g := by
  unfold w_arith.LevelSeven_1.sec_103 w_arith.PolyValuations.symbol
  ring

theorem norm_reindex {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : n746359 w (u ∘ π) = n746359 w u := by
  unfold w_arith.PolyValuations.n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem permuted_product_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : jacobian_matrix_identity D w δ (u ∘ π) =
      w ((∏ i, u i) * sec_103 D δ (u (π 1) / u (π 3)) (u (π 2) / u (π 3)) ^ 7) / n746359 w u ^ 4 := by
  unfold w_arith.LevelSeven_1.jacobian_matrix_identity
  rw [norm_reindex]
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp π u]

theorem normalized_log_deriv_seventh_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4) (hab : a ≠ b) :
    w (∏ i, u i) * w (exists_integral_adjoint_separator D (u a / u b)) ^ 7 / n746359 w u ^ 4 ≤ f670928 D w u := by
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : n746359 w u ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact hu 0 ((Valuation.zero_iff w).mp (le_antisymm h0 zero_le))
  have hP : w (∏ i, u i) ≤ w (u a) * w (u b) * n746359 w u ^ 2 := by
    rw [map_prod]
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w (u i)) (Finset.mem_univ a),
      ← Finset.mul_prod_erase (Finset.univ.erase a) (fun i => w (u i)) hb, ← mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hc : ((Finset.univ.erase a).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => hle i
  calc w (∏ i, u i) * w (exists_integral_adjoint_separator D (u a / u b)) ^ 7 / n746359 w u ^ 4
      ≤ w (u a) * w (u b) * n746359 w u ^ 2 * w (exists_integral_adjoint_separator D (u a / u b)) ^ 7 / n746359 w u ^ 4 := by
        rw [div_eq_mul_inv _ (n746359 w u ^ 4), div_eq_mul_inv _ (n746359 w u ^ 4)]
        exact mul_le_mul' (mul_le_mul' hP le_rfl) le_rfl
    _ = n746359 w u ^ 2 * (w (u a) * w (u b) * w (exists_integral_adjoint_separator D (u a / u b)) ^ 7) /
        (n746359 w u ^ 2 * n746359 w u ^ 2) := by
        rw [← pow_add]
        ac_rfl
    _ = pp D w u a b := by
        rw [mul_div_mul_left _ _ (pow_ne_zero 2 hN)]
        unfold w_arith.LevelSeven_1.pp
        rw [map_mul, map_mul, map_pow]
    _ ≤ f670928 D w u := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (a, b))

theorem cyclic_triple_comparison {α : Type} (G : Fin 4 → Fin 4 → Fin 4 → α)
    (h1 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b a c)
    (h2 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b c a)
    (a b c m : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (parabolic_automorphism_of_scale : m ≠ a) (hmb : m ≠ b)
    (parabolic_automorphism_and_mul_inv : m ≠ c) : G a b c = G (m + 1) (m + 2) (m + 3) := by
  have mul_vec_eq_zero_of_det_ne_zero : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G c a b := fun a b c x y z =>
    (h2 a b c x y z).trans (h2 b c a y (Ne.symm z) (Ne.symm x))
  have determinant_product_equations_of_pos : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G a c b := fun a b c x y z =>
    (mul_vec_eq_zero_of_det_ne_zero a b c x y z).trans (h1 c a b (Ne.symm z) x (Ne.symm y))
  have det_102 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G c b a := fun a b c x y z =>
    (h2 a b c x y z).trans (h1 b c a y (Ne.symm z) (Ne.symm x))
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases m <;>
    first
    | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac
    | exact absurd rfl parabolic_automorphism_of_scale | exact absurd rfl hmb | exact absurd rfl parabolic_automorphism_and_mul_inv
    | rfl
    | exact h1 _ _ _ (by decide) (by decide) (by decide)
    | exact h2 _ _ _ (by decide) (by decide) (by decide)
    | exact mul_vec_eq_zero_of_det_ne_zero _ _ _ (by decide) (by decide) (by decide)
    | exact determinant_product_equations_of_pos _ _ _ (by decide) (by decide) (by decide)
    | exact det_102 _ _ _ (by decide) (by decide) (by decide)

theorem automorphy_ratio_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 → w (sec_103 D δ (a / c) (b / c) - sec_103 D δ (b / a) (c / a)) ≤
      max (w (exists_integral_adjoint_separator D (a / b))) (max (w (exists_integral_adjoint_separator D (b / c))) (w (exists_integral_adjoint_separator D (c / a)))))
    (hu : Com_101 D u) (σ : Equiv.Perm (Fin 4)) (hep : f670928 D w (u ∘ σ) = f670928 D w u)
    (hz : ¬ exists_transformed_value_lt_threshold D w u) (hz' : ¬ exists_transformed_value_lt_threshold D w (u ∘ σ)) : arithmetic_compatibility_of_three_comparisons D w δ (u ∘ σ) = arithmetic_compatibility_of_three_comparisons D w δ u := by
  have eva_108 := hu.ne
  let G : Fin 4 → Fin 4 → Fin 4 → Γ := fun a b c =>
    max (f670928 D w u) (w ((∏ i, u i) * sec_103 D δ (u a / u c) (u b / u c) ^ 7) / n746359 w u ^ 4)
  have h1 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b a c := by
    intro a b c _ _ _
    simp only [G]
    rw [automorphy_factor_skew D δ (u a / u c),
      show ∀ x y : F, x * (-y) ^ 7 = -(x * y ^ 7) from fun x y => by ring, Valuation.map_neg]
  have h2 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b c a := by
    intro a b c hab hbc hac
    simp only [G]
    have hd := hD (u a) (u b) (u c) (eva_108 a) (eva_108 b) (eva_108 c)
    simp only [map_mul, map_pow]
    apply max_weighted_pow_congr
    · calc w (sec_103 D δ (u a / u c) (u b / u c))
          = w (sec_103 D δ (u b / u a) (u c / u a) +
            (sec_103 D δ (u a / u c) (u b / u c) - sec_103 D δ (u b / u a) (u c / u a))) := by ring_nf
        _ ≤ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le_max le_rfl hd
    · calc w (sec_103 D δ (u b / u a) (u c / u a))
          = w (sec_103 D δ (u a / u c) (u b / u c) +
            (sec_103 D δ (u b / u a) (u c / u a) - sec_103 D δ (u a / u c) (u b / u c))) := by ring_nf
        _ ≤ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le_max le_rfl (by rw [Valuation.map_sub_swap]; exact hd)
    · rcases max_choice (w (exists_integral_adjoint_separator D (u a / u b))) (max (w (exists_integral_adjoint_separator D (u b / u c))) (w (exists_integral_adjoint_separator D (u c / u a))))
        with hc | hc <;> rw [hc]
      · exact normalized_log_deriv_seventh_bound D w u eva_108 a b hab
      · rcases max_choice (w (exists_integral_adjoint_separator D (u b / u c))) (w (exists_integral_adjoint_separator D (u c / u a))) with hc' | hc' <;> rw [hc']
        · exact normalized_log_deriv_seventh_bound D w u eva_108 b c hbc
        · exact normalized_log_deriv_seventh_bound D w u eva_108 c a (Ne.symm hac)
  have hG : ∀ π : Equiv.Perm (Fin 4),
      max (f670928 D w u) (jacobian_matrix_identity D w δ (u ∘ π)) = G (π 0 + 1) (π 0 + 2) (π 0 + 3) := by
    intro π
    rw [permuted_product_formula]
    exact cyclic_triple_comparison G h1 h2 (π 1) (π 2) (π 3) (π 0) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide))
  have hK : ∀ π ρ : Equiv.Perm (Fin 4), π 0 = ρ 0 →
      max (f670928 D w u) (jacobian_matrix_identity D w δ (u ∘ π)) = max (f670928 D w u) (jacobian_matrix_identity D w δ (u ∘ ρ)) := by
    intro π ρ h
    rw [hG π, hG ρ, h]
  have hle : ∀ σ₁ σ₂ : Equiv.Perm (Fin 4),
      max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ ((u ∘ σ₁) ∘ Equiv.swap 0 k)) ≤
        max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ ((u ∘ σ₂) ∘ Equiv.swap 0 k)) := by
    intro σ₁ σ₂
    refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    calc jacobian_matrix_identity D w δ ((u ∘ σ₁) ∘ Equiv.swap 0 k)
        ≤ max (f670928 D w u) (jacobian_matrix_identity D w δ (u ∘ ⇑(σ₁ * Equiv.swap 0 k))) := le_max_right _ _
      _ = max (f670928 D w u) (jacobian_matrix_identity D w δ (u ∘ ⇑(σ₂ * Equiv.swap 0 (σ₂.symm (σ₁ k))))) :=
          hK _ _ (by simp [Equiv.Perm.mul_apply])
      _ ≤ _ := max_le_max le_rfl
          (Finset.le_sup (f := fun k => jacobian_matrix_identity D w δ ((u ∘ σ₂) ∘ Equiv.swap 0 k))
            (Finset.mem_univ (σ₂.symm (σ₁ k))))
  unfold w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons
  rw [dite_eq_right_of_eq_false (eq_false hz'), dite_eq_right_of_eq_false (eq_false hz), hep]
  congr 1
  exact le_antisymm (hle σ 1) (hle 1 σ)

theorem pair_value_symm_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    pp D w v i j = pp D w v j i := by
  unfold pp
  congr 1
  have hinv : v j / v i = (v i / v j)⁻¹ := by rw [inv_div]
  have hom : ∀ x : F, exists_integral_adjoint_separator D x⁻¹ = -exists_integral_adjoint_separator D x := by
    intro x
    by_cases hx : x = 0
    · simp [exists_integral_adjoint_separator, hx]
    · unfold exists_integral_adjoint_separator
      rw [Derivation.leibniz_inv, smul_eq_mul]
      field_simp
  rw [hinv, hom]
  have hneg : v j * v i * (-exists_integral_adjoint_separator D (v i / v j)) ^ 7 = -(v i * v j * exists_integral_adjoint_separator D (v i / v j) ^ 7) := by ring
  rw [hneg, Valuation.map_neg]

theorem norm_permute {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : n746359 w (v ∘ π) = n746359 w v := by
  unfold n746359
  calc (Finset.univ.sup fun i => w ((v ∘ π) i))
      = (Finset.univ.map π.toEmbedding).sup (fun i => w (v i)) := by rw [Finset.sup_map]; rfl
    _ = Finset.univ.sup (fun i => w (v i)) := by rw [Finset.univ_map_equiv_to_embedding]

theorem pair_value_comp_perm {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ π) i j = pp D w v (π i) (π j) := by
  unfold pp
  rw [norm_permute]
  rfl

theorem pair_value_eq_of_unordered_eq {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (a b x y : Fin 4)
    (h : a = x ∧ b = y ∨ a = y ∧ b = x) : pp D w v a b = pp D w v x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact pair_value_symm_2 D w v _ _

theorem exists_swap_decomposition : ∀ π : Equiv.Perm (Fin 4),
    ((π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)) →
    ∃ l ∈ ([[], [0], [1], [0, 1], [2], [2, 0], [2, 1], [2, 0, 1]] : List (List (Fin 3))),
      (l.map ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3]).prod = π := by
  decide

theorem permutation_pair_cases : ∀ π : Equiv.Perm (Fin 4),
    ¬ ((π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)) →
    ((π 0 = 0 ∧ π 1 = 2 ∨ π 0 = 2 ∧ π 1 = 0) ∧ (π 2 = 1 ∧ π 3 = 3 ∨ π 2 = 3 ∧ π 3 = 1)) ∨
    ((π 0 = 1 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 1) ∧ (π 2 = 0 ∧ π 3 = 2 ∨ π 2 = 2 ∧ π 3 = 0)) ∨
    ((π 0 = 0 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 0) ∧ (π 2 = 2 ∧ π 3 = 1 ∨ π 2 = 1 ∧ π 3 = 2)) ∨
    ((π 0 = 2 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 2) ∧ (π 2 = 0 ∧ π 3 = 3 ∨ π 2 = 3 ∧ π 3 = 0)) := by
  decide

theorem pair_norm_cases {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) :
    o153732 D w (mul_eq_map_inv_of_inv_eq 0 v) = o153732 D w v ∧ o153732 D w (mul_eq_map_inv_of_inv_eq 1 v) = max (pp D w v 0 2) (pp D w v 1 3) ∧
      o153732 D w (mul_eq_map_inv_of_inv_eq 2 v) = max (pp D w v 0 3) (pp D w v 2 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : mul_eq_map_inv_of_inv_eq 0 v = v := by
      funext x
      simp [mul_eq_map_inv_of_inv_eq]
    rw [h]
  · show max (pp D w (v ∘ Equiv.swap 1 2) 0 1) (pp D w (v ∘ Equiv.swap 1 2) 2 3) = _
    rw [pair_value_comp_perm, pair_value_comp_perm]
    simp [Equiv.swap_apply_def]
  · show max (pp D w (v ∘ Equiv.swap 1 3) 0 1) (pp D w (v ∘ Equiv.swap 1 3) 2 3) = _
    rw [pair_value_comp_perm, pair_value_comp_perm]
    simp [Equiv.swap_apply_def]

theorem strict_product_swap_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hgen : ∀ v : Fin 4 → F, Com_101 D v → o153732 D w v < f670928 D w v →
      strict_valuation_product_bounds D w δ (v ∘ Equiv.swap 0 1) = strict_valuation_product_bounds D w δ v ∧
      strict_valuation_product_bounds D w δ (v ∘ Equiv.swap 2 3) = strict_valuation_product_bounds D w δ v ∧ strict_valuation_product_bounds D w δ (exi_116 v) = strict_valuation_product_bounds D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), f670928 D w (v ∘ τ) = f670928 D w v ∧
      (exists_transformed_value_lt_threshold D w (v ∘ τ) ↔ exists_transformed_value_lt_threshold D w v) ∧ (Com_101 D v → Com_101 D (v ∘ τ)))
    (v : Fin 4 → F) (wed_100 : Com_101 D v) (hn : o153732 D w v < f670928 D w v) (x : Fin 3) :
    Com_101 D (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) ∧
      o153732 D w (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) <
        f670928 D w (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) ∧
      strict_valuation_product_bounds D w δ (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) =
        strict_valuation_product_bounds D w δ v := by
  refine ⟨(hC v _).2.2 wed_100, ?_, ?_⟩
  · rw [(hC v _).1]
    refine lt_of_eq_of_lt ?_ hn
    unfold o153732
    rw [pair_value_comp_perm, pair_value_comp_perm]
    fin_cases x
    · simp [Equiv.swap_apply_def, pair_value_symm_2 D w v 1 0]
    · simp [Equiv.swap_apply_def, pair_value_symm_2 D w v 3 2]
    · simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply, max_comm]
  · obtain ⟨h1, h2, h3⟩ := hgen v wed_100 hn
    fin_cases x
    · exact h1
    · exact h2
    · have hac : v ∘ (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) = exi_116 v := by
        funext i
        fin_cases i <;> simp [exi_116, Equiv.swap_apply_def]
      show strict_valuation_product_bounds D w δ (v ∘ (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))) = strict_valuation_product_bounds D w δ v
      rw [hac]
      exact h3

theorem strict_product_permutation_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hgen : ∀ v : Fin 4 → F, Com_101 D v → o153732 D w v < f670928 D w v →
      strict_valuation_product_bounds D w δ (v ∘ Equiv.swap 0 1) = strict_valuation_product_bounds D w δ v ∧
      strict_valuation_product_bounds D w δ (v ∘ Equiv.swap 2 3) = strict_valuation_product_bounds D w δ v ∧ strict_valuation_product_bounds D w δ (exi_116 v) = strict_valuation_product_bounds D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), f670928 D w (v ∘ τ) = f670928 D w v ∧
      (exists_transformed_value_lt_threshold D w (v ∘ τ) ↔ exists_transformed_value_lt_threshold D w v) ∧ (Com_101 D v → Com_101 D (v ∘ τ))) :
    ∀ (l : List (Fin 3)) (v : Fin 4 → F), Com_101 D v → o153732 D w v < f670928 D w v →
      strict_valuation_product_bounds D w δ (v ∘ (l.map ![Equiv.swap 0 1, Equiv.swap 2 3,
        Equiv.swap 0 2 * Equiv.swap 1 3]).prod) = strict_valuation_product_bounds D w δ v := by
  intro l
  induction l with
  | nil => intro v _ _; simp
  | cons x l ih =>
    intro v wed_100 hn
    obtain ⟨hv', hn', hz'⟩ := strict_product_swap_bound D w δ hgen hC v wed_100 hn x
    rw [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, ← Function.comp_assoc, ih _ hv' hn', hz']

theorem generic_pair_gap_bound_1 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hB : ∀ v : Fin 4 → F, Com_101 D v → ∀ i j : Fin 3, o153732 D w (mul_eq_map_inv_of_inv_eq i v) < f670928 D w v →
      o153732 D w (mul_eq_map_inv_of_inv_eq j v) < f670928 D w v → i = j)
    (hgen : ∀ v : Fin 4 → F, Com_101 D v → o153732 D w v < f670928 D w v →
      strict_valuation_product_bounds D w δ (v ∘ Equiv.swap 0 1) = strict_valuation_product_bounds D w δ v ∧
      strict_valuation_product_bounds D w δ (v ∘ Equiv.swap 2 3) = strict_valuation_product_bounds D w δ v ∧ strict_valuation_product_bounds D w δ (exi_116 v) = strict_valuation_product_bounds D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), f670928 D w (v ∘ τ) = f670928 D w v ∧
      (exists_transformed_value_lt_threshold D w (v ∘ τ) ↔ exists_transformed_value_lt_threshold D w v) ∧ (Com_101 D v → Com_101 D (v ∘ τ)))
    (v : Fin 4 → F) (wed_100 : Com_101 D v) (hn : o153732 D w v < f670928 D w v) (π : Equiv.Perm (Fin 4))
    (hπ : o153732 D w (v ∘ π) < f670928 D w v) : strict_valuation_product_bounds D w δ (v ∘ π) = strict_valuation_product_bounds D w δ v := by
  by_cases hP : (π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)
  · obtain ⟨l, -, hl⟩ := exists_swap_decomposition π hP
    rw [← hl]
    exact strict_product_permutation_bound D w δ hgen hC l v wed_100 hn
  · exfalso
    obtain ⟨exc_101, mem_base_of_mem_dvr_localizations, height_pair_one⟩ := pair_norm_cases D w v
    have h0 : o153732 D w (mul_eq_map_inv_of_inv_eq 0 v) < f670928 D w v := by rwa [exc_101]
    have hnn : o153732 D w (v ∘ π) = max (pp D w v (π 0) (π 1)) (pp D w v (π 2) (π 3)) := by
      unfold o153732
      rw [pair_value_comp_perm, pair_value_comp_perm]
    rcases permutation_pair_cases π hP with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h1 : o153732 D w (mul_eq_map_inv_of_inv_eq 1 v) < f670928 D w v := by
        rwa [mem_base_of_mem_dvr_localizations, ← pair_value_eq_of_unordered_eq D w v _ _ _ _ ha, ← pair_value_eq_of_unordered_eq D w v _ _ _ _ hb, ← hnn]
      exact absurd (hB v wed_100 0 1 h0 h1) (by decide)
    · have h1 : o153732 D w (mul_eq_map_inv_of_inv_eq 1 v) < f670928 D w v := by
        rwa [mem_base_of_mem_dvr_localizations, ← pair_value_eq_of_unordered_eq D w v _ _ _ _ ha, ← pair_value_eq_of_unordered_eq D w v _ _ _ _ hb,
          max_comm, ← hnn]
      exact absurd (hB v wed_100 0 1 h0 h1) (by decide)
    · have h2 : o153732 D w (mul_eq_map_inv_of_inv_eq 2 v) < f670928 D w v := by
        rwa [height_pair_one, ← pair_value_eq_of_unordered_eq D w v _ _ _ _ ha, ← pair_value_eq_of_unordered_eq D w v _ _ _ _ hb, ← hnn]
      exact absurd (hB v wed_100 0 2 h0 h2) (by decide)
    · have h2 : o153732 D w (mul_eq_map_inv_of_inv_eq 2 v) < f670928 D w v := by
        rwa [height_pair_one, ← pair_value_eq_of_unordered_eq D w v _ _ _ _ ha, ← pair_value_eq_of_unordered_eq D w v _ _ _ _ hb,
          max_comm, ← hnn]
      exact absurd (hB v wed_100 0 2 h0 h2) (by decide)

theorem generic_pair_gap_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hB : ∀ v : Fin 4 → F, Com_101 D v → ∀ i j : Fin 3, o153732 D w (mul_eq_map_inv_of_inv_eq i v) < f670928 D w v →
      o153732 D w (mul_eq_map_inv_of_inv_eq j v) < f670928 D w v → i = j)
    (hgen : ∀ v : Fin 4 → F, Com_101 D v → o153732 D w v < f670928 D w v →
      strict_valuation_product_bounds D w δ (v ∘ Equiv.swap 0 1) = strict_valuation_product_bounds D w δ v ∧ strict_valuation_product_bounds D w δ (v ∘ Equiv.swap 2 3) = strict_valuation_product_bounds D w δ v ∧
      strict_valuation_product_bounds D w δ (exi_116 v) = strict_valuation_product_bounds D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), f670928 D w (v ∘ τ) = f670928 D w v ∧
      (exists_transformed_value_lt_threshold D w (v ∘ τ) ↔ exists_transformed_value_lt_threshold D w v) ∧ (Com_101 D v → Com_101 D (v ∘ τ)))
    (hu : Com_101 D u) (σ : Equiv.Perm (Fin 4)) (hz : exists_transformed_value_lt_threshold D w u) (hz' : exists_transformed_value_lt_threshold D w (u ∘ σ)) :
    arithmetic_compatibility_of_three_comparisons D w δ (u ∘ σ) = arithmetic_compatibility_of_three_comparisons D w δ u := by
  rw [arithmetic_compatibility_of_three_comparisons, arithmetic_compatibility_of_three_comparisons, dif_pos hz', dif_pos hz]
  have hep : ∀ (a : Fin 4 → F) (i : Fin 3), f670928 D w (mul_eq_map_inv_of_inv_eq i a) = f670928 D w a :=
    fun a i => (hC a (Equiv.swap 1 i.succ)).1
  have wed_100 : Com_101 D (mul_eq_map_inv_of_inv_eq hz.choose u) := (hC u (Equiv.swap 1 hz.choose.succ)).2.2 hu
  have hn : o153732 D w (mul_eq_map_inv_of_inv_eq hz.choose u) < f670928 D w (mul_eq_map_inv_of_inv_eq hz.choose u) := by
    rw [hep]
    exact hz.choose_spec
  have heq : mul_eq_map_inv_of_inv_eq hz'.choose (u ∘ σ) =
      mul_eq_map_inv_of_inv_eq hz.choose u ∘ (Equiv.swap 1 hz.choose.succ * σ * Equiv.swap 1 hz'.choose.succ) := by
    funext x
    simp [mul_eq_map_inv_of_inv_eq]
  rw [heq]
  refine generic_pair_gap_bound_1 D w δ hB hgen hC _ wed_100 hn _ ?_
  rw [← heq, hep]
  exact lt_of_lt_of_eq hz'.choose_spec (hC u σ).1

theorem log_deriv_quotient {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : exists_integral_adjoint_separator D (g / h) = exists_integral_adjoint_separator D g - exists_integral_adjoint_separator D h := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem log_deriv_inverse_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : exists_integral_adjoint_separator D g⁻¹ = - exists_integral_adjoint_separator D g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp [exists_integral_adjoint_separator]
  · unfold exists_integral_adjoint_separator
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem automorphy_factor_antisymm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : sec_103 D δ g h = - sec_103 D δ h g := by
  unfold sec_103 symbol
  rw [mul_comm h g]
  ring

theorem max_valuation_eq_of_add_le {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {e : Γ}
    (h : w (a + b) ≤ e) : max (w a) e = max (w b) e := by
  have key : ∀ x y : F, w (x + y) ≤ e → w x ≤ max (w y) e := by
    intro x y hxy
    calc w x = w ((x + y) + -y) := by rw [add_neg_cancel_right]
      _ ≤ max (w (x + y)) (w (-y)) := w.map_add _ _
      _ ≤ max (w y) e := by
        rw [Valuation.map_neg]; exact max_le (le_max_of_le_right hxy) (le_max_left _ _)
  have h' : w (b + a) ≤ e := by rwa [add_comm]
  exact le_antisymm (max_le (key a b h) (le_max_right _ _)) (max_le (key b a h') (le_max_right _ _))

theorem max_valuation_eq_of_sub_le {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {e : Γ}
    (h : w (a - b) ≤ e) : max (w a) e = max (w b) e := by
  have := max_valuation_eq_of_add_le w (a := a) (b := -b) (e := e) (by rwa [← sub_eq_add_neg])
  rwa [Valuation.map_neg] at this

theorem max_eq_of_mul_max_eq {x y e c : Γ} (hc : c ≠ 0)
    (h : max (c * x) (c * e) = max (c * y) (c * e)) : max x e = max y e := by
  rw [← mul_max, ← mul_max] at h
  exact mul_left_cancel₀ hc h

theorem max_eq_of_larger_threshold {x y e1 e : Γ} (h : max x e1 = max y e1) (he : e1 ≤ e) :
    max x e = max y e := by
  calc max x e = max (max x e1) e := by rw [max_assoc, max_eq_right he]
    _ = max (max y e1) e := by rw [h]
    _ = max y e := by rw [max_assoc, max_eq_right he]

theorem map_max_eq_of_monotone {x y e : Γ} (f : Γ → Γ) (hf : Monotone f) (h : max x e = max y e) :
    max (f x) (f e) = max (f y) (f e) := by
  rw [← hf.map_max, ← hf.map_max, h]

theorem max_mixed_power_identity (T s e n J J' : Γ) (hn : n ≤ e) (hT : (s * e) ^ 14 ≤ T)
    (blo_104 : max J (max (s * e) n) = max J' (max (s * e) n)) :
    max (max ((e * n) ^ 7) T) (max ((s * e) ^ 6 * J ^ 8) (J ^ 14)) =
      max (max ((e * n) ^ 7) T) (max ((s * e) ^ 6 * J' ^ 8) (J' ^ 14)) := by
  set m := max (s * e) n with hm
  have h_le_5292 : m ^ 14 ≤ max ((e * n) ^ 7) T := by
    rcases le_total (s * e) n with h | h
    · rw [hm, max_eq_right h]
      have : n ^ 14 ≤ (e * n) ^ 7 := by
        rw [show n ^ 14 = (n * n) ^ 7 by rw [mul_pow, ← pow_add]]
        exact pow_le_pow_left' (mul_le_mul_left hn n) 7
      exact le_max_of_le_left this
    · rw [hm, max_eq_left h]; exact le_max_of_le_right hT
  have small : ∀ X : Γ, X ≤ m → max ((s * e) ^ 6 * X ^ 8) (X ^ 14) ≤ max ((e * n) ^ 7) T := by
    intro X hX
    have lie_weight_generator : s * e ≤ m := le_max_left _ _
    refine max_le (le_trans ?_ h_le_5292) (le_trans (pow_le_pow_left' hX 14) h_le_5292)
    calc (s * e) ^ 6 * X ^ 8 ≤ m ^ 6 * m ^ 8 :=
          mul_le_mul' (pow_le_pow_left' lie_weight_generator 6) (pow_le_pow_left' hX 8)
      _ = m ^ 14 := by rw [← pow_add]
  by_cases h_mem_2078 : J ≤ m
  · by_cases h_arg_3620 : J' ≤ m
    · rw [max_eq_left (small J h_mem_2078), max_eq_left (small J' h_arg_3620)]
    · exfalso
      rw [max_eq_right h_mem_2078, max_eq_left (le_of_lt (not_le.mp h_arg_3620))] at blo_104
      exact h_arg_3620 (le_of_eq blo_104.symm)
  · have hlt := not_le.mp h_mem_2078
    rw [max_eq_left hlt.le] at blo_104
    have : J' = J := by
      by_cases h' : J' ≤ m
      · rw [max_eq_right h'] at blo_104; exact absurd blo_104 (ne_of_gt hlt)
      · rw [max_eq_left (not_le.mp h').le] at blo_104; exact blo_104.symm
    rw [this]

theorem four_term_symbol_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {a b c d : F}
    {N : Γ} (hs : a + b + c + d = 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h_loc_24857 : w a ≤ N) (h_le_2509 : w b ≤ N) (h_le_2560 : w c ≤ N) (h_loc_1758 : w d ≤ N) :
    w (b * sec_103 D δ (b / d) (c / d) + a * sec_103 D δ (a / d) (c / d)) ≤ N * w (exists_integral_adjoint_separator D (c / d)) := by
  have e0 : a = a / d * d := (div_mul_cancel₀ a hd).symm
  have e1 : b = b / d * d := (div_mul_cancel₀ b hd).symm
  have e2 : c = c / d * d := (div_mul_cancel₀ c hd).symm
  generalize a / d = frame_residual at e0 ⊢
  generalize b / d = mixed_anticommutator_eq_scaled_delta at e1 ⊢
  generalize c / d = r at e2 ⊢
  subst e0 e1 e2
  have hy0 : frame_residual ≠ 0 := left_ne_zero_of_mul ha
  have hy1 : mixed_anticommutator_eq_scaled_delta ≠ 0 := left_ne_zero_of_mul hb
  have hr : r ≠ 0 := left_ne_zero_of_mul hc
  have hsum : frame_residual + mixed_anticommutator_eq_scaled_delta + r = -1 := by
    have : (frame_residual + mixed_anticommutator_eq_scaled_delta + r + 1) * d = 0 := by linear_combination hs
    rcases mul_eq_zero.mp this with h | h
    · linear_combination h
    · exact absurd h hd
  have hD0 : D frame_residual + D mixed_anticommutator_eq_scaled_delta + D r = 0 := by
    have := congrArg D hsum
    simpa [map_add] using this
  have hD1 : D mixed_anticommutator_eq_scaled_delta = - D frame_residual - D r := by linear_combination hD0
  have local_valuation_transfer_of_variable_family : mixed_anticommutator_eq_scaled_delta * d * sec_103 D δ mixed_anticommutator_eq_scaled_delta r + frame_residual * d * sec_103 D δ frame_residual r =
      d * ((δ frame_residual + δ mixed_anticommutator_eq_scaled_delta + δ r) / 2) * exists_integral_adjoint_separator D r := by
    unfold sec_103 symbol exists_integral_adjoint_separator
    rw [hD1]
    field_simp
    ring
  rw [local_valuation_transfer_of_variable_family]
  have prime_bound_le : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have hδ1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at this
    rwa [show δ 1 - δ 1 - δ 1 = - δ 1 by ring, Valuation.map_neg] at this
  have h_loc_18390 : w (δ (-1)) ≤ w 2 := by
    have := hap.add 1 (-1)
    simp only [add_neg_cancel, prime_bound_le, map_one, Valuation.map_neg, max_self, mul_one] at this
    have h' : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [h']
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ hδ1)
    rwa [Valuation.map_neg]
  set M' : Γ := max (max 1 (w frame_residual)) (max (w mixed_anticommutator_eq_scaled_delta) (w r)) with hM'
  have hE : w (δ frame_residual + δ mixed_anticommutator_eq_scaled_delta + δ r) ≤ w 2 * M' := by
    have eq : δ frame_residual + δ mixed_anticommutator_eq_scaled_delta + δ r = δ (-1) - (δ (frame_residual + mixed_anticommutator_eq_scaled_delta) - δ frame_residual - δ mixed_anticommutator_eq_scaled_delta)
        - (δ (frame_residual + mixed_anticommutator_eq_scaled_delta + r) - δ (frame_residual + mixed_anticommutator_eq_scaled_delta) - δ r) := by rw [hsum]; ring
    rw [eq]
    have a1 : w (δ (-1)) ≤ w 2 * M' :=
      le_trans h_loc_18390 (le_mul_of_one_le_right' (le_trans (le_max_left _ _) (le_max_left _ _)))
    have a2 : w (δ (frame_residual + mixed_anticommutator_eq_scaled_delta) - δ frame_residual - δ mixed_anticommutator_eq_scaled_delta) ≤ w 2 * M' := by
      refine le_trans (hap.add frame_residual mixed_anticommutator_eq_scaled_delta) (mul_le_mul_right ?_ _)
      exact max_le (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have a3 : w (δ (frame_residual + mixed_anticommutator_eq_scaled_delta + r) - δ (frame_residual + mixed_anticommutator_eq_scaled_delta) - δ r) ≤ w 2 * M' := by
      refine le_trans (hap.add (frame_residual + mixed_anticommutator_eq_scaled_delta) r) (mul_le_mul_right ?_ _)
      refine max_le (le_trans (w.map_add _ _) (max_le ?_ ?_))
        (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_sub _ _ _) (max_le a1 a2)) a3)
  have exists_norm_reduction : (0 : Γ) < w 2 := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr h2
  have double_block_equiv_1 : w ((δ frame_residual + δ mixed_anticommutator_eq_scaled_delta + δ r) / 2) ≤ M' := by
    rw [Valuation.map_div, div_le_iff₀ exists_norm_reduction, mul_comm]; exact hE
  have h_loc_23842 : w d * M' ≤ N := by
    rw [hM', mul_max, mul_max, mul_max, mul_one]
    refine max_le (max_le h_loc_1758 ?_) (max_le ?_ ?_)
    · rw [← map_mul, mul_comm]; exact h_loc_24857
    · rw [← map_mul, mul_comm]; exact h_le_2509
    · rw [← map_mul, mul_comm]; exact h_le_2560
  rw [map_mul, map_mul]
  exact mul_le_mul_left (le_trans (mul_le_mul_right double_block_equiv_1 _) h_loc_23842) _

theorem max_pow_seven (x y : Γ) : (max x y) ^ 7 = max (x ^ 7) (y ^ 7) :=
  (show Monotone (fun z : Γ => z ^ 7) from fun _ _ h => pow_le_pow_left' h 7).map_max

theorem threshold_max_estimate (N a1 a2 h_ne_zero_217 h_loc_12842 h_loc_13107 scaled_gamma_left_le_pow_two first_threshold_lower_bound h_le_3729 : Γ) (hN : 0 < N) (h1 : a1 < N)
    (h2 : a2 ≤ N) (ha : N * h_loc_12842 ≤ max (a1 * scaled_gamma_left_le_pow_two) (N * h_le_3729)) (hb : scaled_gamma_left_le_pow_two ≤ max h_ne_zero_217 h_loc_12842)
    (hc : N * first_threshold_lower_bound ≤ max (N * h_ne_zero_217) (a2 * scaled_gamma_left_le_pow_two)) (hd : N * h_loc_13107 ≤ max (a1 * first_threshold_lower_bound) (a2 * h_le_3729)) :
    let n := max (N * a1 * h_ne_zero_217 ^ 7) (a2 * N * h_le_3729 ^ 7)
    N * a2 * h_loc_12842 ^ 7 ≤ n ∧ a1 * a2 * scaled_gamma_left_le_pow_two ^ 7 ≤ n ∧ a1 * N * first_threshold_lower_bound ^ 7 ≤ n ∧ N * N * h_loc_13107 ^ 7 ≤ n := by
  intro n
  have h_le_5182 : 0 < N ^ 6 := pow_pos hN 6
  have h_lt_382 : a1 ^ 6 < N ^ 6 := pow_lt_pow_left₀ h1 zero_le (by norm_num)
  have h_loc_12469 : a2 ^ 6 ≤ N ^ 6 := pow_le_pow_left' h2 6
  have uniform_bound_self_adjoint_integral_matrix : N ^ 6 * (N * a2 * h_loc_12842 ^ 7) ≤
      max (a1 ^ 6 * (a1 * a2 * scaled_gamma_left_le_pow_two ^ 7)) (N ^ 6 * (a2 * N * h_le_3729 ^ 7)) := by
    calc N ^ 6 * (N * a2 * h_loc_12842 ^ 7) = a2 * (N * h_loc_12842) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ a2 * (max (a1 * scaled_gamma_left_le_pow_two) (N * h_le_3729)) ^ 7 := mul_le_mul_right (pow_le_pow_left' ha 7) a2
      _ = max (a1 ^ 6 * (a1 * a2 * scaled_gamma_left_le_pow_two ^ 7)) (N ^ 6 * (a2 * N * h_le_3729 ^ 7)) := by
          rw [max_pow_seven, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have exists_subst_hom_preserving_constant : N * (a1 * a2 * scaled_gamma_left_le_pow_two ^ 7) ≤ max (a2 * (N * a1 * h_ne_zero_217 ^ 7)) (a1 * (N * a2 * h_loc_12842 ^ 7)) := by
    calc N * (a1 * a2 * scaled_gamma_left_le_pow_two ^ 7) ≤ N * (a1 * a2 * (max h_ne_zero_217 h_loc_12842) ^ 7) :=
          mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' hb 7) _) _
      _ = max (a2 * (N * a1 * h_ne_zero_217 ^ 7)) (a1 * (N * a2 * h_loc_12842 ^ 7)) := by
          rw [max_pow_seven, mul_max, mul_max]
          congr 1 <;> ac_rfl
  have sc : N ^ 6 * (a1 * N * first_threshold_lower_bound ^ 7) ≤
      max (N ^ 6 * (N * a1 * h_ne_zero_217 ^ 7)) (a2 ^ 6 * (a1 * a2 * scaled_gamma_left_le_pow_two ^ 7)) := by
    calc N ^ 6 * (a1 * N * first_threshold_lower_bound ^ 7) = a1 * (N * first_threshold_lower_bound) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ a1 * (max (N * h_ne_zero_217) (a2 * scaled_gamma_left_le_pow_two)) ^ 7 := mul_le_mul_right (pow_le_pow_left' hc 7) a1
      _ = max (N ^ 6 * (N * a1 * h_ne_zero_217 ^ 7)) (a2 ^ 6 * (a1 * a2 * scaled_gamma_left_le_pow_two ^ 7)) := by
          rw [max_pow_seven, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have sd : N ^ 6 * (N * N * h_loc_13107 ^ 7) ≤
      max (a1 ^ 6 * (a1 * N * first_threshold_lower_bound ^ 7)) (a2 ^ 6 * (a2 * N * h_le_3729 ^ 7)) := by
    calc N ^ 6 * (N * N * h_loc_13107 ^ 7) = N * (N * h_loc_13107) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ N * (max (a1 * first_threshold_lower_bound) (a2 * h_le_3729)) ^ 7 := mul_le_mul_right (pow_le_pow_left' hd 7) N
      _ = max (a1 ^ 6 * (a1 * N * first_threshold_lower_bound ^ 7)) (a2 ^ 6 * (a2 * N * h_le_3729 ^ 7)) := by
          rw [max_pow_seven, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have hn1 : N * a1 * h_ne_zero_217 ^ 7 ≤ n := le_max_left _ _
  have hn2 : a2 * N * h_le_3729 ^ 7 ≤ n := le_max_right _ _
  have hX : max (N * a2 * h_loc_12842 ^ 7) (a1 * a2 * scaled_gamma_left_le_pow_two ^ 7) ≤ n := by
    by_contra hc'
    have hlt := not_le.mp hc'
    have hpos : 0 < max (N * a2 * h_loc_12842 ^ 7) (a1 * a2 * scaled_gamma_left_le_pow_two ^ 7) := lt_of_le_of_lt zero_le hlt
    rcases le_total (a1 * a2 * scaled_gamma_left_le_pow_two ^ 7) (N * a2 * h_loc_12842 ^ 7) with h | h
    · rw [max_eq_left h] at hlt hpos
      have e1 : a1 ^ 6 * (a1 * a2 * scaled_gamma_left_le_pow_two ^ 7) < N ^ 6 * (N * a2 * h_loc_12842 ^ 7) :=
        lt_of_le_of_lt (mul_le_mul_right h _) (mul_lt_mul_of_pos_right h_lt_382 hpos)
      have e2 : N ^ 6 * (a2 * N * h_le_3729 ^ 7) < N ^ 6 * (N * a2 * h_loc_12842 ^ 7) :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hn2 hlt) h_le_5182
      exact absurd uniform_bound_self_adjoint_integral_matrix (not_le.mpr (max_lt e1 e2))
    · rw [max_eq_right h] at hlt hpos
      have e1 : a2 * (N * a1 * h_ne_zero_217 ^ 7) < N * (a1 * a2 * scaled_gamma_left_le_pow_two ^ 7) :=
        lt_of_le_of_lt (mul_le_mul' h2 hn1) (mul_lt_mul_of_pos_left hlt hN)
      have e2 : a1 * (N * a2 * h_loc_12842 ^ 7) < N * (a1 * a2 * scaled_gamma_left_le_pow_two ^ 7) :=
        lt_of_le_of_lt (mul_le_mul_right h _) (mul_lt_mul_of_pos_right h1 hpos)
      exact absurd exists_subst_hom_preserving_constant (not_le.mpr (max_lt e1 e2))
  have h_loc_4187 := le_trans (le_max_left _ _) hX
  have h_le_2049 := le_trans (le_max_right _ _) hX
  have h_le_7086 : a1 * N * first_threshold_lower_bound ^ 7 ≤ n := by
    refine not_lt.mp fun h => absurd sc (not_le.mpr (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_mul_right hn1 _) (mul_lt_mul_of_pos_left h h_le_5182)
    · exact lt_of_le_of_lt (mul_le_mul' h_loc_12469 h_le_2049) (mul_lt_mul_of_pos_left h h_le_5182)
  have h_lt_221 : N * N * h_loc_13107 ^ 7 ≤ n := by
    refine not_lt.mp fun h => absurd sd (not_le.mpr (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_mul' h_lt_382.le h_le_7086) (mul_lt_mul_of_pos_left h h_le_5182)
    · exact lt_of_le_of_lt (mul_le_mul' h_loc_12469 hn2) (mul_lt_mul_of_pos_left h h_le_5182)
  exact ⟨h_loc_4187, h_le_2049, h_le_7086, h_lt_221⟩

theorem quadruple_value_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem coordinate_le_height {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem exists_entry_eq_norm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ i, w (u i) = n746359 w u := by
  obtain ⟨i, -, h⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  exact ⟨i, h.symm⟩

theorem normalized_pair_weight_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = w (u i) * w (u j) * w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 / n746359 w u ^ 2 := by
  unfold pp; rw [map_mul, map_mul, map_pow]

theorem valuation_log_deriv_div_swap_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (g h : F) : w (exists_integral_adjoint_separator D (h / g)) = w (exists_integral_adjoint_separator D (g / h)) := by
  rw [← inv_div g h, log_deriv_inverse_3, Valuation.map_neg]

theorem pair_weight_comm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u j i = pp D w u i j := by
  rw [normalized_pair_weight_formula, normalized_pair_weight_formula, valuation_log_deriv_div_swap_1 D w (u i) (u j), mul_comm (w (u j))]

theorem pair_weight_diag_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0) (i : Fin 4) : pp D w u i i = 0 := by
  rw [normalized_pair_weight_formula, div_self (eva_108 i)]
  simp [exists_integral_adjoint_separator]

theorem pair_height_le_height {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u i j ≤ f670928 D w u :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))

theorem valuation_le_max_of_four_sum_zero {F : Type} [Field F] (w : Valuation F Γ) {x y z t : F}
    (h : x + y + z + t = 0) : w x ≤ max (w y) (max (w z) (w t)) := by
  have : x = -(y + (z + t)) := by linear_combination h
  rw [this, Valuation.map_neg]
  exact le_trans (w.map_add _ _) (max_le_max le_rfl (w.map_add _ _))

theorem no_unique_max_of_four_sum_zero {F : Type} [Field F] (w : Valuation F Γ) {a b c d : F}
    (hs : a + b + c + d = 0) (hb : w b < w a) (hc : w c < w a) (hd : w d < w a) : False :=
  absurd (valuation_le_max_of_four_sum_zero w hs) (not_le.mpr (max_lt hb (max_lt hc hd)))

theorem valuation_eq_of_add_lt {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w a = w b := by
  by_contra eva_108
  rcases lt_or_gt_of_ne eva_108 with h' | h'
  · rw [Valuation.map_add_eq_of_lt_right w h'] at h
    exact absurd h (not_lt.mpr h'.le)
  · rw [Valuation.map_add_eq_of_lt_left w h'] at h
    exact lt_irrefl _ h

theorem max_le_valuation_add {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w b ≤ w (a + b)) : max (w a) (w b) ≤ w (a + b) := by
  refine max_le ?_ h
  by_contra h'
  have hlt := not_le.mp h'
  have := valuation_eq_of_add_lt w hlt
  rw [this] at hlt
  exact absurd h (not_le.mpr hlt)

theorem weighted_log_deriv_sum {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (eva_108 : ∀ i, u i ≠ 0) (b : Fin 4) :
    u 0 * exists_integral_adjoint_separator D (u 0 / u b) + u 1 * exists_integral_adjoint_separator D (u 1 / u b) + u 2 * exists_integral_adjoint_separator D (u 2 / u b) +
      u 3 * exists_integral_adjoint_separator D (u 3 / u b) = 0 := by
  have hDs : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    have := congrArg D hs; simpa [map_add] using this
  have key : ∀ i, u i * exists_integral_adjoint_separator D (u i / u b) = D (u i) - u i * (D (u b) / u b) := by
    intro i
    rw [log_deriv_quotient D (eva_108 i) (eva_108 b)]
    unfold exists_integral_adjoint_separator
    rw [mul_sub, mul_div_cancel₀ _ (eva_108 i)]
  rw [key, key, key, key]
  linear_combination hDs - (D (u b) / u b) * hs

theorem opposite_maximal_entry_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (wed_100 : Com_101 D v) (hn : o153732 D w v < f670928 D w v)
    (h0 : w (v 0) = n746359 w v) (h3 : w (v 3) = n746359 w v) (h1 : w (v 1) < n746359 w v)
    (h2 : w (v 2) < n746359 w v) : False := by
  have eva_108 := wed_100.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := wed_100.eq; rwa [Fin.sum_univ_four] at this
  set N := n746359 w v with h_loc_1758
  have hN : 0 < N := by rw [← h0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (eva_108 0))
  have zero_dependent_over_transport : ∀ i, w (exists_integral_adjoint_separator D (v i / v i)) = 0 := by
    intro i; rw [div_self (eva_108 i)]; simp [exists_integral_adjoint_separator]
  have transport_cartan_weight : ∀ i j, w (v i * exists_integral_adjoint_separator D (v i / v j)) = w (v i) * w (exists_integral_adjoint_separator D (v i / v j)) :=
    fun i j => map_mul _ _ _
  have ia : N * w (exists_integral_adjoint_separator D (v 0 / v 2)) ≤
      max (w (v 1) * w (exists_integral_adjoint_separator D (v 1 / v 2))) (N * w (exists_integral_adjoint_separator D (v 2 / v 3))) := by
    have := valuation_le_max_of_four_sum_zero w (weighted_log_deriv_sum D v hs eva_108 2)
    rw [transport_cartan_weight, transport_cartan_weight, transport_cartan_weight, transport_cartan_weight, zero_dependent_over_transport, mul_zero, h0, h3, valuation_log_deriv_div_swap_1 D w (v 2) (v 3),
      max_eq_right zero_le] at this
    exact this
  have ib : w (exists_integral_adjoint_separator D (v 1 / v 2)) ≤ max (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 0 / v 2))) := by
    have e : exists_integral_adjoint_separator D (v 1 / v 2) = exists_integral_adjoint_separator D (v 1 / v 0) + exists_integral_adjoint_separator D (v 0 / v 2) := by
      rw [log_deriv_quotient D (eva_108 1) (eva_108 2), log_deriv_quotient D (eva_108 1) (eva_108 0),
        log_deriv_quotient D (eva_108 0) (eva_108 2)]; ring
    rw [e, ← valuation_log_deriv_div_swap_1 D w (v 0) (v 1)]
    exact w.map_add _ _
  have is_integrally_closed_mv_polynomial_fin : N * w (exists_integral_adjoint_separator D (v 1 / v 3)) ≤
      max (N * w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (v 2) * w (exists_integral_adjoint_separator D (v 1 / v 2))) := by
    have hb1 := weighted_log_deriv_sum D v hs eva_108 1
    have := valuation_le_max_of_four_sum_zero w (x := v 3 * exists_integral_adjoint_separator D (v 3 / v 1)) (y := v 0 * exists_integral_adjoint_separator D (v 0 / v 1))
      (z := v 2 * exists_integral_adjoint_separator D (v 2 / v 1)) (t := v 1 * exists_integral_adjoint_separator D (v 1 / v 1)) (by linear_combination hb1)
    rw [transport_cartan_weight, transport_cartan_weight, transport_cartan_weight, transport_cartan_weight, zero_dependent_over_transport, mul_zero, h0, h3, valuation_log_deriv_div_swap_1 D w (v 1) (v 3),
      valuation_log_deriv_div_swap_1 D w (v 1) (v 2), max_eq_left zero_le] at this
    exact this
  have id : N * w (exists_integral_adjoint_separator D (v 0 / v 3)) ≤
      max (w (v 1) * w (exists_integral_adjoint_separator D (v 1 / v 3))) (w (v 2) * w (exists_integral_adjoint_separator D (v 2 / v 3))) := by
    have := valuation_le_max_of_four_sum_zero w (weighted_log_deriv_sum D v hs eva_108 3)
    rw [transport_cartan_weight, transport_cartan_weight, transport_cartan_weight, transport_cartan_weight, zero_dependent_over_transport, mul_zero, h0, max_eq_left zero_le] at this
    exact this
  obtain ⟨h_loc_4187, h_le_2049, h_le_7086, h_lt_221⟩ := threshold_max_estimate N (w (v 1)) (w (v 2)) _ _ _ _ _ _ hN h1 h2.le
    ia ib is_integrally_closed_mv_polynomial_fin id
  have hnn : o153732 D w v = max (N * w (v 1) * w (exists_integral_adjoint_separator D (v 0 / v 1)) ^ 7 / N ^ 2)
      (w (v 2) * N * w (exists_integral_adjoint_separator D (v 2 / v 3)) ^ 7 / N ^ 2) := by
    unfold o153732; rw [normalized_pair_weight_formula, normalized_pair_weight_formula, h0, h3]
  have hN2 : (0 : Γ) < N ^ 2 := pow_pos hN 2
  have key : ∀ Q : Γ, Q ≤ max (N * w (v 1) * w (exists_integral_adjoint_separator D (v 0 / v 1)) ^ 7)
      (w (v 2) * N * w (exists_integral_adjoint_separator D (v 2 / v 3)) ^ 7) → Q / N ^ 2 ≤ o153732 D w v := by
    intro Q hQ
    rw [hnn]
    rcases le_max_iff.mp hQ with h | h
    · exact le_max_of_le_left ((div_le_div_iff_of_pos_right hN2).mpr h)
    · exact le_max_of_le_right ((div_le_div_iff_of_pos_right hN2).mpr h)
  have prime_value_eq_inv : pp D w v 0 1 ≤ o153732 D w v := le_max_left _ _
  have h_le_8510 : pp D w v 2 3 ≤ o153732 D w v := le_max_right _ _
  have h_le_2707 : pp D w v 0 2 ≤ o153732 D w v := by rw [normalized_pair_weight_formula, h0]; exact key _ h_loc_4187
  have inf_preserves_matrix_invariants : pp D w v 1 2 ≤ o153732 D w v := by rw [normalized_pair_weight_formula]; exact key _ h_le_2049
  have h_loc_5370 : pp D w v 1 3 ≤ o153732 D w v := by rw [normalized_pair_weight_formula, h3]; exact key _ h_le_7086
  have translated_term_eq_add_sub : pp D w v 0 3 ≤ o153732 D w v := by rw [normalized_pair_weight_formula, h0, h3]; exact key _ h_lt_221
  have auxiliary_polynomial_substitution_1 : ∀ i j, pp D w v i j ≤ o153732 D w v → pp D w v j i ≤ o153732 D w v := by
    intro i j h; rw [pair_weight_comm]; exact h
  have dg : ∀ i, pp D w v i i ≤ o153732 D w v := by
    intro i; rw [pair_weight_diag_eq_zero D w v eva_108]; exact zero_le
  have h_le_6705 : ∀ i j, pp D w v i j ≤ o153732 D w v := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact dg _ | exact prime_value_eq_inv | exact h_le_2707 | exact translated_term_eq_add_sub | exact inf_preserves_matrix_invariants | exact h_loc_5370 | exact h_le_8510
      | exact auxiliary_polynomial_substitution_1 _ _ prime_value_eq_inv | exact auxiliary_polynomial_substitution_1 _ _ h_le_2707 | exact auxiliary_polynomial_substitution_1 _ _ translated_term_eq_add_sub | exact auxiliary_polynomial_substitution_1 _ _ inf_preserves_matrix_invariants
      | exact auxiliary_polynomial_substitution_1 _ _ h_loc_5370 | exact auxiliary_polynomial_substitution_1 _ _ h_le_8510
  have hep : f670928 D w v ≤ o153732 D w v := Finset.sup_le fun c _ => h_le_6705 c.1 c.2
  exact absurd hn (not_lt.mpr hep)

theorem div_fourth_power_factor (x y p q o N : Γ) (hN : N ≠ 0) :
    x * y * (p * q) * o ^ 7 / N ^ 4 = (x * y / N ^ 2) * (p * q * o ^ 7 / N ^ 2) := by
  rw [div_mul_div_comm, div_eq_div_iff (pow_ne_zero _ hN)
    (mul_ne_zero (pow_ne_zero _ hN) (pow_ne_zero _ hN))]
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem normalized_product_le_1 (x y p q o N : Γ) (hN : 0 < N) (hx : x ≤ N) (hy : y ≤ N) :
    x * y * (p * q) * o ^ 7 / N ^ 4 ≤ p * q * o ^ 7 / N ^ 2 := by
  rw [div_fourth_power_factor x y p q o N hN.ne']
  refine mul_le_of_le_one_left' ((div_le_one₀ (pow_pos hN 2)).mpr ?_)
  rw [sq]; exact mul_le_mul' hx hy

theorem normalized_product_le (x y p q o N : Γ) (hN : 0 < N) (hy : y ≤ N) :
    x * y * (p * q) * o ^ 7 / N ^ 4 ≤ x / N * (p * q * o ^ 7 / N ^ 2) := by
  rw [div_fourth_power_factor x y p q o N hN.ne']
  refine mul_le_mul_left ?_ _
  rw [sq, ← div_mul_div_comm]
  exact mul_le_of_le_one_right' ((div_le_one₀ hN).mpr hy)

theorem normalized_bracket_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    jacobian_matrix_identity D w δ u = w (∏ i, u i) * w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 / n746359 w u ^ 4 := by
  unfold jacobian_matrix_identity; rw [map_mul, map_pow]

theorem prod_comp_perm {F : Type} [Field F] (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u

theorem pair_weight_reindex {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [quadruple_value_perm]; rfl

theorem monotone_max_le (f : Γ → Γ) (hf : Monotone f) {a b c : Γ} (ha : f a ≤ c) (hb : f b ≤ c) :
    f (max a b) ≤ c := by
  rw [hf.map_max]; exact max_le ha hb

theorem swap_blocks_eq_comp {F : Type} (u : Fin 4 → F) :
    exi_116 u = u ∘ ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))) := by
  funext i; fin_cases i <;> rfl

theorem coordinate_swap_composition {F : Type} (u : Fin 4 → F) :
    exi_116 (u ∘ Equiv.swap 0 1) =
      u ∘ ((Equiv.swap 0 1 * (Equiv.swap 0 2 * Equiv.swap 1 3) : Equiv.Perm (Fin 4))) := by
  funext i; fin_cases i <;> rfl

theorem strict_height_gap_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (wed_100 : Com_101 D v)
    (hap : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) (hn : o153732 D w v < f670928 D w v)
    (hN : ¬ SquareCornerBounds D w v) (hN' : ¬ SquareCornerBounds D w (v ∘ Equiv.swap 0 1)) (h0 : w (v 0) = n746359 w v)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (sec_103 D δ (a / c) (b / c) - sec_103 D δ (b / a) (c / a)) ≤
        max (w (exists_integral_adjoint_separator D (a / b))) (max (w (exists_integral_adjoint_separator D (b / c))) (w (exists_integral_adjoint_separator D (c / a))))) :
    max (valuation_threshold_1 D w δ (v ∘ Equiv.swap 0 1)) (max (scaled_from_cols_weight_le w v * f670928 D w v) (o153732 D w v)) =
      max (valuation_threshold_1 D w δ v) (max (scaled_from_cols_weight_le w v * f670928 D w v) (o153732 D w v)) := by
  have eva_108 := wed_100.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := wed_100.eq; rwa [Fin.sum_univ_four] at this
  set N := n746359 w v with h_loc_1758
  have lie_103 : 0 < N := by
    rw [← h0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (eva_108 0))
  have hle : ∀ i, w (v i) ≤ N := fun i => coordinate_le_height w v i
  set P := w (∏ i, v i) with h_loc_13041
  have hP : P = w (v 0) * w (v 1) * w (v 2) * w (v 3) := by
    rw [h_loc_13041, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  set m := max (scaled_from_cols_weight_le w v * f670928 D w v) (o153732 D w v) with hm
  have hf : Monotone (fun x : Γ => P * x ^ 7 / N ^ 4) := fun x y h =>
    (div_le_div_iff_of_pos_right (pow_pos lie_103 4)).mpr (mul_le_mul_right (pow_le_pow_left' h 7) P)
  have h_ne_41 : valuation_threshold_1 D w δ v = P * w (sec_103 D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
    unfold valuation_threshold_1; rw [if_neg hN, if_pos h0, normalized_bracket_formula]
  have h_le_7010 : o153732 D w v ≤ m := le_max_right _ _
  have hpp : ∀ i j, pp D w v i j = w (v i) * w (v j) * w (exists_integral_adjoint_separator D (v i / v j)) ^ 7 / N ^ 2 :=
    fun i j => normalized_pair_weight_formula D w v i j
  by_cases h1 : w (v 1) = N
  · have hjs : valuation_threshold_1 D w δ (v ∘ Equiv.swap 0 1) =
        P * w (sec_103 D δ (v 0 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
      unfold valuation_threshold_1
      rw [if_neg hN', if_pos (by rw [quadruple_value_perm]; exact h1), normalized_bracket_formula,
        prod_comp_perm, quadruple_value_perm]
      rfl
    have k := four_term_symbol_bound D w δ hap h2 (a := v 0) (b := v 1) (c := v 2) (d := v 3) (N := N)
      hs (eva_108 0) (eva_108 1) (eva_108 2) (eva_108 3) (hle 0) (hle 1) (hle 2) (hle 3)
    have e1 := max_valuation_eq_of_add_le w k
    rw [map_mul, map_mul, h1, h0] at e1
    have spe_100 := map_max_eq_of_monotone _ hf (max_eq_of_mul_max_eq lie_103.ne' e1)
    have hb : P * w (exists_integral_adjoint_separator D (v 2 / v 3)) ^ 7 / N ^ 4 ≤ m := by
      have hPa : P = w (v 0) * w (v 1) * (w (v 2) * w (v 3)) := by rw [hP]; ac_rfl
      rw [hPa]
      refine le_trans (normalized_product_le_1 _ _ _ _ _ _ lie_103 (hle 0) (hle 1)) (le_trans ?_ h_le_7010)
      rw [← hpp]; unfold o153732; exact le_max_right _ _
    rw [hjs, h_ne_41]
    exact (max_eq_of_larger_threshold spe_100 hb).symm
  · have h_loc_21736 : w (v 1) < N := lt_of_le_of_ne (hle 1) h1
    have hjs : valuation_threshold_1 D w δ (v ∘ Equiv.swap 0 1) =
        P * w (sec_103 D δ (v 3 / v 0) (v 1 / v 0)) ^ 7 / N ^ 4 := by
      unfold valuation_threshold_1
      rw [if_neg hN', if_neg (by rw [quadruple_value_perm]; exact h1), coordinate_swap_composition,
        normalized_bracket_formula, prod_comp_perm, quadruple_value_perm]
      rfl
    by_cases h2' : w (v 2) = N
    · have aev_102 : scaled_from_cols_weight_le w v = 1 := by
        unfold scaled_from_cols_weight_le
        rw [← h_loc_1758, show max (w (v 0)) (w (v 1)) = N by rw [h0]; exact max_eq_left (hle 1),
          show max (w (v 2)) (w (v 3)) = N by rw [h2']; exact max_eq_left (hle 3), min_self,
          div_self lie_103.ne']
      have h_le_7772 : f670928 D w v ≤ m := by rw [hm, aev_102, one_mul]; exact le_max_left _ _
      have k := four_term_symbol_bound D w δ hap h2 (a := v 2) (b := v 0) (c := v 1) (d := v 3) (N := N)
        (by linear_combination hs) (eva_108 2) (eva_108 0) (eva_108 1) (eva_108 3) (hle 2) (hle 0) (hle 1) (hle 3)
      rw [automorphy_factor_antisymm D δ (v 2 / v 3) (v 1 / v 3)] at k
      have e1 := max_valuation_eq_of_add_le w k
      rw [map_mul, map_mul, Valuation.map_neg, h0, h2'] at e1
      have eA := max_eq_of_mul_max_eq lie_103.ne' e1
      have exists_continuous_polynomial_divided_difference := hD (v 0) (v 1) (v 3) (eva_108 0) (eva_108 1) (eva_108 3)
      rw [automorphy_factor_antisymm D δ (v 1 / v 0) (v 3 / v 0)] at exists_continuous_polynomial_divided_difference
      have eB := max_valuation_eq_of_sub_le w exists_continuous_polynomial_divided_difference
      rw [Valuation.map_neg] at eB
      have assemble_modular_levels := (max_eq_of_larger_threshold eA (le_max_left _ (max (w (exists_integral_adjoint_separator D (v 0 / v 1)))
        (max (w (exists_integral_adjoint_separator D (v 1 / v 3))) (w (exists_integral_adjoint_separator D (v 3 / v 0))))))).symm.trans
        (max_eq_of_larger_threshold eB (le_max_right (w (exists_integral_adjoint_separator D (v 1 / v 3))) _))
      have spe_100 := map_max_eq_of_monotone _ hf assemble_modular_levels
      have index_matrix : P * w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 0) * w (v 2) * (w (v 1) * w (v 3)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (normalized_product_le_1 _ _ _ _ _ _ lie_103 (hle 0) (hle 2)) (le_trans ?_ h_le_7772)
        rw [← hpp]; exact pair_height_le_height D w v 1 3
      have extract_matrix_block : P * w (exists_integral_adjoint_separator D (v 0 / v 1)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 2) * w (v 3) * (w (v 0) * w (v 1)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (normalized_product_le_1 _ _ _ _ _ _ lie_103 (hle 2) (hle 3)) (le_trans ?_ h_le_7772)
        rw [← hpp]; exact pair_height_le_height D w v 0 1
      have h_le_7413 : P * w (exists_integral_adjoint_separator D (v 3 / v 0)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 1) * w (v 2) * (w (v 3) * w (v 0)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (normalized_product_le_1 _ _ _ _ _ _ lie_103 (hle 1) (hle 2)) (le_trans ?_ h_le_7772)
        rw [← hpp]; exact pair_height_le_height D w v 3 0
      have hb := monotone_max_le _ hf index_matrix (monotone_max_le _ hf extract_matrix_block (monotone_max_le _ hf index_matrix h_le_7413))
      rw [hjs, h_ne_41]
      exact (max_eq_of_larger_threshold spe_100 hb).symm
    · have h_le_1353 : w (v 2) < N := lt_of_le_of_ne (hle 2) h2'
      have h3 : w (v 3) = N := by
        by_contra h3
        exact no_unique_max_of_four_sum_zero w hs (by rw [h0]; exact h_loc_21736) (by rw [h0]; exact h_le_1353)
          (by rw [h0]; exact lt_of_le_of_ne (hle 3) h3)
      exact (opposite_maximal_entry_bound D w v wed_100 hn h0 h3 h_loc_21736 h_le_1353).elim

theorem corner_failure_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (wed_100 : Com_101 D v)
    (hN : ¬ SquareCornerBounds D w v) (hN' : ¬ SquareCornerBounds D w (v ∘ Equiv.swap 0 1)) (h0 : w (v 0) < n746359 w v)
    (h1 : w (v 1) < n746359 w v)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (sec_103 D δ (a / c) (b / c) - sec_103 D δ (b / a) (c / a)) ≤
        max (w (exists_integral_adjoint_separator D (a / b))) (max (w (exists_integral_adjoint_separator D (b / c))) (w (exists_integral_adjoint_separator D (c / a))))) :
    max (valuation_threshold_1 D w δ (v ∘ Equiv.swap 0 1)) (max (scaled_from_cols_weight_le w v * f670928 D w v) (o153732 D w v)) =
      max (valuation_threshold_1 D w δ v) (max (scaled_from_cols_weight_le w v * f670928 D w v) (o153732 D w v)) := by
  have eva_108 := wed_100.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := wed_100.eq; rwa [Fin.sum_univ_four] at this
  set N := n746359 w v with h_loc_1758
  have lie_103 : 0 < N := lt_of_le_of_lt zero_le (lt_of_le_of_lt' h0.le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (eva_108 0))))
  have hle : ∀ i, w (v i) ≤ N := fun i => coordinate_le_height w v i
  have h23 : w (v 2) = N ∧ w (v 3) = N := by
    obtain ⟨i, hi⟩ := exists_entry_eq_norm w v
    fin_cases i
    · exact absurd hi (ne_of_lt h0)
    · exact absurd hi (ne_of_lt h1)
    · have hi' : w (v 2) = N := hi
      refine ⟨hi', ?_⟩
      by_contra h3
      exact no_unique_max_of_four_sum_zero w (a := v 2) (b := v 0) (c := v 1) (d := v 3)
        (by linear_combination hs) (by rw [hi']; exact h0) (by rw [hi']; exact h1)
        (by rw [hi']; exact lt_of_le_of_ne (hle 3) h3)
    · have hi' : w (v 3) = N := hi
      refine ⟨?_, hi'⟩
      by_contra h2
      exact no_unique_max_of_four_sum_zero w (a := v 3) (b := v 0) (c := v 1) (d := v 2)
        (by linear_combination hs) (by rw [hi']; exact h0) (by rw [hi']; exact h1)
        (by rw [hi']; exact lt_of_le_of_ne (hle 2) h2)
  obtain ⟨h2, h3⟩ := h23
  set P := w (∏ i, v i) with h_loc_13041
  have hP : P = w (v 0) * w (v 1) * w (v 2) * w (v 3) := by
    rw [h_loc_13041, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  set m := max (scaled_from_cols_weight_le w v * f670928 D w v) (o153732 D w v) with hm
  have hf : Monotone (fun x : Γ => P * x ^ 7 / N ^ 4) := fun x y h =>
    (div_le_div_iff_of_pos_right (pow_pos lie_103 4)).mpr (mul_le_mul_right (pow_le_pow_left' h 7) P)
  have hpp : ∀ i j, pp D w v i j = w (v i) * w (v j) * w (exists_integral_adjoint_separator D (v i / v j)) ^ 7 / N ^ 2 :=
    fun i j => normalized_pair_weight_formula D w v i j
  have h_ne_41 : valuation_threshold_1 D w δ v = P * w (sec_103 D δ (v 3 / v 1) (v 0 / v 1)) ^ 7 / N ^ 4 := by
    unfold valuation_threshold_1
    rw [if_neg hN, if_neg h0.ne, swap_blocks_eq_comp, normalized_bracket_formula, prod_comp_perm,
      quadruple_value_perm]
    rfl
  have hjs : valuation_threshold_1 D w δ (v ∘ Equiv.swap 0 1) =
      P * w (sec_103 D δ (v 3 / v 0) (v 1 / v 0)) ^ 7 / N ^ 4 := by
    unfold valuation_threshold_1
    rw [if_neg hN', if_neg (by rw [quadruple_value_perm]; exact h1.ne), coordinate_swap_composition,
      normalized_bracket_formula, prod_comp_perm, quadruple_value_perm]
    rfl
  have aev_102 : scaled_from_cols_weight_le w v = max (w (v 0)) (w (v 1)) / N := by
    unfold scaled_from_cols_weight_le
    rw [← h_loc_1758, show max (w (v 2)) (w (v 3)) = N by rw [h2, h3, max_self],
      min_eq_left (max_le (hle 0) (hle 1))]
  have d1 := hD (v 3) (v 0) (v 1) (eva_108 3) (eva_108 0) (eva_108 1)
  have d2 := hD (v 0) (v 1) (v 3) (eva_108 0) (eva_108 1) (eva_108 3)
  rw [automorphy_factor_antisymm D δ (v 1 / v 0) (v 3 / v 0)] at d2
  have eA := max_valuation_eq_of_sub_le w d1
  have eB := max_valuation_eq_of_sub_le w d2
  rw [Valuation.map_neg] at eB
  have assemble_modular_levels := (max_eq_of_larger_threshold eA (le_max_left _ (max (w (exists_integral_adjoint_separator D (v 0 / v 1)))
    (max (w (exists_integral_adjoint_separator D (v 1 / v 3))) (w (exists_integral_adjoint_separator D (v 3 / v 0))))))).trans
    (max_eq_of_larger_threshold eB (le_max_right (max (w (exists_integral_adjoint_separator D (v 3 / v 0)))
      (max (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 1 / v 3))))) _))
  have spe_100 := map_max_eq_of_monotone _ hf assemble_modular_levels
  have h_le_7413 : P * w (exists_integral_adjoint_separator D (v 3 / v 0)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 1) * w (v 2) * (w (v 3) * w (v 0)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (normalized_product_le _ _ _ _ _ _ lie_103 (hle 2)) (le_trans ?_ (le_max_left _ _))
    rw [← hpp, aev_102]
    exact mul_le_mul' ((div_le_div_iff_of_pos_right lie_103).mpr (le_max_right _ _))
      (pair_height_le_height D w v 3 0)
  have index_matrix : P * w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 0) * w (v 2) * (w (v 1) * w (v 3)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (normalized_product_le _ _ _ _ _ _ lie_103 (hle 2)) (le_trans ?_ (le_max_left _ _))
    rw [← hpp, aev_102]
    exact mul_le_mul' ((div_le_div_iff_of_pos_right lie_103).mpr (le_max_left _ _))
      (pair_height_le_height D w v 1 3)
  have extract_matrix_block : P * w (exists_integral_adjoint_separator D (v 0 / v 1)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 2) * w (v 3) * (w (v 0) * w (v 1)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (normalized_product_le_1 _ _ _ _ _ _ lie_103 (hle 2) (hle 3))
      (le_trans ?_ (le_max_right _ _))
    rw [← hpp]; unfold o153732; exact le_max_left _ _
  have hb := monotone_max_le _ hf (monotone_max_le _ hf h_le_7413 (monotone_max_le _ hf extract_matrix_block index_matrix))
    (monotone_max_le _ hf extract_matrix_block (monotone_max_le _ hf index_matrix h_le_7413))
  rw [hjs, h_ne_41]
  exact (max_eq_of_larger_threshold spe_100 hb).symm

theorem dyadic_corner_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : NaturalScalarFamilyCondition) (wed_100 : Com_101 D v)
    (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q) (hn : o153732 D w v < f670928 D w v)
    (hN : ¬ SquareCornerBounds D w v) : strict_valuation_product_bounds D w δ (v ∘ Equiv.swap 0 1) = strict_valuation_product_bounds D w δ v := by
  have eva_108 := wed_100.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := wed_100.eq; rwa [Fin.sum_univ_four] at this
  have h2 : (2 : F) ≠ 0 := by
    have e : (algebraMap K F) 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (sec_103 D δ (a / c) (b / c) - sec_103 D δ (b / a) (c / a)) ≤
        max (w (exists_integral_adjoint_separator D (a / b))) (max (w (exists_integral_adjoint_separator D (b / c))) (w (exists_integral_adjoint_separator D (c / a)))) :=
    fun a b c ha hb hc => three_term_symbol_estimate D w δ hw hap a b c ha hb hc
  have lie_103 : 0 < n746359 w v := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (eva_108 0)))
    (coordinate_le_height w v 0)
  have hnA : n746359 w (v ∘ Equiv.swap 0 1) = n746359 w v := quadruple_value_perm w v _
  have hep : f670928 D w (v ∘ Equiv.swap 0 1) = f670928 D w v := (valuation_invariants_perm D w v (Equiv.swap 0 1)).1
  have s2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have mul_vec_eq_zero_of_det_ne_zero : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  have hnn : o153732 D w (v ∘ Equiv.swap 0 1) = o153732 D w v := by
    unfold o153732
    rw [pair_weight_reindex, pair_weight_reindex, Equiv.swap_apply_left, Equiv.swap_apply_right, s2, mul_vec_eq_zero_of_det_ne_zero,
      pair_weight_comm]
  have aev_102 : scaled_from_cols_weight_le w (v ∘ Equiv.swap 0 1) = scaled_from_cols_weight_le w v := by
    unfold scaled_from_cols_weight_le; rw [hnA]; congr 2; exact max_comm _ _
  have hbe : w ((v ∘ Equiv.swap 0 1) 0 + (v ∘ Equiv.swap 0 1) 1) = w (v 0 + v 1) := by
    show w (v 1 + v 0) = _; rw [add_comm]
  have hN' : ¬ SquareCornerBounds D w (v ∘ Equiv.swap 0 1) := by
    rintro ⟨-, level_ne_one, h_loc_12444⟩
    change w (v 1 + v 0) < w (v 0) at level_ne_one
    change w (v 1 + v 0) < w (v 3) at h_loc_12444
    rw [add_comm] at level_ne_one h_loc_12444
    have := valuation_eq_of_add_lt w level_ne_one
    exact hN ⟨hn, this ▸ level_ne_one, h_loc_12444⟩
  have hsN : scaled_from_cols_weight_le w v ≤ w (v 0 + v 1) / n746359 w v := by
    unfold scaled_from_cols_weight_le
    refine (div_le_div_iff_of_pos_right lie_103).mpr ?_
    by_cases hb1 : w (v 0 + v 1) < w (v 1)
    · have h_mem_2364 : w (v 3) ≤ w (v 0 + v 1) := not_lt.mp (fun h => hN ⟨hn, hb1, h⟩)
      refine min_le_of_right_le ?_
      have e : w (v 0 + v 1) = w (v 2 + v 3) := by
        rw [show v 0 + v 1 = -(v 2 + v 3) by linear_combination hs, Valuation.map_neg]
      rw [e] at h_mem_2364 ⊢; exact max_le_valuation_add w h_mem_2364
    · exact min_le_of_left_le (max_le_valuation_add w (not_lt.mp hb1))
  have hs0 : 0 < scaled_from_cols_weight_le w v := by
    unfold scaled_from_cols_weight_le
    refine zero_lt_iff.mpr (div_ne_zero (ne_of_gt (lt_min ?_ ?_)) lie_103.ne')
    · exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (eva_108 0)))
        (le_max_left _ _)
    · exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (eva_108 2)))
        (le_max_left _ _)
  have hT : (scaled_from_cols_weight_le w v * f670928 D w v) ^ 14 ≤
      ((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / scaled_from_cols_weight_le w v ^ 5) ^ 7 := by
    rw [show (scaled_from_cols_weight_le w v * f670928 D w v) ^ 14 = ((scaled_from_cols_weight_le w v * f670928 D w v) ^ 2) ^ 7 by rw [← pow_mul]]
    refine pow_le_pow_left' ?_ 7
    have e : (scaled_from_cols_weight_le w v * f670928 D w v) ^ 2 = scaled_from_cols_weight_le w v ^ 7 * f670928 D w v ^ 2 / scaled_from_cols_weight_le w v ^ 5 := by
      rw [eq_div_iff (pow_ne_zero 5 hs0.ne')]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [e]
    exact (div_le_div_iff_of_pos_right (pow_pos hs0 5)).mpr
      (mul_le_mul_left (pow_le_pow_left' hsN 7) _)
  have blo_104 : max (valuation_threshold_1 D w δ (v ∘ Equiv.swap 0 1)) (max (scaled_from_cols_weight_le w v * f670928 D w v) (o153732 D w v)) =
      max (valuation_threshold_1 D w δ v) (max (scaled_from_cols_weight_le w v * f670928 D w v) (o153732 D w v)) := by
    by_cases h0 : w (v 0) = n746359 w v
    · exact strict_height_gap_estimate D w δ v wed_100 hap h2 hn hN hN' h0 hD
    · by_cases h1 : w (v 1) = n746359 w v
      · have hu : Com_101 D (v ∘ Equiv.swap 0 1) := (valuation_invariants_perm D w v _).2.2 wed_100
        have h_loc_23247 : (v ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = v := by
          funext i; simp [Equiv.swap_apply_self]
        have := strict_height_gap_estimate D w δ (v ∘ Equiv.swap 0 1) hu hap h2 (by rw [hnn, hep]; exact hn)
          hN' (by rw [h_loc_23247]; exact hN) (by rw [hnA]; exact h1) hD
        rw [h_loc_23247, aev_102, hep, hnn] at this
        exact this.symm
      · exact corner_failure_comparison D w δ v wed_100 hN hN' (lt_of_le_of_ne (coordinate_le_height w v 0) h0)
          (lt_of_le_of_ne (coordinate_le_height w v 1) h1) hD
  unfold strict_valuation_product_bounds
  rw [hep, hnn, aev_102, hbe, hnA]
  exact max_mixed_power_identity _ _ _ _ _ _ hn.le hT blo_104

theorem mixed_powers_le_product_pow (f670928 nn sc j : Γ) (eva_108 : nn ≤ f670928) (aev_102 : sc ≤ 1) (hj : j ≤ nn) :
    (sc * f670928) ^ 6 * j ^ 8 ≤ (f670928 * nn) ^ 7 ∧ j ^ 14 ≤ (f670928 * nn) ^ 7 := by
  constructor
  · calc (sc * f670928) ^ 6 * j ^ 8 ≤ (1 * f670928) ^ 6 * nn ^ 8 := by gcongr
      _ = f670928 ^ 6 * nn ^ 7 * nn := by rw [one_mul, pow_succ nn      7, mul_assoc]
      _ ≤ f670928 ^ 6 * nn ^ 7 * f670928 := by gcongr
      _ = (f670928 * nn) ^ 7 := by rw [mul_pow, pow_succ f670928 6, mul_right_comm]
  · calc j ^ 14 ≤ nn ^ 14 := by gcongr
      _ = nn ^ 7 * nn ^ 7 := by rw [← pow_add]
      _ ≤ f670928 ^ 7 * nn ^ 7 := by gcongr
      _ = (f670928 * nn) ^ 7 := by rw [mul_pow]

theorem mixed_powers_le_quotient_pow (f670928 sc j γ : Γ) (aev_102 : sc ≠ 0) (hγ : γ ≤ sc)
    (hj : j * sc ^ 6 ≤ γ ^ 7 * f670928) :
    (sc * f670928) ^ 6 * j ^ 8 ≤ (γ ^ 7 * f670928 ^ 2 / sc ^ 5) ^ 7 ∧
      j ^ 14 ≤ (γ ^ 7 * f670928 ^ 2 / sc ^ 5) ^ 7 := by
  have hs : (0 : Γ) < sc := zero_lt_iff.2 aev_102
  have h_le_2910 : (0 : Γ) < sc ^ 35 := pow_pos hs 35
  have e : (γ ^ 7 * f670928 ^ 2 / sc ^ 5) ^ 7 = γ ^ 49 * f670928 ^ 14 / sc ^ 35 := by
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [e]
  constructor
  · rw [le_div_iff₀ h_le_2910]
    refine (mul_le_mul_iff_of_pos_right (pow_pos hs 7)).1 ?_
    calc (sc * f670928) ^ 6 * j ^ 8 * sc ^ 35 * sc ^ 7 = f670928 ^ 6 * (j * sc ^ 6) ^ 8 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ f670928 ^ 6 * (γ ^ 7 * f670928) ^ 8 := by gcongr
      _ = γ ^ 49 * f670928 ^ 14 * γ ^ 7 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ γ ^ 49 * f670928 ^ 14 * sc ^ 7 := by gcongr
  · rw [le_div_iff₀ h_le_2910]
    refine (mul_le_mul_iff_of_pos_right (pow_pos hs 49)).1 ?_
    calc j ^ 14 * sc ^ 35 * sc ^ 49 = (j * sc ^ 6) ^ 14 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ (γ ^ 7 * f670928) ^ 14 := by gcongr
      _ = γ ^ 49 * γ ^ 49 * f670928 ^ 14 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ γ ^ 49 * sc ^ 49 * f670928 ^ 14 := by gcongr
      _ = γ ^ 49 * f670928 ^ 14 * sc ^ 49 := by rw [mul_right_comm]

theorem sup_comp_perm_1 {α : Type} [SemilatticeSup α] [OrderBot α] (f : Fin 4 → α)
    (σ : Equiv.Perm (Fin 4)) : (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem log_deriv_div_explicit_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : exists_integral_adjoint_separator D (a / b) = D a / a - D b / b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  unfold exists_integral_adjoint_separator
  have hab : a / b ≠ 0 := div_ne_zero ha hb
  field_simp
  field_simp at h
  linear_combination (-1) * h

theorem delta_neg_one_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have h2 : w (δ (1 + -1) - δ 1 - δ (-1)) ≤ w 2 := by
    have := hap.add 1 (-1)
    simpa using this
  have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by
    rw [add_neg_cancel, h0]; ring
  rw [e]
  exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h2) h1

theorem delta_sub_error_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (b g : F) (hbg : w b ≤ w g) : w (δ (b - g) - δ b + δ g) ≤ w 2 * w g := by
  have h1 : w (δ (b + -g) - δ b - δ (-g)) ≤ w 2 * w g := by
    have := hap.add b (-g)
    rwa [Valuation.map_neg, max_eq_right hbg] at this
  have h2 : w (δ (-1 * g) - -1 * δ g - g * δ (-1)) ≤ w 2 * w g := by
    have := hap.mul (-1) g
    rwa [Valuation.map_neg, map_one, one_mul] at this
  have h3 : w (g * δ (-1)) ≤ w 2 * w g := by
    rw [map_mul, mul_comm]; exact mul_le_mul' (delta_neg_one_le w δ hap) le_rfl
  have e : δ (b - g) - δ b + δ g = (δ (b + -g) - δ b - δ (-g)) +
      (δ (-1 * g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by
    rw [neg_one_mul, ← sub_eq_add_neg]; ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ h1 h2) h3

theorem nonzero_pair_sum_identity {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (u0 u1 triple_sub_one_mul_eq_zero : F)
    (h0 : u0 ≠ 0) (h1 : u1 ≠ 0) (h3 : triple_sub_one_mul_eq_zero ≠ 0) (hbe : u0 + u1 ≠ 0) (hlt : w (u0 + u1) ≤ w u1)
    (heq : w u0 = w u1) :
    w ((u1 + u0) * sec_103 D δ (u0 / triple_sub_one_mul_eq_zero) ((u1 + u0) / triple_sub_one_mul_eq_zero) / (u0 * triple_sub_one_mul_eq_zero) +
      (u1 / u0) ^ 2 * ((u0 + u1) * sec_103 D δ (u1 / triple_sub_one_mul_eq_zero) ((u0 + u1) / triple_sub_one_mul_eq_zero) / (u1 * triple_sub_one_mul_eq_zero))) * w u1 ≤
      w (D ((u0 + u1) / triple_sub_one_mul_eq_zero)) := by
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
  rw [add_comm u1 u0]
  have hbg : w ((u0 + u1) / triple_sub_one_mul_eq_zero) ≤ w (u1 / triple_sub_one_mul_eq_zero) := by
    rw [map_div₀, map_div₀]; exact div_le_div_of_nonneg_right hlt zero_le
  have hh : u0 / triple_sub_one_mul_eq_zero = (u0 + u1) / triple_sub_one_mul_eq_zero - u1 / triple_sub_one_mul_eq_zero := by ring
  have hlo_101 := delta_sub_error_le w δ hap _ _ hbg
  rw [← hh] at hlo_101
  have hD : D (u0 / triple_sub_one_mul_eq_zero) = D ((u0 + u1) / triple_sub_one_mul_eq_zero) - D (u1 / triple_sub_one_mul_eq_zero) := by rw [hh, map_sub]
  have hδ : δ (u0 / triple_sub_one_mul_eq_zero) = (δ (u0 / triple_sub_one_mul_eq_zero) - δ ((u0 + u1) / triple_sub_one_mul_eq_zero) + δ (u1 / triple_sub_one_mul_eq_zero)) +
      δ ((u0 + u1) / triple_sub_one_mul_eq_zero) - δ (u1 / triple_sub_one_mul_eq_zero) := by ring
  have key : (u0 + u1) * sec_103 D δ (u0 / triple_sub_one_mul_eq_zero) ((u0 + u1) / triple_sub_one_mul_eq_zero) / (u0 * triple_sub_one_mul_eq_zero) +
      (u1 / u0) ^ 2 * ((u0 + u1) * sec_103 D δ (u1 / triple_sub_one_mul_eq_zero) ((u0 + u1) / triple_sub_one_mul_eq_zero) / (u1 * triple_sub_one_mul_eq_zero)) =
      (δ (u0 / triple_sub_one_mul_eq_zero) - δ ((u0 + u1) / triple_sub_one_mul_eq_zero) + δ (u1 / triple_sub_one_mul_eq_zero)) * D ((u0 + u1) / triple_sub_one_mul_eq_zero) * triple_sub_one_mul_eq_zero /
        (2 * u0 ^ 2) := by
    unfold sec_103 symbol
    rw [hD]
    generalize δ (u0 / triple_sub_one_mul_eq_zero) - δ ((u0 + u1) / triple_sub_one_mul_eq_zero) + δ (u1 / triple_sub_one_mul_eq_zero) = e at hδ ⊢
    rw [hδ]
    generalize δ ((u0 + u1) / triple_sub_one_mul_eq_zero) = P
    generalize δ (u1 / triple_sub_one_mul_eq_zero) = Q
    generalize D ((u0 + u1) / triple_sub_one_mul_eq_zero) = R
    generalize D (u1 / triple_sub_one_mul_eq_zero) = S
    field_simp
    ring
  rw [key]
  generalize δ (u0 / triple_sub_one_mul_eq_zero) - δ ((u0 + u1) / triple_sub_one_mul_eq_zero) + δ (u1 / triple_sub_one_mul_eq_zero) = e at hlo_101 ⊢
  have exists_norm_reduction : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  have hw1 : (0 : Γ) < w u1 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h1)
  have h_le_4175 : (0 : Γ) < w triple_sub_one_mul_eq_zero := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h3)
  have he : w e * w triple_sub_one_mul_eq_zero ≤ w 2 * w u1 := by
    rw [map_div₀] at hlo_101
    have := mul_le_mul' hlo_101 (le_refl (w triple_sub_one_mul_eq_zero))
    rwa [mul_assoc, div_mul_cancel₀ _ h_le_4175.ne'] at this
  rw [map_div₀, map_mul, map_mul, map_mul, map_pow, heq, div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos exists_norm_reduction (pow_pos hw1 2))]
  calc w e * w (D ((u0 + u1) / triple_sub_one_mul_eq_zero)) * w triple_sub_one_mul_eq_zero * w u1 =
        (w e * w triple_sub_one_mul_eq_zero) * (w (D ((u0 + u1) / triple_sub_one_mul_eq_zero)) * w u1) := by
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
    _ ≤ (w 2 * w u1) * (w (D ((u0 + u1) / triple_sub_one_mul_eq_zero)) * w u1) := by gcongr
    _ = w (D ((u0 + u1) / triple_sub_one_mul_eq_zero)) * (w 2 * w u1 ^ 2) := by
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel

theorem scaled_height_eq_min_div {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hei_103 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) :
    n746359 w v = max (w (v 1)) (w (v 3)) ∧ scaled_from_cols_weight_le w v = min (w (v 1)) (w (v 3)) / n746359 w v := by
  have hnA : n746359 w v = max (w (v 1)) (w (v 3)) := by
    unfold n746359
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · show w (v 0) ≤ _; rw [hei_103]; exact le_max_left _ _
      · exact le_max_left _ _
      · show w (v 2) ≤ _; rw [h23]; exact le_max_right _ _
      · exact le_max_right _ _
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  refine ⟨hnA, ?_⟩
  unfold scaled_from_cols_weight_le; rw [hei_103, h23, max_self, max_self]

theorem valuation_eq_of_unit_mul_1 {F : Type} [Field F] (w : Valuation F Γ) {A B r : F} (hr : w r = 1)
    (h : A = r * B) : w A = w B := by
  rw [h, map_mul, hr, one_mul]

theorem valuation_scaled_seventh_mono {F : Type} [Field F] (w : Valuation F Γ) (A z z' : F) (h : w z ≤ w z') :
    w (A * z ^ 7) ≤ w (A * z' ^ 7) := by
  rw [map_mul, map_mul, map_pow, map_pow]; gcongr

theorem weighted_log_deriv_add {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a0 a1 a3 : F} (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (h3 : a3 ≠ 0) :
    a3 * D ((a0 + a1) / a3) = (a0 + a1) * exists_integral_adjoint_separator D (a1 / a3) + a0 * exists_integral_adjoint_separator D (a0 / a1) := by
  rw [log_deriv_div_explicit_3 D h1 h3, log_deriv_div_explicit_3 D h0 h1, Derivation.leibniz_div, map_add,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem deriv_pair_sum_div {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a0 a1 a2 a3 : F} (h2 : a2 ≠ 0) (h3 : a3 ≠ 0) (hs : a0 + a1 + a2 + a3 = 0) :
    D ((a0 + a1) / a3) = -((a2 / a3) * exists_integral_adjoint_separator D (a2 / a3)) := by
  have e : a0 + a1 = -(a2 + a3) := by linear_combination hs
  rw [e, log_deriv_div_explicit_3 D h2 h3, Derivation.leibniz_div, map_neg, map_add,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem equal_pair_derivative_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (wed_100 : Com_101 D v) (hei_103 : w (v 0) = w (v 1))
    (h23 : w (v 2) = w (v 3)) (y : F) (hy : w y * w (v 1) ≤ w (D ((v 0 + v 1) / v 3))) :
    w ((∏ i, v i) * y ^ 7) * n746359 w v ^ 3 ≤ o153732 D w v ∨
      w ((∏ i, v i) * y ^ 7) * n746359 w v ^ 3 * scaled_from_cols_weight_le w v ^ 6 ≤
        (w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v := by
  have n0 := wed_100.ne 0
  have n1 := wed_100.ne 1
  have power_growth_estimate_of_le_pow := wed_100.ne 2
  have polynomial_bound_by_sixth_power := wed_100.ne 3
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := wed_100.eq; rwa [Fin.sum_univ_four] at this
  have height_bound_prod : ∏ i, v i = v 0 * v 1 * v 2 * v 3 := Fin.prod_univ_four _
  obtain ⟨hnA, aev_102⟩ := scaled_height_eq_min_div w v hei_103 h23
  have hpp : ∀ i j, pp D w v i j ≤ f670928 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have h_loc_5584 : w (v 0 / v 1) = 1 := by
    rw [map_div₀, hei_103, div_self ((Valuation.ne_zero_iff w).2 n1)]
  have h_loc_1635 : w (v 2 / v 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 polynomial_bound_by_sixth_power)]
  have p1 : (0 : Γ) < w (v 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 n1)
  have projection_eq_of_bracket_eq_zero : (0 : Γ) < w (v 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 polynomial_bound_by_sixth_power)
  have h_loc_20842 := deriv_pair_sum_div D power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power hs
  rcases le_total (w (v 3)) (w (v 1)) with hA | hB
  ·
    left
    unfold o153732
    refine le_trans ?_ (le_max_right (pp D w v 0 1) (pp D w v 2 3))
    unfold pp
    rw [hnA, max_eq_left hA, le_div_iff₀ (pow_pos p1 2)]
    have key : w ((∏ i, v i) * y ^ 7 * v 1 ^ 5) ≤ w (v 2 * v 3 * exists_integral_adjoint_separator D (v 2 / v 3) ^ 7) := by
      calc w ((∏ i, v i) * y ^ 7 * v 1 ^ 5) = w ((∏ i, v i) / v 1 ^ 2 * (y * v 1) ^ 7) := by
            congr 1; field_simp
        _ ≤ w ((∏ i, v i) / v 1 ^ 2 * D ((v 0 + v 1) / v 3) ^ 7) :=
            valuation_scaled_seventh_mono w _ _ _ (by rw [map_mul]; exact hy)
        _ = w (v 2 * v 3 * exists_integral_adjoint_separator D (v 2 / v 3) ^ 7) := by
            apply valuation_eq_of_unit_mul_1 w (r := -((v 0 / v 1) * (v 2 / v 3) ^ 7))
              (by rw [Valuation.map_neg, map_mul, map_pow, h_loc_5584, h_loc_1635, one_pow, one_mul])
            rw [h_loc_20842, height_bound_prod]; field_simp
    simpa only [map_mul, map_pow, mul_assoc, ← pow_add] using key
  ·
    have hW := weighted_log_deriv_add D n0 n1 polynomial_bound_by_sixth_power
    have h_loc_18248 : w (y * v 1 * v 3) ≤ w (v 3 * D ((v 0 + v 1) / v 3)) := by
      rw [map_mul, map_mul, map_mul, mul_comm (w (v 3))]; exact mul_le_mul' hy le_rfl
    have h_le_6269 : w (v 3 * D ((v 0 + v 1) / v 3)) ≤
        max (w ((v 0 + v 1) * exists_integral_adjoint_separator D (v 1 / v 3))) (w (v 0 * exists_integral_adjoint_separator D (v 0 / v 1))) := by
      rw [hW]; exact Valuation.map_add _ _ _
    rcases le_max_iff.1 (h_loc_18248.trans h_le_6269) with hi | hi
    · right
      refine le_trans ?_ (mul_le_mul' le_rfl (hpp 1 3))
      unfold pp
      rw [aev_102, hnA, max_eq_right hB, min_eq_left hB]
      have key : w ((∏ i, v i) * y ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 6) ≤
          w (((v 0 + v 1) / v 3) ^ 7 * (v 1 * v 3 * exists_integral_adjoint_separator D (v 1 / v 3) ^ 7 / v 3 ^ 2)) := by
        calc w ((∏ i, v i) * y ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 6) =
              w ((∏ i, v i) * v 3 ^ 3 * (v 1 / v 3) ^ 6 / (v 1 * v 3) ^ 7 *
                (y * v 1 * v 3) ^ 7) := by
              congr 1; field_simp
          _ ≤ w ((∏ i, v i) * v 3 ^ 3 * (v 1 / v 3) ^ 6 / (v 1 * v 3) ^ 7 *
                ((v 0 + v 1) * exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7) := valuation_scaled_seventh_mono w _ _ _ hi
          _ = w (((v 0 + v 1) / v 3) ^ 7 * (v 1 * v 3 * exists_integral_adjoint_separator D (v 1 / v 3) ^ 7 / v 3 ^ 2)) := by
              apply valuation_eq_of_unit_mul_1 w (r := (v 0 / v 1) * (v 2 / v 3))
                (by rw [map_mul, h_loc_5584, h_loc_1635, one_mul])
              rw [height_bound_prod]; field_simp
      simpa only [map_mul, map_pow, map_div₀] using key
    · left
      unfold o153732
      refine le_trans ?_ (le_max_left (pp D w v 0 1) (pp D w v 2 3))
      unfold pp
      rw [hnA, max_eq_right hB, le_div_iff₀ (pow_pos projection_eq_of_bracket_eq_zero 2)]
      have key : w ((∏ i, v i) * y ^ 7 * v 3 ^ 5) ≤ w (v 0 * v 1 * exists_integral_adjoint_separator D (v 0 / v 1) ^ 7) := by
        calc w ((∏ i, v i) * y ^ 7 * v 3 ^ 5) =
              w ((∏ i, v i) * v 3 ^ 5 / (v 1 * v 3) ^ 7 * (y * v 1 * v 3) ^ 7) := by
              congr 1; field_simp
          _ ≤ w ((∏ i, v i) * v 3 ^ 5 / (v 1 * v 3) ^ 7 * (v 0 * exists_integral_adjoint_separator D (v 0 / v 1)) ^ 7) :=
              valuation_scaled_seventh_mono w _ _ _ hi
          _ = w (v 0 * v 1 * exists_integral_adjoint_separator D (v 0 / v 1) ^ 7) := by
              apply valuation_eq_of_unit_mul_1 w (r := (v 0 / v 1) ^ 7 * (v 2 / v 3))
                (by rw [map_mul, map_pow, h_loc_5584, h_loc_1635, one_pow, one_mul])
              rw [height_bound_prod]; field_simp
      simpa only [map_mul, map_pow, mul_assoc, ← pow_add] using key

theorem dyadic_pair_estimate_1 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : NaturalScalarFamilyCondition) (wed_100 : Com_101 D v)
    (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q) (hn : o153732 D w v < f670928 D w v)
    (hN : SquareCornerBounds D w v) : strict_valuation_product_bounds D w δ (v ∘ Equiv.swap 0 1) = strict_valuation_product_bounds D w δ v := by
  have n0 := wed_100.ne 0
  have n1 := wed_100.ne 1
  have polynomial_bound_by_sixth_power := wed_100.ne 3
  have hbe : v 0 + v 1 ≠ 0 := wed_100.off 0 1 (by decide)
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := wed_100.eq; rwa [Fin.sum_univ_four] at this
  have hb1 : w (v 0 + v 1) < w (v 1) := hN.2.1
  have h_mem_2364 : w (v 0 + v 1) < w (v 3) := hN.2.2
  have hei_103 : w (v 0) = w (v 1) := by
    have e : v 0 = (v 0 + v 1) + -v 1 := by ring
    conv_lhs => rw [e]
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have h23 : w (v 2) = w (v 3) := by
    have e : v 2 = -(v 0 + v 1) + -v 3 := by linear_combination hs
    conv_lhs => rw [e]
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  have p1 : (0 : Γ) < w (v 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 n1)
  have projection_eq_of_bracket_eq_zero : (0 : Γ) < w (v 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 polynomial_bound_by_sixth_power)
  obtain ⟨hnA, aev_102⟩ := scaled_height_eq_min_div w v hei_103 h23
  have e0 : (v ∘ Equiv.swap 0 1) 0 = v 1 := by simp
  have e1 : (v ∘ Equiv.swap 0 1) 1 = v 0 := by simp
  have e2 : (v ∘ Equiv.swap 0 1) 2 = v 2 := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have spe_100 : (v ∘ Equiv.swap 0 1) 3 = v 3 := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have h_le_1322 : n746359 w (v ∘ Equiv.swap 0 1) = n746359 w v :=
    sup_comp_perm_1 (fun i => w (v i)) (Equiv.swap 0 1)
  have h_le_3187 : f670928 D w (v ∘ Equiv.swap 0 1) = f670928 D w v := (valuation_invariants_perm D w v (Equiv.swap 0 1)).1
  have h_loc_387 : pp D w (v ∘ Equiv.swap 0 1) 0 1 = pp D w v 0 1 := by
    unfold pp
    rw [h_le_1322, e0, e1]
    congr 1
    rw [log_deriv_div_explicit_3 D n1 n0, log_deriv_div_explicit_3 D n0 n1]
    have e : v 1 * v 0 * (D (v 1) / v 1 - D (v 0) / v 0) ^ 7 =
        -(v 0 * v 1 * (D (v 0) / v 0 - D (v 1) / v 1) ^ 7) := by ring
    rw [e, Valuation.map_neg]
  have h_loc_21005 : pp D w (v ∘ Equiv.swap 0 1) 2 3 = pp D w v 2 3 := by
    unfold pp
    rw [h_le_1322, e2, spe_100]
  have hnn' : o153732 D w (v ∘ Equiv.swap 0 1) = o153732 D w v := by
    unfold o153732
    rw [h_loc_387, h_loc_21005]
  have h_ne_zero_706 : scaled_from_cols_weight_le w (v ∘ Equiv.swap 0 1) = scaled_from_cols_weight_le w v := by
    unfold scaled_from_cols_weight_le
    rw [h_le_1322, e0, e1, e2, spe_100, max_comm (w (v 1))]
  have h_loc_18397 : (v ∘ Equiv.swap 0 1) 0 + (v ∘ Equiv.swap 0 1) 1 = v 0 + v 1 := by
    rw [e0, e1, add_comm]
  have hN' : SquareCornerBounds D w (v ∘ Equiv.swap 0 1) := by
    refine ⟨by rw [hnn', h_le_3187]; exact hn, ?_, ?_⟩
    · rw [h_loc_18397, e1, hei_103]; exact hb1
    · rw [h_loc_18397, spe_100]; exact h_mem_2364
  have h_loc_17436 : ∏ i, (v ∘ Equiv.swap 0 1) i = ∏ i, v i := Equiv.prod_comp (Equiv.swap 0 1) v
  have hjs : valuation_threshold_1 D w δ v = w ((∏ i, v i) * distinguished_field_element_5 D δ v ^ 7) * n746359 w v ^ 3 := by
    unfold valuation_threshold_1; rw [if_pos hN]
  have hlo_147 : valuation_threshold_1 D w δ (v ∘ Equiv.swap 0 1) =
      w ((∏ i, v i) * distinguished_field_element_5 D δ (v ∘ Equiv.swap 0 1) ^ 7) * n746359 w v ^ 3 := by
    unfold valuation_threshold_1; rw [if_pos hN', h_loc_17436, h_le_1322]
  have h_loc_20578 : scaled_from_cols_weight_le w v ≤ 1 := by
    rw [aev_102, div_le_one₀ (by rw [hnA]; exact lt_max_of_lt_left p1), hnA]; exact min_le_max
  have hne_108 : scaled_from_cols_weight_le w v ≠ 0 := by
    rw [aev_102]
    exact div_ne_zero (lt_min p1 projection_eq_of_bracket_eq_zero).ne' (by rw [hnA]; exact (lt_max_of_lt_left p1).ne')
  have hγ : w (v 0 + v 1) / n746359 w v ≤ scaled_from_cols_weight_le w v := by
    rw [aev_102]; exact div_le_div_of_nonneg_right (le_min hb1.le h_mem_2364.le) zero_le
  have height_parameter_estimate_1 : ∀ y, w y * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) →
      max ((scaled_from_cols_weight_le w v * f670928 D w v) ^ 6 * (w ((∏ i, v i) * y ^ 7) * n746359 w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * y ^ 7) * n746359 w v ^ 3) ^ 14) ≤
      max ((f670928 D w v * o153732 D w v) ^ 7)
        (((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / scaled_from_cols_weight_le w v ^ 5) ^ 7) := by
    intro y hy
    rcases equal_pair_derivative_estimate D w v wed_100 hei_103 h23 y hy with h | h
    · have := mixed_powers_le_product_pow (f670928 D w v) (o153732 D w v) (scaled_from_cols_weight_le w v) _ hn.le h_loc_20578 h
      exact max_le (this.1.trans (le_max_left _ _)) (this.2.trans (le_max_left _ _))
    · have := mixed_powers_le_quotient_pow (f670928 D w v) (scaled_from_cols_weight_le w v) _ _ hne_108 hγ h
      exact max_le (this.1.trans (le_max_right _ _)) (this.2.trans (le_max_right _ _))
  have hz : strict_valuation_product_bounds D w δ v = max (max ((f670928 D w v * o153732 D w v) ^ 7)
      (((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / scaled_from_cols_weight_le w v ^ 5) ^ 7))
      (max ((scaled_from_cols_weight_le w v * f670928 D w v) ^ 6 * (w ((∏ i, v i) * distinguished_field_element_5 D δ v ^ 7) * n746359 w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * distinguished_field_element_5 D δ v ^ 7) * n746359 w v ^ 3) ^ 14)) := by
    unfold strict_valuation_product_bounds; rw [hjs]
  have hz' : strict_valuation_product_bounds D w δ (v ∘ Equiv.swap 0 1) = max (max ((f670928 D w v * o153732 D w v) ^ 7)
      (((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / scaled_from_cols_weight_le w v ^ 5) ^ 7))
      (max ((scaled_from_cols_weight_le w v * f670928 D w v) ^ 6 *
          (w ((∏ i, v i) * distinguished_field_element_5 D δ (v ∘ Equiv.swap 0 1) ^ 7) * n746359 w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * distinguished_field_element_5 D δ (v ∘ Equiv.swap 0 1) ^ 7) * n746359 w v ^ 3) ^ 14)) := by
    unfold strict_valuation_product_bounds; rw [hlo_147, h_le_3187, hnn', h_ne_zero_706, h_loc_18397, h_le_1322]
  by_cases hX : w (distinguished_field_element_5 D δ (v ∘ Equiv.swap 0 1)) = w (distinguished_field_element_5 D δ v)
  · rw [hz, hz']
    simp only [map_mul, map_pow, hX]
  · have hk : w (distinguished_field_element_5 D δ (v ∘ Equiv.swap 0 1) + (v 1 / v 0) ^ 2 * distinguished_field_element_5 D δ v) * w (v 1) ≤
        w (D ((v 0 + v 1) / v 3)) := by
      have hX' : distinguished_field_element_5 D δ (v ∘ Equiv.swap 0 1) =
          (v 1 + v 0) * sec_103 D δ (v 0 / v 3) ((v 1 + v 0) / v 3) / (v 0 * v 3) := by
        unfold distinguished_field_element_5; rw [e0, e1, spe_100]
      rw [hX']
      exact nonzero_pair_sum_identity D w δ hap (v 0) (v 1) (v 3) n0 n1 polynomial_bound_by_sixth_power hbe hb1.le hei_103
    have h_loc_9693 : w ((v 1 / v 0) ^ 2 * distinguished_field_element_5 D δ v) = w (distinguished_field_element_5 D δ v) := by
      rw [map_mul, map_pow, map_div₀, hei_103, div_self p1.ne', one_pow, one_mul]
    rw [Valuation.map_add_of_distinct_val _ (by rw [h_loc_9693]; exact hX)] at hk
    have hy' : w (distinguished_field_element_5 D δ (v ∘ Equiv.swap 0 1)) * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) :=
      le_trans (mul_le_mul' (le_max_left _ _) le_rfl) hk
    have hy : w (distinguished_field_element_5 D δ v) * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) := by
      rw [← h_loc_9693]; exact le_trans (mul_le_mul' (le_max_right _ _) le_rfl) hk
    rw [hz, hz', max_eq_left (height_parameter_estimate_1 _ hy), max_eq_left (height_parameter_estimate_1 _ hy')]

theorem two_ne_zero_1 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
  rwa [map_ofNat, map_zero] at h

theorem log_derivative_div {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : exists_integral_adjoint_separator D (a / b) = exists_integral_adjoint_separator D a - exists_integral_adjoint_separator D b := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem derivation_div_self {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a : F} (ha : a ≠ 0) : exists_integral_adjoint_separator D (a / a) = 0 := by
  simp [exists_integral_adjoint_separator, div_self ha]

theorem pair_height_symm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [log_derivative_div D (hu i) (hu j), log_derivative_div D (hu j) (hu i),
    show u j * u i * (exists_integral_adjoint_separator D (u j) - exists_integral_adjoint_separator D (u i)) ^ 7 =
      -(u i * u j * (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u j)) ^ 7) by ring,
    Valuation.map_neg]

theorem quotient_symbol_valuation {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) {a b c : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (sec_103 D δ (a / c) (b / c) - ((δ a / a - δ c / c) * (exists_integral_adjoint_separator D b - exists_integral_adjoint_separator D c) -
      (δ b / b - δ c / c) * (exists_integral_adjoint_separator D a - exists_integral_adjoint_separator D c)) / 2) ≤
      max (w (exists_integral_adjoint_separator D (a / c))) (w (exists_integral_adjoint_separator D (b / c))) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_1 (K := K)
  have exists_norm_reduction : 0 < w 2 := (Valuation.pos_iff w).mpr h2
  have h_loc_7203 : w (δ a - a / c * δ c - c * δ (a / c)) ≤ w 2 * w a := by
    have := hap.mul (a / c) c
    rwa [← Valuation.map_mul, div_mul_cancel₀ a hc] at this
  have h_loc_19195 : w (δ b - b / c * δ c - c * δ (b / c)) ≤ w 2 * w b := by
    have := hap.mul (b / c) c
    rwa [← Valuation.map_mul, div_mul_cancel₀ b hc] at this
  have key : sec_103 D δ (a / c) (b / c) - ((δ a / a - δ c / c) * exists_integral_adjoint_separator D (b / c) -
      (δ b / b - δ c / c) * exists_integral_adjoint_separator D (a / c)) / 2 =
      ((δ b - b / c * δ c - c * δ (b / c)) / b * exists_integral_adjoint_separator D (a / c) -
        (δ a - a / c * δ c - c * δ (a / c)) / a * exists_integral_adjoint_separator D (b / c)) / 2 := by
    unfold sec_103 symbol exists_integral_adjoint_separator
    field_simp
    ring
  rw [← log_derivative_div D hb hc, ← log_derivative_div D ha hc, key, map_div₀,
    div_le_iff₀ exists_norm_reduction]
  refine (w.map_sub _ _).trans ?_
  have hb' : w ((δ b - b / c * δ c - c * δ (b / c)) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).mpr hb)]; exact h_loc_19195
  have ha' : w ((δ a - a / c * δ c - c * δ (a / c)) / a) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).mpr ha)]; exact h_loc_7203
  rw [Valuation.map_mul, Valuation.map_mul]
  apply max_le
  · calc _ ≤ w 2 * w (exists_integral_adjoint_separator D (a / c)) := mul_le_mul' hb' le_rfl
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul' (le_max_left _ _) le_rfl
  · calc _ ≤ w 2 * w (exists_integral_adjoint_separator D (b / c)) := mul_le_mul' ha' le_rfl
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul' (le_max_right _ _) le_rfl

theorem tuple_height_pos {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (i : Fin 4) : 0 < n746359 w u := by
  exact lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hu i))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i))

theorem valuation_coordinate_le_max_1 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem height_comp_perm_1 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => valuation_coordinate_le_max_1 w u (σ i)
  · refine Finset.sup_le fun i _ => ?_
    have := valuation_coordinate_le_max_1 w (u ∘ σ) (σ.symm i)
    simpa using this

theorem ratio_derivative_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) :
    w ((∏ m, u m) * exists_integral_adjoint_separator D (u i / u j) ^ 7) / n746359 w u ^ 4 =
      pp D w u i j * (w (u k * u l) / n746359 w u ^ 2) := by
  unfold pp
  rw [hP, show u i * u j * (u k * u l) * exists_integral_adjoint_separator D (u i / u j) ^ 7 =
      u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7 * (u k * u l) by ring, Valuation.map_mul,
    show n746359 w u ^ 4 = n746359 w u ^ 2 * n746359 w u ^ 2 by rw [← pow_add], mul_div_mul_comm]

theorem cross_product_le_block_height {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) :
    w (u k * u l) / n746359 w u ^ 2 ≤ scaled_from_cols_weight_le w u := by
  have hn := tuple_height_pos w u hu 0
  have hA : w (u k) ≤ max (w (u 0)) (w (u 1)) := by
    rcases hk with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hB : w (u l) ≤ max (w (u 2)) (w (u 3)) := by
    rcases hl with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hM : max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ n746359 w u :=
    max_le (max_le (valuation_coordinate_le_max_1 w u 0) (valuation_coordinate_le_max_1 w u 1))
      (max_le (valuation_coordinate_le_max_1 w u 2) (valuation_coordinate_le_max_1 w u 3))
  unfold scaled_from_cols_weight_le
  rw [div_le_iff₀ (pow_pos hn 2), Valuation.map_mul]
  calc w (u k) * w (u l) ≤ max (w (u 0)) (w (u 1)) * max (w (u 2)) (w (u 3)) := mul_le_mul' hA hB
    _ = min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) *
        max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := (min_mul_max _ _).symm
    _ ≤ min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) * n746359 w u := mul_le_mul' le_rfl hM
    _ = _ := by rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hn.ne']

theorem pair_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) (hr : w (u k * u l) / n746359 w u ^ 2 ≤ scaled_from_cols_weight_le w u) :
    w ((∏ m, u m) * exists_integral_adjoint_separator D (u i / u j) ^ 7) / n746359 w u ^ 4 ≤
      max (scaled_from_cols_weight_le w u * f670928 D w u) (o153732 D w u) := by
  rw [ratio_derivative_product_bound D w u i j k l hP, mul_comm (scaled_from_cols_weight_le w u)]
  exact le_max_of_le_left (mul_le_mul'
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))) hr)

theorem product_bound_of_pair_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) (hpp : pp D w u i j ≤ o153732 D w u)
    (hu : ∀ i, u i ≠ 0) :
    w ((∏ m, u m) * exists_integral_adjoint_separator D (u i / u j) ^ 7) / n746359 w u ^ 4 ≤
      max (scaled_from_cols_weight_le w u * f670928 D w u) (o153732 D w u) := by
  rw [ratio_derivative_product_bound D w u i j k l hP]
  have hn := tuple_height_pos w u hu 0
  have hr : w (u k * u l) / n746359 w u ^ 2 ≤ 1 := by
    rw [div_le_one₀ (pow_pos hn 2), Valuation.map_mul, pow_two]
    exact mul_le_mul' (valuation_coordinate_le_max_1 w u k) (valuation_coordinate_le_max_1 w u l)
  exact le_max_of_le_right (by simpa using mul_le_mul' hpp hr)

theorem weighted_log_deriv_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    w ((∏ m, u m) * exists_integral_adjoint_separator D (u i / u j) ^ 7) / n746359 w u ^ 4 ≤
      max (scaled_from_cols_weight_le w u * f670928 D w u) (o153732 D w u) := by
  have hei_103 : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
  have hlo_156 : pp D w u 1 0 ≤ o153732 D w u := (pair_height_symm D w u hu 1 0).trans_le hei_103
  have h23 : pp D w u 2 3 ≤ o153732 D w u := le_max_right _ _
  have h32 : pp D w u 3 2 ≤ o153732 D w u := (pair_height_symm D w u hu 3 2).trans_le h23
  have h_loc_1488 := cross_product_le_block_height w u hu 0 2 (by simp) (by simp)
  have hlo_114 := cross_product_le_block_height w u hu 0 3 (by simp) (by simp)
  have hle_128 := cross_product_le_block_height w u hu 1 2 (by simp) (by simp)
  have h_loc_5799 := cross_product_le_block_height w u hu 1 3 (by simp) (by simp)
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue]
  all_goals first
    | (rw [div_self (hu _)]; simp [exists_integral_adjoint_separator])
    | (refine product_bound_of_pair_le D w u _ _ 2 3 ?_ hei_103 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine product_bound_of_pair_le D w u _ _ 2 3 ?_ hlo_156 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine product_bound_of_pair_le D w u _ _ 0 1 ?_ h23 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine product_bound_of_pair_le D w u _ _ 0 1 ?_ h32 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine pair_product_estimate D w u _ _ 0 2 ?_ h_loc_1488; simp only [Fin.prod_univ_four]; ring1)
    | (refine pair_product_estimate D w u _ _ 0 3 ?_ hlo_114; simp only [Fin.prod_univ_four]; ring1)
    | (refine pair_product_estimate D w u _ _ 1 2 ?_ hle_128; simp only [Fin.prod_univ_four]; ring1)
    | (refine pair_product_estimate D w u _ _ 1 3 ?_ h_loc_5799; simp only [Fin.prod_univ_four]; ring1)

theorem sup_log_deriv_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    w (∏ m, u m) * (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (exists_integral_adjoint_separator D (u c.1 / u c.2))) ^ 7 /
      n746359 w u ^ 4 ≤ max (scaled_from_cols_weight_le w u * f670928 D w u) (o153732 D w u) := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => w (exists_integral_adjoint_separator D (u c.1 / u c.2)))
  rw [hc]
  have := weighted_log_deriv_bound D w u hu c.1 c.2
  rwa [Valuation.map_mul, Valuation.map_pow] at this

theorem max_weighted_pow_eq {F : Type} [Field F] (w : Valuation F Γ) (P : F) (N T E : Γ) (x y ζ : F)
    (hζ : w ζ = 1) (h : w (x + ζ * y) ≤ E) (hE : w P * E ^ 7 / N ≤ T) :
    max (w (P * x ^ 7) / N) T = max (w (P * y ^ 7) / N) T := by
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
  by_cases hxy : w x = w y
  · rw [hxy]
  · have hy' : w (ζ * y) = w y := by rw [Valuation.map_mul, hζ, one_mul]
    have hmax : w (x + ζ * y) = max (w x) (w y) := by
      rw [← hy']; exact w.map_add_of_distinct_val (by rwa [hy'])
    have hx : w x ≤ E := (le_max_left _ _).trans (hmax ▸ h)
    have hy : w y ≤ E := (le_max_right _ _).trans (hmax ▸ h)
    have mono : ∀ t, t ≤ E → w P * t ^ 7 / N ≤ T := fun t ht => le_trans (by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' ht 7)) le_rfl) hE
    rw [max_eq_right (mono _ hx), max_eq_right (mono _ hy)]

theorem max_pow_fourteen_identity (e n s j t : Γ) (hn : n ≤ e) (ht : s ^ 14 ≤ t) :
    max (max ((e * n) ^ 7) t) (max (s ^ 6 * j ^ 8) (j ^ 14)) =
      max (max ((e * n) ^ 7) t) (max j (max s n) ^ 14) := by
  have hp : ∀ a b : Γ, max a b ^ 14 = max (a ^ 14) (b ^ 14) := fun a b =>
    (pow_left_mono 14).map_max
  rw [hp, hp]
  have hnn : n ^ 14 ≤ (e * n) ^ 7 := by
    rw [mul_pow, show n ^ 14 = n ^ 7 * n ^ 7 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' hn 7) le_rfl
  have hsj : s ^ 6 * j ^ 8 ≤ max (s ^ 14) (j ^ 14) := by
    rcases le_total s j with h | h
    · calc s ^ 6 * j ^ 8 ≤ j ^ 6 * j ^ 8 := mul_le_mul' (pow_le_pow_left' h 6) le_rfl
        _ = j ^ 14 := by rw [← pow_add]
        _ ≤ _ := le_max_right _ _
    · calc s ^ 6 * j ^ 8 ≤ s ^ 6 * s ^ 8 := mul_le_mul' le_rfl (pow_le_pow_left' h 8)
        _ = s ^ 14 := by rw [← pow_add]
        _ ≤ _ := le_max_left _ _
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    apply max_le
    · refine hsj.trans (max_le ?_ ?_)
      · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left le_rfl))
      · exact le_max_of_le_right (le_max_of_le_left le_rfl)
    · exact le_max_of_le_right (le_max_of_le_left le_rfl)
  · apply max_le (le_max_left _ _)
    apply max_le
    · exact le_max_of_le_right (le_max_right _ _)
    · apply max_le
      · exact le_max_of_le_left (le_max_of_le_right ht)
      · exact le_max_of_le_left (le_max_of_le_left hnn)

theorem height_pos_1 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) : 0 < scaled_from_cols_weight_le w u := by
  have h0 := (Valuation.pos_iff w).mpr (hu 0)
  have h2 := (Valuation.pos_iff w).mpr (hu 2)
  unfold scaled_from_cols_weight_le
  exact zero_lt_iff.mpr (div_ne_zero
    (lt_min (lt_max_of_lt_left h0) (lt_max_of_lt_left h2)).ne'
    (tuple_height_pos w u hu 0).ne')

theorem height_of_pair_max_le_sum {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hs : min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ w (u 0 + u 1)) :
    (scaled_from_cols_weight_le w u * f670928 D w u) ^ 14 ≤
      ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5) ^ 7 := by
  have aev_102 := height_pos_1 w u hu
  have h1 : scaled_from_cols_weight_le w u ≤ w (u 0 + u 1) / n746359 w u := by
    unfold scaled_from_cols_weight_le; rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hs le_rfl
  have e1 : scaled_from_cols_weight_le w u ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5 = (scaled_from_cols_weight_le w u * f670928 D w u) ^ 2 := by
    rw [show scaled_from_cols_weight_le w u ^ 7 = scaled_from_cols_weight_le w u ^ 5 * scaled_from_cols_weight_le w u ^ 2 by rw [← pow_add], mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero 5 aev_102.ne'), mul_pow]
  calc (scaled_from_cols_weight_le w u * f670928 D w u) ^ 14 = ((scaled_from_cols_weight_le w u * f670928 D w u) ^ 2) ^ 7 := by rw [← pow_mul]
    _ = (scaled_from_cols_weight_le w u ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5) ^ 7 := by rw [e1]
    _ ≤ _ := pow_le_pow_left' (by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' h1 7) le_rfl)                     le_rfl) 7

theorem max_valuation_le_add {F : Type} [Field F] (w : Valuation F Γ) (a b : F)
    (h : w b ≤ w (a + b)) : max (w a) (w b) ≤ w (a + b) := by
  refine max_le ?_ h
  have := w.map_sub (a + b) b
  rw [add_sub_cancel_right] at this
  exact this.trans (max_le le_rfl h)

theorem value_eq_of_add_lt {F : Type} [Field F] (w : Valuation F Γ) (a b : F)
    (h : w (a + b) < w a) : w b = w a := by
  by_contra eva_108
  rcases lt_or_gt_of_ne eva_108 with hlt | hgt
  · rw [w.map_add_eq_of_lt_left hlt] at h; exact lt_irrefl _ h
  · rw [w.map_add_eq_of_lt_right hgt] at h; exact lt_irrefl _ (h.trans hgt)

theorem pair_max_of_corner_failure {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Com_101 D u) (hn : o153732 D w u < f670928 D w u)
    (hN : ¬ SquareCornerBounds D w u) :
    min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ w (u 0 + u 1) := by
  have heq : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination heq
  unfold SquareCornerBounds at hN
  push Not at hN
  by_cases h1 : w (u 0 + u 1) < w (u 1)
  · have h3 := hN hn h1
    refine min_le_of_right_le ?_
    have := max_valuation_le_add w (u 2) (u 3) (by rw [h23, Valuation.map_neg]; exact h3)
    rwa [h23, Valuation.map_neg] at this
  · exact min_le_of_left_le (max_valuation_le_add w (u 0) (u 1) (not_lt.mp h1))

theorem log_deriv_ratio_chain {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hab : a + b ≠ 0)
    (hsum : a + b + c + d = 0) :
    exists_integral_adjoint_separator D (a / c) = exists_integral_adjoint_separator D (a / b) * (b / (a + b)) - exists_integral_adjoint_separator D (c / d) * (d / (c + d)) := by
  rw [log_derivative_div D ha hc, log_derivative_div D ha hb, log_derivative_div D hc hd]
  obtain rfl : d = -(a + b + c) := by linear_combination hsum
  rw [show c + -(a + b + c) = -(a + b) by ring]
  have hab' : -(a + b) ≠ 0 := neg_ne_zero.mpr hab
  have habc : a + b + c ≠ 0 := fun h => hd (by rw [h, neg_zero])
  have hcab : c + a + b ≠ 0 := fun h => habc (by linear_combination h)
  unfold exists_integral_adjoint_separator
  simp only [map_neg, map_add]
  field_simp
  ring

theorem valuation_div_le_one_of_height {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (x s : F)
    (hx : w x ≤ n746359 w u) (hs : n746359 w u ≤ w s) (hs0 : s ≠ 0) : w (x / s) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).mpr hs0)]
  exact hx.trans hs

theorem four_term_pair_sum_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i i' j j' : Fin 4)
    (hsum : u i + u i' + u j + u j' = 0) (hs : n746359 w u ≤ w (u i + u i')) :
    pp D w u i j ≤ max (pp D w u i i') (pp D w u j j') := by
  have hn := tuple_height_pos w u hu 0
  have hab : u i + u i' ≠ 0 := fun h => by
    rw [h, Valuation.map_zero] at hs; exact (not_le.mpr hn) hs
  have hcd : u j + u j' = -(u i + u i') := by linear_combination hsum
  have h_loc_3023 : u j + u j' ≠ 0 := by rw [hcd]; exact neg_ne_zero.mpr hab
  have hs' : n746359 w u ≤ w (u j + u j') := by rwa [hcd, Valuation.map_neg]
  have hX : w (u i * u j * (exists_integral_adjoint_separator D (u i / u i') * (u i' / (u i + u i'))) ^ 7) ≤
      w (u i * u i' * exists_integral_adjoint_separator D (u i / u i') ^ 7) := by
    have e : u i * u j * (exists_integral_adjoint_separator D (u i / u i') * (u i' / (u i + u i'))) ^ 7 =
        u i * u i' * exists_integral_adjoint_separator D (u i / u i') ^ 7 * (u j / (u i + u i') * (u i' / (u i + u i')) ^ 6) := by
      field_simp
    rw [e, Valuation.map_mul]
    refine mul_le_of_le_one_right' ?_
    rw [Valuation.map_mul, Valuation.map_pow]
    exact mul_le_one' (valuation_div_le_one_of_height w u _ _ (valuation_coordinate_le_max_1 w u j) hs hab)
      (pow_le_one' (valuation_div_le_one_of_height w u _ _ (valuation_coordinate_le_max_1 w u i') hs hab) 6)
  have hY : w (u i * u j * (exists_integral_adjoint_separator D (u j / u j') * (u j' / (u j + u j'))) ^ 7) ≤
      w (u j * u j' * exists_integral_adjoint_separator D (u j / u j') ^ 7) := by
    have e : u i * u j * (exists_integral_adjoint_separator D (u j / u j') * (u j' / (u j + u j'))) ^ 7 =
        u j * u j' * exists_integral_adjoint_separator D (u j / u j') ^ 7 * (u i / (u j + u j') * (u j' / (u j + u j')) ^ 6) := by
      field_simp
    rw [e, Valuation.map_mul]
    refine mul_le_of_le_one_right' ?_
    rw [Valuation.map_mul, Valuation.map_pow]
    exact mul_le_one' (valuation_div_le_one_of_height w u _ _ (valuation_coordinate_le_max_1 w u i) hs' h_loc_3023)
      (pow_le_one' (valuation_div_le_one_of_height w u _ _ (valuation_coordinate_le_max_1 w u j') hs' h_loc_3023) 6)
  have key : ∀ X Y : F, w (u i * u j * (X - Y) ^ 7) ≤
      max (w (u i * u j * X ^ 7)) (w (u i * u j * Y ^ 7)) := by
    intro X Y
    simp only [Valuation.map_mul, Valuation.map_pow]
    rcases le_total (w X) (w Y) with h | h
    · exact le_max_of_le_right (mul_le_mul' le_rfl
        (pow_le_pow_left' ((w.map_sub X Y).trans (max_le h le_rfl)) 7))
    · exact le_max_of_le_left (mul_le_mul' le_rfl
        (pow_le_pow_left' ((w.map_sub X Y).trans (max_le le_rfl h)) 7))
  have mono : Monotone fun x : Γ => x / n746359 w u ^ 2 := fun a b h => by
    simp only [div_eq_mul_inv]; exact mul_le_mul' h le_rfl
  unfold pp
  rw [log_deriv_ratio_chain D (hu i) (hu i') (hu j) (hu j') hab hsum, ← mono.map_max]
  exact mono ((key _ _).trans (max_le_max hX hY))

theorem derivative_norm_le_pair_norm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Com_101 D u) (hs : n746359 w u ≤ w (u 0 + u 1)) :
    f670928 D w u ≤ o153732 D w u := by
  have eva_108 := hu.ne
  have heq : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : n746359 w u ≤ w (u 2 + u 3) := by
    rwa [show u 2 + u 3 = -(u 0 + u 1) by linear_combination heq, Valuation.map_neg]
  have hlo_156 : n746359 w u ≤ w (u 1 + u 0) := by rwa [add_comm]
  have h32 : n746359 w u ≤ w (u 3 + u 2) := by rwa [add_comm]
  have prime_value_eq_inv : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
  have h_loc_2733 : pp D w u 1 0 ≤ o153732 D w u := (pair_height_symm D w u eva_108 1 0).trans_le prime_value_eq_inv
  have h_le_8510 : pp D w u 2 3 ≤ o153732 D w u := le_max_right _ _
  have h_le_8720 : pp D w u 3 2 ≤ o153732 D w u := (pair_height_symm D w u eva_108 3 2).trans_le h_le_8510
  unfold f670928
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue]
  all_goals first
    | (unfold pp; rw [div_self (eva_108 _)]; simp [exists_integral_adjoint_separator])
    | exact prime_value_eq_inv | exact h_loc_2733 | exact h_le_8510 | exact h_le_8720
    | exact (four_term_pair_sum_estimate D w u eva_108 0 1 2 3 (by linear_combination heq) hs).trans
        (max_le prime_value_eq_inv h_le_8510)
    | exact (four_term_pair_sum_estimate D w u eva_108 0 1 3 2 (by linear_combination heq) hs).trans
        (max_le prime_value_eq_inv h_le_8720)
    | exact (four_term_pair_sum_estimate D w u eva_108 1 0 2 3 (by linear_combination heq) hlo_156).trans
        (max_le h_loc_2733 h_le_8510)
    | exact (four_term_pair_sum_estimate D w u eva_108 1 0 3 2 (by linear_combination heq) hlo_156).trans
        (max_le h_loc_2733 h_le_8720)
    | exact (four_term_pair_sum_estimate D w u eva_108 2 3 0 1 (by linear_combination heq) h23).trans
        (max_le h_le_8510 prime_value_eq_inv)
    | exact (four_term_pair_sum_estimate D w u eva_108 2 3 1 0 (by linear_combination heq) h23).trans
        (max_le h_le_8510 h_loc_2733)
    | exact (four_term_pair_sum_estimate D w u eva_108 3 2 0 1 (by linear_combination heq) h32).trans
        (max_le h_le_8720 prime_value_eq_inv)
    | exact (four_term_pair_sum_estimate D w u eva_108 3 2 1 0 (by linear_combination heq) h32).trans
        (max_le h_le_8720 h_loc_2733)

theorem log_deriv_pair_sup {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    w (exists_integral_adjoint_separator D (u i / u j)) ≤ Finset.univ.sup fun c : Fin 4 × Fin 4 => w (exists_integral_adjoint_separator D (u c.1 / u c.2)) :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (exists_integral_adjoint_separator D (u c.1 / u c.2))) (Finset.mem_univ (i, j))

theorem valuation_mul_le_swap {F : Type} [Field F] (w : Valuation F Γ) (t e : F) (N E : Γ)
    (ht : w t ≤ N) (he : w e ≤ E) : w (t * e) ≤ E * N := by
  rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' he ht

theorem quadratic_ratio_expansion {F : Type} [Field F] (a0 a1 a2 a3 h_loc_19327 L1 L2 period_coordinate_list M0 FreeGradedGenerators M2 lie_word_functional_list : F)
    (h : a0 + a1 + a2 + a3 = 0) (h3 : a3 ≠ 0) :
    ((period_coordinate_list - L1) * (M0 - FreeGradedGenerators) - (h_loc_19327 - L1) * (lie_word_functional_list - FreeGradedGenerators)) / 2 + a2 / a3 * (((L2 - L1) * (M0 - FreeGradedGenerators) - (h_loc_19327 -
        L1) * (M2 - FreeGradedGenerators)) / 2) =
      (a1 * ((L1 - period_coordinate_list) * (M0 - lie_word_functional_list) - (h_loc_19327 - period_coordinate_list) * (FreeGradedGenerators - lie_word_functional_list)) / 2 + a2 * ((L2 - period_coordinate_list) * (M0 - lie_word_functional_list) -
          (h_loc_19327 - period_coordinate_list) * (M2 - lie_word_functional_list)) / 2 -
        a0 * ((h_loc_19327 - period_coordinate_list) * (FreeGradedGenerators - lie_word_functional_list) - (L1 - period_coordinate_list) * (M0 - lie_word_functional_list)) / 2 - a2 * ((L2 - period_coordinate_list) * (FreeGradedGenerators - lie_word_functional_list) -
            (L1 - period_coordinate_list) * (M2 - lie_word_functional_list)) / 2) / a3 := by
  obtain rfl : a0 = -(a1 + a2 + a3) := by linear_combination h
  field_simp
  ring

theorem swap_blocks_eq_permutation {F : Type} [Field F] (u : Fin 4 → F) :
    exi_116 u = u ∘ (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 :
      Equiv.Perm (Fin 4)) := by
  funext i
  fin_cases i <;> simp [exi_116, Equiv.swap_apply_of_ne_of_ne]

theorem height_rotate {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    n746359 w (exi_116 u) = n746359 w u := by
  rw [swap_blocks_eq_permutation, height_comp_perm_1]

theorem prod_rotate {F : Type} [Field F] (u : Fin 4 → F) :
    ∏ m, exi_116 u m = ∏ m, u m := by
  simp [exi_116, Fin.prod_univ_four]; ring

theorem strict_bound_eq_max {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hu : Com_101 D u) (hn : o153732 D w u < f670928 D w u)
    (hN : ¬ SquareCornerBounds D w u) :
    strict_valuation_product_bounds D w δ u = max (max ((f670928 D w u * o153732 D w u) ^ 7)
      (((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5) ^ 7))
      (max (valuation_threshold_1 D w δ u) (max (scaled_from_cols_weight_le w u * f670928 D w u) (o153732 D w u)) ^ 14) := by
  unfold strict_valuation_product_bounds
  exact max_pow_fourteen_identity _ _ _ _ _ hn.le
    (height_of_pair_max_le_sum D w u hu.ne (pair_max_of_corner_failure D w u hu hn hN))

theorem quadratic_error_estimate {F : Type} [Field F] (w : Valuation F Γ) (x y L1 L2 period_coordinate_list FreeGradedGenerators M2 lie_word_functional_list : F)
    (E : Γ) (hx : w (x - ((L1 - period_coordinate_list) * (M2 - lie_word_functional_list) - (L2 - period_coordinate_list) * (FreeGradedGenerators - lie_word_functional_list)) / 2) ≤ E)
    (hy : w (y - ((L1 - L2) * (lie_word_functional_list - M2) - (period_coordinate_list - L2) * (FreeGradedGenerators - M2)) / 2) ≤ E) :
    w (x + 1 * y) ≤ E := by
  rw [show x + 1 * y = (x - ((L1 - period_coordinate_list) * (M2 - lie_word_functional_list) - (L2 - period_coordinate_list) * (FreeGradedGenerators - lie_word_functional_list)) / 2) +
    (y - ((L1 - L2) * (lie_word_functional_list - M2) - (period_coordinate_list - L2) * (FreeGradedGenerators - M2)) / 2) by ring]
  exact Valuation.map_add_le w hx hy

theorem unit_ratio_sum_bound {F : Type} [Field F] (w : Valuation F Γ)
    (x y p1 p2 r1 r2 a0 a1 a2 a3 h_loc_19327 L1 L2 period_coordinate_list M0 FreeGradedGenerators M2 lie_word_functional_list : F) (E : Γ)
    (h : a0 + a1 + a2 + a3 = 0) (h3 : a3 ≠ 0) (hζ : w (a2 / a3) = 1)
    (ha0 : w a0 ≤ w a3) (harnack_imaginary_part : w a1 ≤ w a3) (polynomial_differentiation : w a2 ≤ w a3)
    (hx : w (x - ((period_coordinate_list - L1) * (M0 - FreeGradedGenerators) - (h_loc_19327 - L1) * (lie_word_functional_list - FreeGradedGenerators)) / 2) ≤ E)
    (hy : w (y - ((L2 - L1) * (M0 - FreeGradedGenerators) - (h_loc_19327 - L1) * (M2 - FreeGradedGenerators)) / 2) ≤ E)
    (hp1 : w (p1 - ((L1 - period_coordinate_list) * (M0 - lie_word_functional_list) - (h_loc_19327 - period_coordinate_list) * (FreeGradedGenerators - lie_word_functional_list)) / 2) ≤ E)
    (hp2 : w (p2 - ((L2 - period_coordinate_list) * (M0 - lie_word_functional_list) - (h_loc_19327 - period_coordinate_list) * (M2 - lie_word_functional_list)) / 2) ≤ E)
    (hr1 : w (r1 - ((h_loc_19327 - period_coordinate_list) * (FreeGradedGenerators - lie_word_functional_list) - (L1 - period_coordinate_list) * (M0 - lie_word_functional_list)) / 2) ≤ E)
    (rea_104 : w (r2 - ((L2 - period_coordinate_list) * (FreeGradedGenerators - lie_word_functional_list) - (L1 - period_coordinate_list) * (M2 - lie_word_functional_list)) / 2) ≤ E)
    (val_151 : w (a1 * p1 + a2 * p2) ≤ E * w a3) (valuation_condition_of_analytic_hypotheses : w (a0 * r1 + a2 * r2) ≤ E * w a3) :
    w (x + a2 / a3 * y) ≤ E := by
  have local_valuation_transfer_of_variable_family := quadratic_ratio_expansion a0 a1 a2 a3 h_loc_19327 L1 L2 period_coordinate_list M0 FreeGradedGenerators M2 lie_word_functional_list h h3
  rw [show x + a2 / a3 * y = (x - ((period_coordinate_list - L1) * (M0 - FreeGradedGenerators) - (h_loc_19327 - L1) * (lie_word_functional_list - FreeGradedGenerators)) / 2) +
      a2 / a3 * (y - ((L2 - L1) * (M0 - FreeGradedGenerators) - (h_loc_19327 - L1) * (M2 - FreeGradedGenerators)) / 2) +
      ((a1 * p1 + a2 * p2) - a1 * (p1 - ((L1 - period_coordinate_list) * (M0 - lie_word_functional_list) - (h_loc_19327 - period_coordinate_list) * (FreeGradedGenerators - lie_word_functional_list)) / 2) -
        a2 * (p2 - ((L2 - period_coordinate_list) * (M0 - lie_word_functional_list) - (h_loc_19327 - period_coordinate_list) * (M2 - lie_word_functional_list)) / 2) - (a0 * r1 + a2 * r2) +
        a0 * (r1 - ((h_loc_19327 - period_coordinate_list) * (FreeGradedGenerators - lie_word_functional_list) - (L1 - period_coordinate_list) * (M0 - lie_word_functional_list)) / 2) +
        a2 * (r2 - ((L2 - period_coordinate_list) * (FreeGradedGenerators - lie_word_functional_list) - (L1 - period_coordinate_list) * (M2 - lie_word_functional_list)) / 2)) / a3 by
      linear_combination local_valuation_transfer_of_variable_family]
  have hpos : 0 < w a3 := (Valuation.pos_iff w).mpr h3
  refine Valuation.map_add_le w (Valuation.map_add_le w hx ?_) ?_
  · rw [Valuation.map_mul, hζ, one_mul]; exact hy
  · rw [map_div₀, div_le_iff₀ hpos]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_sub_le w
      (Valuation.map_sub_le w (Valuation.map_sub_le w val_151 ?_) ?_) valuation_condition_of_analytic_hypotheses) ?_) ?_
    · exact valuation_mul_le_swap w _ _ _ _ harnack_imaginary_part hp1
    · exact valuation_mul_le_swap w _ _ _ _ polynomial_differentiation hp2
    · exact valuation_mul_le_swap w _ _ _ _ ha0 hr1
    · exact valuation_mul_le_swap w _ _ _ _ polynomial_differentiation rea_104

theorem dyadic_ratio_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : NaturalScalarFamilyCondition) (wed_100 : Com_101 D v)
    (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q) (hn : o153732 D w v < f670928 D w v)
    (hN : ¬ SquareCornerBounds D w v) : strict_valuation_product_bounds D w δ (v ∘ Equiv.swap 2 3) = strict_valuation_product_bounds D w δ v := by
  have eva_108 := wed_100.ne
  have heq : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using wed_100.eq
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (v ∘ Equiv.swap 2 3) 2 = v 3 := by simp
  have spe_100 : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  have hv' : Com_101 D (v ∘ Equiv.swap 2 3) := (valuation_invariants_perm D w v (Equiv.swap 2 3)).2.2 wed_100
  have hnA : n746359 w (v ∘ Equiv.swap 2 3) = n746359 w v := height_comp_perm_1 w v _
  have hep : f670928 D w (v ∘ Equiv.swap 2 3) = f670928 D w v := (valuation_invariants_perm D w v (Equiv.swap 2 3)).1
  have h_lt_370 : pp D w (v ∘ Equiv.swap 2 3) 0 1 = pp D w v 0 1 := by unfold pp; rw [e0, e1, hnA]
  have h_loc_6044 : pp D w (v ∘ Equiv.swap 2 3) 2 3 = pp D w v 2 3 := by
    rw [← pair_height_symm D w v eva_108 3 2]; unfold pp; rw [e2, spe_100, hnA]
  have hnn : o153732 D w (v ∘ Equiv.swap 2 3) = o153732 D w v := by unfold o153732; rw [h_lt_370, h_loc_6044]
  have aev_102 : scaled_from_cols_weight_le w (v ∘ Equiv.swap 2 3) = scaled_from_cols_weight_le w v := by
    unfold scaled_from_cols_weight_le; rw [e0, e1, e2, spe_100, hnA, max_comm (w (v 3))]
  have height_bound_prod : ∏ m, (v ∘ Equiv.swap 2 3) m = ∏ m, v m := by
    rw [Fin.prod_univ_four, Fin.prod_univ_four, e0, e1, e2, spe_100]; ring
  have h23 : v 2 + v 3 = -(v 0 + v 1) := by linear_combination heq
  have hN' : ¬ SquareCornerBounds D w (v ∘ Equiv.swap 2 3) := by
    intro h
    apply hN
    unfold SquareCornerBounds at h ⊢
    rw [hnn, hep, e0, e1, spe_100] at h
    refine ⟨h.1, h.2.1, ?_⟩
    have : w (v 2 + v 3) < w (v 2) := by rw [h23, Valuation.map_neg]; exact h.2.2
    rw [value_eq_of_add_lt w (v 2) (v 3) this]; exact h.2.2
  have hn' : o153732 D w (v ∘ Equiv.swap 2 3) < f670928 D w (v ∘ Equiv.swap 2 3) := by
    rw [hnn, hep]; exact hn
  rw [strict_bound_eq_max D w δ _ hv' hn' hN', strict_bound_eq_max D w δ v wed_100 hn hN,
    hep, hnn, aev_102, hnA, e0, e1]
  suffices hjs : max (valuation_threshold_1 D w δ (v ∘ Equiv.swap 2 3)) (max (scaled_from_cols_weight_le w v * f670928 D w v) (o153732 D w v)) =
      max (valuation_threshold_1 D w δ v) (max (scaled_from_cols_weight_le w v * f670928 D w v) (o153732 D w v)) by rw [hjs]
  have h_mem_2487 := sup_log_deriv_bound D w v eva_108
  unfold valuation_threshold_1
  rw [if_neg hN', if_neg hN, e0, hnA]
  by_cases h0 : w (v 0) = n746359 w v
  · rw [if_pos h0, if_pos h0]
    unfold jacobian_matrix_identity
    rw [height_bound_prod, hnA, e1, e2, spe_100]
    refine (max_weighted_pow_eq w _ _ _ _ _ _ 1 (by simp) ?_ h_mem_2487).symm
    have h1 := quotient_symbol_valuation D w δ hap (eva_108 1) (eva_108 2) (eva_108 3)
    have h2 := quotient_symbol_valuation D w δ hap (eva_108 1) (eva_108 3) (eva_108 2)
    exact quadratic_error_estimate w _ _ _ _ _ _ _ _ _
      (h1.trans (max_le (log_deriv_pair_sup D w v 1 3) (log_deriv_pair_sup D w v 2 3)))
      (h2.trans (max_le (log_deriv_pair_sup D w v 1 2) (log_deriv_pair_sup D w v 3 2)))
  · rw [if_neg h0, if_neg h0]
    have h_loc_6654 : w (v 0) < n746359 w v := lt_of_le_of_ne (valuation_coordinate_le_max_1 w v 0) h0
    have hlt : w (v 0 + v 1) < n746359 w v := by
      by_contra hc
      exact (not_le.mpr hn) (derivative_norm_le_pair_norm D w v wed_100 (not_lt.mp hc))
    have h_lt_299 : w (v 1) < n746359 w v := by
      refine lt_of_le_of_ne (valuation_coordinate_le_max_1 w v 1) fun h1 => ?_
      rw [w.map_add_eq_of_lt_right (h1 ▸ h_loc_6654)] at hlt
      exact lt_irrefl _ (h1 ▸ hlt)
    have h_lt_1117 : w (v 2 + v 3) < n746359 w v := by rw [h23, Valuation.map_neg]; exact hlt
    have h_loc_20288 : w (v 2) = n746359 w v ∧ w (v 3) = n746359 w v := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
        Finset.univ_nonempty (fun i => w (v i))
      change n746359 w v = w (v i) at hi
      fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue] at hi
      · exact absurd hi.symm (ne_of_lt h_loc_6654)
      · exact absurd hi.symm (ne_of_lt h_lt_299)
      · refine ⟨hi.symm, ?_⟩
        by_contra h3
        have h_loc_24669 : w (v 3) < w (v 2) := hi ▸ lt_of_le_of_ne (valuation_coordinate_le_max_1 w v 3) h3
        rw [w.map_add_eq_of_lt_left h_loc_24669, ← hi] at h_lt_1117
        exact lt_irrefl _ h_lt_1117
      · refine ⟨?_, hi.symm⟩
        by_contra h2
        have h2' : w (v 2) < w (v 3) := hi ▸ lt_of_le_of_ne (valuation_coordinate_le_max_1 w v 2) h2
        rw [w.map_add_eq_of_lt_right h2', ← hi] at h_lt_1117
        exact lt_irrefl _ h_lt_1117
    have h_lt_754 : 0 < w (v 3) := (Valuation.pos_iff w).mpr (eva_108 3)
    have complex_linear_part_basis : jacobian_matrix_identity D w δ (exi_116 v) =
        w ((∏ m, v m) * sec_103 D δ (v 3 / v 1) (v 0 / v 1) ^ 7) / n746359 w v ^ 4 := by
      unfold jacobian_matrix_identity; rw [prod_rotate, height_rotate]; rfl
    have ea' : jacobian_matrix_identity D w δ (exi_116 (v ∘ Equiv.swap 2 3)) =
        w ((∏ m, v m) * sec_103 D δ (v 2 / v 1) (v 0 / v 1) ^ 7) / n746359 w v ^ 4 := by
      unfold jacobian_matrix_identity; rw [prod_rotate, height_rotate, height_bound_prod, hnA]; rfl
    rw [complex_linear_part_basis, ea']
    have hζ : w (v 2 / v 3) = 1 := by
      rw [map_div₀, h_loc_20288.1, h_loc_20288.2, div_self (tuple_height_pos w v eva_108 0).ne']
    refine (max_weighted_pow_eq w _ _ _ _ _ _ (v 2 / v 3) hζ ?_ h_mem_2487).symm
    have shifted_commutator_sandwich_eq_zero : w (v 1 * sec_103 D δ (v 1 / v 3) (v 0 / v 3) + v 2 * sec_103 D δ (v 2 / v 3) (v 0 / v 3)) ≤
        w (v 3 * exists_integral_adjoint_separator D (v 0 / v 3)) := by
      have := hA.2.2.1 K F D (v ∘ Equiv.swap 0 2) ((valuation_invariants_perm D w v _).2.2 wed_100) w δ q hw hap hfr
        (by rw [height_comp_perm_1]; simpa [Equiv.swap_apply_of_ne_of_ne] using h_loc_20288.2)
      simpa [Equiv.swap_apply_of_ne_of_ne] using this.1
    have mul_106 : w (v 0 * sec_103 D δ (v 0 / v 3) (v 1 / v 3) + v 2 * sec_103 D δ (v 2 / v 3) (v 1 / v 3)) ≤
        w (v 3 * exists_integral_adjoint_separator D (v 1 / v 3)) := by
      have := hA.2.2.1 K F D
        (v ∘ (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2 : Equiv.Perm (Fin 4)))
        ((valuation_invariants_perm D w v _).2.2 wed_100) w δ q hw hap hfr
        (by rw [height_comp_perm_1]; simpa [Equiv.swap_apply_of_ne_of_ne] using h_loc_20288.2)
      simpa [Equiv.swap_apply_of_ne_of_ne] using this.1
    have hx := quotient_symbol_valuation D w δ hap (eva_108 3) (eva_108 0) (eva_108 1)
    have hy := quotient_symbol_valuation D w δ hap (eva_108 2) (eva_108 0) (eva_108 1)
    have evr_100 := quotient_symbol_valuation D w δ hap (eva_108 1) (eva_108 0) (eva_108 3)
    have blm_100 := quotient_symbol_valuation D w δ hap (eva_108 2) (eva_108 0) (eva_108 3)
    have c1 := quotient_symbol_valuation D w δ hap (eva_108 0) (eva_108 1) (eva_108 3)
    have c2 := quotient_symbol_valuation D w δ hap (eva_108 2) (eva_108 1) (eva_108 3)
    have size_le_theta_pow : ∀ i, w (v i) ≤ w (v 3) := fun i => h_loc_20288.2 ▸ valuation_coordinate_le_max_1 w v i
    have lo := log_deriv_pair_sup D w v
    exact unit_ratio_sum_bound w _ _ _ _ _ _ (v 0) (v 1) (v 2) (v 3) _ _ _ _ _ _ _ _ _ heq (eva_108 3) hζ
      (size_le_theta_pow 0) (size_le_theta_pow 1) (size_le_theta_pow 2) (hx.trans (max_le (lo 3 1) (lo 0 1)))
      (hy.trans (max_le (lo 2 1) (lo 0 1))) (evr_100.trans (max_le (lo 1 3) (lo 0 3)))
      (blm_100.trans (max_le (lo 2 3) (lo 0 3))) (c1.trans (max_le (lo 0 3) (lo 1 3)))
      (c2.trans (max_le (lo 2 3) (lo 1 3)))
      (shifted_commutator_sandwich_eq_zero.trans (by rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' (lo 0 3) le_rfl))
      (mul_106.trans (by rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' (lo 1 3) le_rfl))

theorem max_sixth_power_bound (f670928 integral_field_realization_norm_of_coords sum_mul_map_sub_sum τ j : Γ) (eva_108 : integral_field_realization_norm_of_coords ≤ f670928) (hs1 : sum_mul_map_sub_sum ≤ 1) (hτ : τ ≤ sum_mul_map_sub_sum)
    (hs0 : sum_mul_map_sub_sum ≠ 0) (hj : j ≤ max integral_field_realization_norm_of_coords ((τ / sum_mul_map_sub_sum) ^ 7 * (sum_mul_map_sub_sum * f670928))) :
    max ((sum_mul_map_sub_sum * f670928) ^ 6 * j ^ 8) (j ^ 14) ≤ max ((f670928 * integral_field_realization_norm_of_coords) ^ 7) ((τ ^ 7 * f670928 ^ 2 / sum_mul_map_sub_sum ^ 5) ^ 7) := by
  have h0 : 0 < sum_mul_map_sub_sum := zero_lt_iff.2 hs0
  obtain ⟨ρ, rfl⟩ : ∃ ρ, τ = ρ * sum_mul_map_sub_sum := ⟨τ / sum_mul_map_sub_sum, (div_mul_cancel₀ τ hs0).symm⟩
  have h_le_5827 : ρ ≤ 1 := by
    have : ρ * sum_mul_map_sub_sum ≤ 1 * sum_mul_map_sub_sum := by rwa [one_mul]
    exact (mul_le_mul_iff_of_pos_right h0).1 this
  have hq : ρ * sum_mul_map_sub_sum / sum_mul_map_sub_sum = ρ := by field_simp
  have hT : ((ρ * sum_mul_map_sub_sum) ^ 7 * f670928 ^ 2 / sum_mul_map_sub_sum ^ 5) ^ 7 = (ρ ^ 7) ^ 7 * (sum_mul_map_sub_sum * f670928) ^ 14 := by field_simp
  rw [hq] at hj
  rw [hT]
  have lie_weight_generator : sum_mul_map_sub_sum * f670928 ≤ f670928 := by simpa using mul_le_mul_left hs1 f670928
  rcases le_max_iff.1 hj with h | h
  · apply le_max_of_le_left
    apply max_le
    · calc (sum_mul_map_sub_sum * f670928) ^ 6 * j ^ 8 ≤ f670928 ^ 6 * (integral_field_realization_norm_of_coords ^ 7 * integral_field_realization_norm_of_coords) := by
            rw [← pow_succ]; exact mul_le_mul' (pow_le_pow_left' lie_weight_generator 6) (pow_le_pow_left' h 8)
        _ ≤ f670928 ^ 6 * (integral_field_realization_norm_of_coords ^ 7 * f670928) := mul_le_mul_right (mul_le_mul_right eva_108 _) _
        _ = (f670928 * integral_field_realization_norm_of_coords) ^ 7 := by field_simp
    · calc j ^ 14 ≤ integral_field_realization_norm_of_coords ^ 7 * integral_field_realization_norm_of_coords ^ 7 := by rw [← pow_add]; exact pow_le_pow_left' h 14
        _ ≤ f670928 ^ 7 * integral_field_realization_norm_of_coords ^ 7 := mul_le_mul_left (pow_le_pow_left' eva_108 7) _
        _ = (f670928 * integral_field_realization_norm_of_coords) ^ 7 := (mul_pow _ _ _).symm
  · apply le_max_of_le_right
    have hr : ρ ^ 7 ≤ 1 := pow_le_one' h_le_5827 7
    apply max_le
    · calc (sum_mul_map_sub_sum * f670928) ^ 6 * j ^ 8 ≤ (sum_mul_map_sub_sum * f670928) ^ 6 * (ρ ^ 7 * (sum_mul_map_sub_sum * f670928)) ^ 8 :=
            mul_le_mul_right (pow_le_pow_left' h 8) _
        _ = (ρ ^ 7) ^ 7 * (ρ ^ 7 * (sum_mul_map_sub_sum * f670928) ^ 14) := by field_simp
        _ ≤ (ρ ^ 7) ^ 7 * (1 * (sum_mul_map_sub_sum * f670928) ^ 14) := mul_le_mul_right (mul_le_mul_left hr _) _
        _ = (ρ ^ 7) ^ 7 * (sum_mul_map_sub_sum * f670928) ^ 14 := by rw [one_mul]
    · calc j ^ 14 ≤ (ρ ^ 7 * (sum_mul_map_sub_sum * f670928)) ^ 14 := pow_le_pow_left' h 14
        _ = (ρ ^ 7) ^ 7 * ((ρ ^ 7) ^ 7 * (sum_mul_map_sub_sum * f670928) ^ 14) := by field_simp
        _ ≤ 1 * ((ρ ^ 7) ^ 7 * (sum_mul_map_sub_sum * f670928) ^ 14) := mul_le_mul_left (pow_le_one' hr 7) _
        _ = (ρ ^ 7) ^ 7 * (sum_mul_map_sub_sum * f670928) ^ 14 := one_mul _

theorem normalized_seventh_power_estimate (a c t n h_arg_5393 h_arg_7156 h_arg_10229 h_arg_11686 W f670928 integral_field_realization_norm_of_coords : Γ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hn : n = max a c) (h_lt_370 : a * a * h_arg_5393 ^ 7 / n ^ 2 ≤ integral_field_realization_norm_of_coords)
    (h_loc_6044 : c * c * h_arg_7156 ^ 7 / n ^ 2 ≤ integral_field_realization_norm_of_coords) (h_loc_21295 : a * c * h_arg_10229 ^ 7 / n ^ 2 ≤ f670928)
    (h_le_6195 : a * c * h_arg_11686 ^ 7 / n ^ 2 ≤ f670928) (hr1 : a * h_arg_5393 ≤ max (c * h_arg_7156) (t * h_arg_11686))
    (rea_104 : c * h_arg_7156 ≤ max (a * h_arg_5393) (t * h_arg_11686))
    (hW : a * c ^ 2 * W ≤
      max (max (c * a * h_arg_5393) (c ^ 2 * h_arg_7156)) (max (t * c * h_arg_11686) (t * c * h_arg_10229))) :
    a * a * c * c * W ^ 7 * n ^ 3 ≤
      max integral_field_realization_norm_of_coords ((t / n / (min a c / n)) ^ 7 * (min a c / n * f670928)) := by
  have ha0 : 0 < a := zero_lt_iff.2 ha
  have hc0 : 0 < c := zero_lt_iff.2 hc
  have form_nonneg_of_mem : n ≠ 0 := (lt_of_lt_of_le ha0 (hn ▸ le_max_left a c)).ne'
  have hm0 : min a c ≠ 0 := by rcases min_choice a c with h | h <;> rw [h] <;> assumption
  have hm : a * c = n * min a c := by
    rcases le_total a c with h | h
    · rw [hn, max_eq_right h, min_eq_left h, mul_comm]
    · rw [hn, max_eq_left h, min_eq_right h]
  have h_le_6965 : ∀ O, a * c * O ^ 7 / n ^ 2 ≤ f670928 → a * c ^ 2 * W ≤ t * c * O →
      a * a * c * c * W ^ 7 * n ^ 3 ≤ (t / n / (min a c / n)) ^ 7 * (min a c / n * f670928) := by
    intro O hO h
    have h1 : a * c * W ≤ t * O := by
      have : a * c * W * c ≤ t * O * c := by
        calc a * c * W * c = a * c ^ 2 * W := by rw [sq]; ac_rfl
          _ ≤ t * c * O := h
          _ = t * O * c := mul_right_comm _ _ _
      exact (mul_le_mul_iff_of_pos_right hc0).1 this
    calc a * a * c * c * W ^ 7 * n ^ 3 = (a * c * W) ^ 7 * n ^ 3 / (a ^ 5 * c ^ 5) := by
          field_simp
      _ ≤ (t * O) ^ 7 * n ^ 3 / (a ^ 5 * c ^ 5) := by gcongr; exact zero_le
      _ = t ^ 7 * (a * c * O ^ 7 / n ^ 2) * n ^ 5 / (a * c) ^ 6 := by field_simp
      _ ≤ t ^ 7 * f670928 * n ^ 5 / (a * c) ^ 6 := by gcongr; exact zero_le
      _ = (t / n / (min a c / n)) ^ 7 * (min a c / n * f670928) := by rw [hm]; field_simp
  have descent_of_adjoin_eq_top : n = c → c * W ≤ h_arg_5393 → a * a * c * c * W ^ 7 * n ^ 3 ≤ integral_field_realization_norm_of_coords := by
    intro hnc h
    calc a * a * c * c * W ^ 7 * n ^ 3 = a * a * (c * W) ^ 7 / n ^ 2 := by rw [hnc]; field_simp
      _ ≤ a * a * h_arg_5393 ^ 7 / n ^ 2 := by gcongr; exact zero_le
      _ ≤ integral_field_realization_norm_of_coords := h_lt_370
  have field_map_of_relation_inclusion : n = a → a * W ≤ h_arg_7156 → a * a * c * c * W ^ 7 * n ^ 3 ≤ integral_field_realization_norm_of_coords := by
    intro hna h
    calc a * a * c * c * W ^ 7 * n ^ 3 = c * c * (a * W) ^ 7 / n ^ 2 := by rw [hna]; field_simp
      _ ≤ c * c * h_arg_7156 ^ 7 / n ^ 2 := by gcongr; exact zero_le
      _ ≤ integral_field_realization_norm_of_coords := h_loc_6044
  have isa_101 : a * c ^ 2 * W ≤ c * a * h_arg_5393 → c * W ≤ h_arg_5393 := fun h =>
    (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (mul_ne_zero ha hc))).1
      (by calc c * W * (a * c) = a * c ^ 2 * W := by rw [sq]; ac_rfl
            _ ≤ c * a * h_arg_5393 := h
            _ = h_arg_5393 * (a * c) := by ac_rfl)
  have coordinate_transform : a * c ^ 2 * W ≤ c ^ 2 * h_arg_7156 → a * W ≤ h_arg_7156 := fun h =>
    (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 hc))).1
      (by calc a * W * c ^ 2 = a * c ^ 2 * W := by ac_rfl
            _ ≤ c ^ 2 * h_arg_7156 := h
            _ = h_arg_7156 * c ^ 2 := mul_comm _ _)
  rcases le_max_iff.1 hW with h | h
  · rcases le_max_iff.1 h with h | h
    · rcases le_total a c with hac | hca
      · exact le_max_of_le_left (descent_of_adjoin_eq_top (by rw [hn, max_eq_right hac]) (isa_101 h))
      · have hna : n = a := by rw [hn, max_eq_left hca]
        rcases le_max_iff.1 hr1 with r | r
        · refine le_max_of_le_left (field_map_of_relation_inclusion hna (coordinate_transform ?_))
          calc a * c ^ 2 * W ≤ c * a * h_arg_5393 := h
            _ = c * (a * h_arg_5393) := mul_assoc _ _ _
            _ ≤ c * (c * h_arg_7156) := mul_le_mul_right r _
            _ = c ^ 2 * h_arg_7156 := by rw [sq, mul_assoc]
        · refine le_max_of_le_right (h_le_6965 h_arg_11686 h_le_6195 ?_)
          calc a * c ^ 2 * W ≤ c * a * h_arg_5393 := h
            _ = c * (a * h_arg_5393) := mul_assoc _ _ _
            _ ≤ c * (t * h_arg_11686) := mul_le_mul_right r _
            _ = t * c * h_arg_11686 := by ac_rfl
    · rcases le_total c a with hca | hac
      · exact le_max_of_le_left (field_map_of_relation_inclusion (by rw [hn, max_eq_left hca]) (coordinate_transform h))
      · have hnc : n = c := by rw [hn, max_eq_right hac]
        rcases le_max_iff.1 rea_104 with r | r
        · refine le_max_of_le_left (descent_of_adjoin_eq_top hnc (isa_101 ?_))
          calc a * c ^ 2 * W ≤ c ^ 2 * h_arg_7156 := h
            _ = c * (c * h_arg_7156) := by rw [sq, mul_assoc]
            _ ≤ c * (a * h_arg_5393) := mul_le_mul_right r _
            _ = c * a * h_arg_5393 := (mul_assoc _ _ _).symm
        · refine le_max_of_le_right (h_le_6965 h_arg_11686 h_le_6195 ?_)
          calc a * c ^ 2 * W ≤ c ^ 2 * h_arg_7156 := h
            _ = c * (c * h_arg_7156) := by rw [sq, mul_assoc]
            _ ≤ c * (t * h_arg_11686) := mul_le_mul_right r _
            _ = t * c * h_arg_11686 := by ac_rfl
  · rcases le_max_iff.1 h with h | h
    · exact le_max_of_le_right (h_le_6965 h_arg_11686 h_le_6195 h)
    · exact le_max_of_le_right (h_le_6965 h_arg_10229 h_loc_21295 h)

theorem wronskian_eq_neg_mul_log_deriv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : x * D y - y * D x = -(x * y * exists_integral_adjoint_separator D (x / y)) := by
  unfold exists_integral_adjoint_separator; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; ring

theorem log_deriv_swap_div {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : exists_integral_adjoint_separator D (y / x) = -exists_integral_adjoint_separator D (x / y) := by
  unfold exists_integral_adjoint_separator; rw [Derivation.leibniz_div, Derivation.leibniz_div]; simp only [smul_eq_mul]
  field_simp; ring

theorem weighted_log_deriv_sum_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (eva_108 : ∀ i, u i ≠ 0) :
    u 0 * exists_integral_adjoint_separator D (u 0 / u 1) + u 2 * exists_integral_adjoint_separator D (u 2 / u 3) + (u 0 + u 1) * exists_integral_adjoint_separator D (u 1 / u 3) = 0 := by
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hs, map_zero]
  have h0 := eva_108 0
  have h1 := eva_108 1
  have h2 := eva_108 2
  have h3 := eva_108 3
  have key : u 0 * exists_integral_adjoint_separator D (u 0 / u 1) + u 2 * exists_integral_adjoint_separator D (u 2 / u 3) + (u 0 + u 1) * exists_integral_adjoint_separator D (u 1 / u 3) =
      (D (u 0) + D (u 1) + D (u 2) + D (u 3)) - D (u 3) / u 3 * (u 0 + u 1 + u 2 + u 3) := by
    unfold exists_integral_adjoint_separator; simp only [Derivation.leibniz_div, smul_eq_mul]; field_simp; ring
  rw [key, hD, hs]; simp

theorem quadratic_sum_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (X S Z Z' : F) (hX : X ≠ 0) (hS : S ≠ 0) (int_109 : Z ≠ 0) (hZ' : Z' ≠ 0)
    (h2 : (2 : F) ≠ 0) (hsum : Z' = -S - Z) :
    2 * X ^ 2 * (S * sec_103 D δ (X / Z') (S / Z') / (X * Z') * Z' ^ 2 +
      S * sec_103 D δ (X / Z) (S / Z) / (X * Z) * Z ^ 2) =
    (δ Z' + δ S + δ Z) * (S * D X - X * D S)
      - (δ X - X / Z * δ Z - Z * δ (X / Z)) * (Z * D S - S * D Z)
      + (δ S - S / Z * δ Z - Z * δ (S / Z)) * (Z * D X - X * D Z)
      - (δ X - X / Z' * δ Z' - Z' * δ (X / Z')) * (Z' * D S - S * D Z')
      + (δ S - S / Z' * δ Z' - Z' * δ (S / Z')) * (Z' * D X - X * D Z') := by
  subst hsum
  unfold sec_103 symbol
  simp only [Derivation.leibniz_div, smul_eq_mul, map_sub, map_neg]
  field_simp
  ring

theorem delta_neg_add_error_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (y z : F) : w (δ (-(y + z)) + δ y + δ z) ≤ w 2 * max (w y) (w z) := by
  have h0 : δ 0 = 0 := by
    have h := hap.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h
    have h' := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
    linear_combination -h'
  have h1 := hap.add (-(y + z)) (y + z)
  have h2 := hap.add y z
  rw [neg_add_cancel, h0, Valuation.map_neg, max_self] at h1
  simp only [Nat.cast_ofNat] at h1 h2
  have e : δ (-(y + z)) + δ y + δ z =
      -(0 - δ (-(y + z)) - δ (y + z)) - (δ (y + z) - δ y - δ z) := by ring
  rw [e]
  refine Valuation.map_sub_le w ?_ h2
  rw [Valuation.map_neg]
  exact h1.trans (mul_le_mul_right (Valuation.map_add w y z) _)

theorem quotient_rule_error_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (X Z : F) (int_109 : Z ≠ 0) :
    w (δ X - X / Z * δ Z - Z * δ (X / Z)) ≤ w 2 * w X := by
  have h := hap.mul (X / Z) Z
  rw [div_mul_cancel₀ X int_109, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).2 int_109)] at h
  simpa using h

theorem norm_comp_equiv {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem dyadic_product_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : NaturalScalarFamilyCondition) (wed_100 : Com_101 D v)
    (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q) (hn : o153732 D w v < f670928 D w v)
    (hN : SquareCornerBounds D w v) : strict_valuation_product_bounds D w δ (v ∘ Equiv.swap 2 3) = strict_valuation_product_bounds D w δ v := by
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using wed_100.eq
  obtain ⟨hn', hei_103, h_loc_5483⟩ := hN
  have eva_108 := wed_100.ne
  have hS0 : v 0 + v 1 ≠ 0 := wed_100.off 0 1 (by decide)
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_def]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_def]
  have e2 : (v ∘ Equiv.swap 2 3) 2 = v 3 := by simp
  have spe_100 : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  have hw01 : w (v 0) = w (v 1) := by
    by_contra h
    have := Valuation.map_add_of_distinct_val w h
    rw [this] at hei_103
    exact (not_lt.2 (le_max_right _ _)) hei_103
  have h_loc_9600 : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hs
  have h_loc_20288 : w (v 2) = w (v 3) := by
    by_contra h
    have := Valuation.map_add_of_distinct_val w h
    rw [h_loc_9600, Valuation.map_neg] at this
    rw [this] at h_loc_5483
    exact (not_lt.2 (le_max_right _ _)) h_loc_5483
  have ha : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (eva_108 1)
  have hc : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (eva_108 3)
  have hnA : n746359 w v = max (w (v 1)) (w (v 3)) := by
    unfold n746359
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> simp [hw01, h_loc_20288]
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have form_nonneg_of_mem : n746359 w v ≠ 0 := by
    rw [hnA]; exact (lt_of_lt_of_le (zero_lt_iff.2 ha) (le_max_left _ _)).ne'
  have h_le_1322 : n746359 w (v ∘ Equiv.swap 2 3) = n746359 w v := norm_comp_equiv w v _
  have h_le_3187 : f670928 D w (v ∘ Equiv.swap 2 3) = f670928 D w v := (valuation_invariants_perm D w v _).1
  have hpp : ∀ (u : Fin 4 → F) (i j : Fin 4),
      pp D w u i j = w (u i) * w (u j) * w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 / n746359 w u ^ 2 := by
    intro u i j; unfold pp; rw [map_mul, map_mul, map_pow]
  have h_loc_19174 : w (exists_integral_adjoint_separator D (v 3 / v 2)) = w (exists_integral_adjoint_separator D (v 2 / v 3)) := by
    rw [log_deriv_swap_div D (v 2) (v 3) (eva_108 2) (eva_108 3), Valuation.map_neg]
  have hnn' : o153732 D w (v ∘ Equiv.swap 2 3) = o153732 D w v := by
    unfold o153732; simp only [hpp]; rw [h_le_1322, e0, e1, e2, spe_100, h_loc_19174, mul_comm (w (v 3))]
  have h_ne_zero_706 : scaled_from_cols_weight_le w (v ∘ Equiv.swap 2 3) = scaled_from_cols_weight_le w v := by
    unfold scaled_from_cols_weight_le; rw [h_le_1322, e0, e1, e2, spe_100, max_comm (w (v 3))]
  have aev_102 : scaled_from_cols_weight_le w v = min (w (v 1)) (w (v 3)) / n746359 w v := by
    unfold scaled_from_cols_weight_le; rw [hw01, h_loc_20288, max_self, max_self]
  have hN' : SquareCornerBounds D w (v ∘ Equiv.swap 2 3) := by
    refine ⟨by rw [hnn', h_le_3187]; exact hn', ?_, ?_⟩
    · rw [e0, e1]; exact hei_103
    · rw [e0, e1, spe_100, h_loc_20288]; exact h_loc_5483
  have hjs : valuation_threshold_1 D w δ v = w (v 1) * w (v 1) * w (v 3) * w (v 3) * w (distinguished_field_element_5 D δ v) ^ 7 *
      n746359 w v ^ 3 := by
    unfold valuation_threshold_1; rw [if_pos ⟨hn', hei_103, h_loc_5483⟩, Fin.prod_univ_four]; simp only [map_mul, map_pow]
    rw [hw01, h_loc_20288]
  have hlo_147 : valuation_threshold_1 D w δ (v ∘ Equiv.swap 2 3) = w (v 1) * w (v 1) * w (v 3) * w (v 3) *
      w (distinguished_field_element_5 D δ (v ∘ Equiv.swap 2 3)) ^ 7 * n746359 w v ^ 3 := by
    unfold valuation_threshold_1; rw [if_pos hN', Fin.prod_univ_four]; simp only [map_mul, map_pow]
    rw [e0, e1, e2, spe_100, hw01, h_loc_20288, h_le_1322]
  have hJ' : distinguished_field_element_5 D δ (v ∘ Equiv.swap 2 3) =
      (v 0 + v 1) * sec_103 D δ (v 1 / v 2) ((v 0 + v 1) / v 2) / (v 1 * v 2) := by
    unfold distinguished_field_element_5; rw [e0, e1, spe_100]
  have blo_104 : distinguished_field_element_5 D δ v = (v 0 + v 1) * sec_103 D δ (v 1 / v 3) ((v 0 + v 1) / v 3) / (v 1 * v 3) := rfl
  have h2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at h
  have exists_norm_reduction : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have local_valuation_transfer_of_variable_family := quadratic_sum_identity D δ (v 1) (v 0 + v 1) (v 3) (v 2) (eva_108 1) hS0 (eva_108 3) (eva_108 2) h2
    (by linear_combination hs)
  rw [← hJ', ← blo_104] at local_valuation_transfer_of_variable_family
  have h_loc_24894 : (v 0 + v 1) * D (v 1) - v 1 * D (v 0 + v 1) = -(v 0 * v 1 * exists_integral_adjoint_separator D (v 0 / v 1)) := by
    rw [← wronskian_eq_neg_mul_log_deriv D _ _ (eva_108 0) (eva_108 1), map_add]; ring
  have h_loc_1171 : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hs
  have h_le_4294 : v 3 * D (v 0 + v 1) - (v 0 + v 1) * D (v 3) = -(v 2 * v 3 * exists_integral_adjoint_separator D (v 2 / v 3)) := by
    rw [← wronskian_eq_neg_mul_log_deriv D _ _ (eva_108 2) (eva_108 3), h_loc_1171]; simp only [map_neg, map_add]; ring
  have h_loc_5799 : v 3 * D (v 1) - v 1 * D (v 3) = v 1 * v 3 * exists_integral_adjoint_separator D (v 1 / v 3) := by
    linear_combination -(wronskian_eq_neg_mul_log_deriv D _ _ (eva_108 1) (eva_108 3))
  have h_loc_13700 : v 2 * D (v 0 + v 1) - (v 0 + v 1) * D (v 2) = v 2 * v 3 * exists_integral_adjoint_separator D (v 2 / v 3) := by
    have h := wronskian_eq_neg_mul_log_deriv D _ _ (eva_108 2) (eva_108 3)
    rw [h_loc_1171]; simp only [map_neg, map_add]; linear_combination -h
  have hle_128 : v 2 * D (v 1) - v 1 * D (v 2) = v 1 * v 2 * exists_integral_adjoint_separator D (v 1 / v 2) := by
    linear_combination -(wronskian_eq_neg_mul_log_deriv D _ _ (eva_108 1) (eva_108 2))
  rw [h_loc_24894, h_le_4294, h_loc_5799, h_loc_13700, hle_128] at local_valuation_transfer_of_variable_family
  have hk := delta_neg_add_error_le w δ hap (v 0 + v 1) (v 3)
  rw [show -(v 0 + v 1 + v 3) = v 2 by linear_combination -hs, max_eq_right h_loc_5483.le] at hk
  have hm1 := quotient_rule_error_le w δ hap (v 1) (v 3) (eva_108 3)
  have par_101 := quotient_rule_error_le w δ hap (v 0 + v 1) (v 3) (eva_108 3)
  have h_le_2578 := quotient_rule_error_le w δ hap (v 1) (v 2) (eva_108 2)
  have h_loc_18744 := quotient_rule_error_le w δ hap (v 0 + v 1) (v 2) (eva_108 2)
  set rel_101 := distinguished_field_element_5 D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2 + distinguished_field_element_5 D δ v * v 3 ^ 2 with analytic_condition_12
  have hG : w (2 * v 1 ^ 2 * rel_101) ≤ w 2 * (w (v 1) * max (max (w (v 3) * w (v 1) *
      w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (v 3) ^ 2 * w (exists_integral_adjoint_separator D (v 2 / v 3))))
      (max (w (v 0 + v 1) * w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 3)))
        (w (v 0 + v 1) * w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 2))))) := by
    rw [local_valuation_transfer_of_variable_family]
    refine Valuation.map_add_le w (Valuation.map_sub_le w (Valuation.map_add_le w
      (Valuation.map_sub_le w ?_ ?_) ?_) ?_) ?_
    · rw [map_mul, Valuation.map_neg, map_mul, map_mul, hw01]
      calc _ ≤ (w 2 * w (v 3)) * (w (v 1) * w (v 1) * w (exists_integral_adjoint_separator D (v 0 / v 1))) :=
            mul_le_mul_left hk _
        _ = w 2 * (w (v 1) * (w (v 3) * w (v 1) * w (exists_integral_adjoint_separator D (v 0 / v 1)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_left _ _)) _) _
    · rw [map_mul, Valuation.map_neg, map_mul, map_mul, h_loc_20288]
      calc _ ≤ (w 2 * w (v 1)) * (w (v 3) * w (v 3) * w (exists_integral_adjoint_separator D (v 2 / v 3))) :=
            mul_le_mul_left hm1 _
        _ = w 2 * (w (v 1) * (w (v 3) ^ 2 * w (exists_integral_adjoint_separator D (v 2 / v 3)))) := by rw [sq]; ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_right _ _)) _) _
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ (w 2 * w (v 0 + v 1)) * (w (v 1) * w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 3))) :=
            mul_le_mul_left par_101 _
        _ = w 2 * (w (v 1) * (w (v 0 + v 1) * w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 3)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_right (le_max_left _ _)) _) _
    · rw [map_mul, map_mul, map_mul, h_loc_20288]
      calc _ ≤ (w 2 * w (v 1)) * (w (v 3) * w (v 3) * w (exists_integral_adjoint_separator D (v 2 / v 3))) :=
            mul_le_mul_left h_le_2578 _
        _ = w 2 * (w (v 1) * (w (v 3) ^ 2 * w (exists_integral_adjoint_separator D (v 2 / v 3)))) := by rw [sq]; ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_right _ _)) _) _
    · rw [map_mul, map_mul, map_mul, h_loc_20288]
      calc _ ≤ (w 2 * w (v 0 + v 1)) * (w (v 1) * w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 2))) :=
            mul_le_mul_left h_loc_18744 _
        _ = w 2 * (w (v 1) * (w (v 0 + v 1) * w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 2)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_right (le_max_right _ _)) _) _
  set R := max (max (w (v 3) * w (v 1) * w (exists_integral_adjoint_separator D (v 0 / v 1)))
      (w (v 3) ^ 2 * w (exists_integral_adjoint_separator D (v 2 / v 3))))
      (max (w (v 0 + v 1) * w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 3)))
        (w (v 0 + v 1) * w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 2)))) with hR
  have hSig : w (v 1) * w rel_101 ≤ R := by
    have e : w (2 * v 1 ^ 2 * rel_101) = w (v 1) * w rel_101 * (w 2 * w (v 1)) := by
      rw [map_mul, map_mul, map_pow, sq]; ac_rfl
    have hG' : w (v 1) * w rel_101 * (w 2 * w (v 1)) ≤ R * (w 2 * w (v 1)) := by
      rw [← e]; exact hG.trans (le_of_eq (by ac_rfl))
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (mul_ne_zero exists_norm_reduction ha))).1 hG'
  by_cases h_loc_15676 : R < w (v 1) * (w (distinguished_field_element_5 D δ v) * w (v 3) ^ 2)
  · have hlt : w rel_101 < w (distinguished_field_element_5 D δ v * v 3 ^ 2) := by
      rw [map_mul, map_pow]
      by_contra hc'
      rw [not_lt] at hc'
      exact absurd (lt_of_le_of_lt ((mul_le_mul_right hc' _).trans hSig) h_loc_15676) (lt_irrefl _)
    have heq := Valuation.map_eq_of_sub_lt w (x := -(distinguished_field_element_5 D δ v * v 3 ^ 2))
      (y := distinguished_field_element_5 D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2)
      (by rw [sub_neg_eq_add, Valuation.map_neg]; exact hlt)
    rw [Valuation.map_neg, map_mul, map_mul, map_pow, map_pow, h_loc_20288] at heq
    have h_loc_295 : w (distinguished_field_element_5 D δ (v ∘ Equiv.swap 2 3)) = w (distinguished_field_element_5 D δ v) :=
      mul_right_cancel₀ (pow_ne_zero 2 hc) heq
    unfold strict_valuation_product_bounds
    rw [hlo_147, hjs, h_loc_295, h_le_3187, hnn', h_ne_zero_706, h_le_1322, e0, e1]
  · rw [not_lt] at h_loc_15676
    have hW : w (v 1) * w (v 3) ^ 2 * w (distinguished_field_element_5 D δ v) ≤ R := by
      calc _ = w (v 1) * (w (distinguished_field_element_5 D δ v) * w (v 3) ^ 2) := by ac_rfl
        _ ≤ R := h_loc_15676
    have hW' : w (v 1) * w (v 3) ^ 2 * w (distinguished_field_element_5 D δ (v ∘ Equiv.swap 2 3)) ≤ R := by
      have h := Valuation.map_sub w rel_101 (distinguished_field_element_5 D δ v * v 3 ^ 2)
      have e : rel_101 - distinguished_field_element_5 D δ v * v 3 ^ 2 = distinguished_field_element_5 D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2 := by
        rw [analytic_condition_12]; ring
      rw [e] at h
      simp only [map_mul, map_pow] at h
      rw [h_loc_20288] at h
      rcases le_max_iff.1 h with h | h
      · calc _ = w (v 1) * (w (distinguished_field_element_5 D δ (v ∘ Equiv.swap 2 3)) * w (v 3) ^ 2) := by ac_rfl
          _ ≤ w (v 1) * w rel_101 := mul_le_mul_right h _
          _ ≤ R := hSig
      · calc _ = w (v 1) * (w (distinguished_field_element_5 D δ (v ∘ Equiv.swap 2 3)) * w (v 3) ^ 2) := by ac_rfl
          _ ≤ w (v 1) * (w (distinguished_field_element_5 D δ v) * w (v 3) ^ 2) := mul_le_mul_right h _
          _ ≤ R := h_loc_15676
    have h_lt_370 : w (v 1) * w (v 1) * w (exists_integral_adjoint_separator D (v 0 / v 1)) ^ 7 / n746359 w v ^ 2 ≤ o153732 D w v := by
      unfold o153732; rw [hpp, hpp, hw01]; exact le_max_left _ _
    have h_loc_6044 : w (v 3) * w (v 3) * w (exists_integral_adjoint_separator D (v 2 / v 3)) ^ 7 / n746359 w v ^ 2 ≤ o153732 D w v := by
      unfold o153732; rw [hpp, hpp, hw01, h_loc_20288]; exact le_max_right _ _
    have h_loc_21295 : w (v 1) * w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 2)) ^ 7 / n746359 w v ^ 2 ≤ f670928 D w v :=
      calc _ = pp D w v 1 2 := by rw [hpp, h_loc_20288]
        _ ≤ f670928 D w v := Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2)
            (Finset.mem_univ ((1 : Fin 4), (2 : Fin 4)))
    have h_le_6195 : w (v 1) * w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7 / n746359 w v ^ 2 ≤ f670928 D w v :=
      calc _ = pp D w v 1 3 := by rw [hpp]
        _ ≤ f670928 D w v := Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2)
            (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4)))
    have hrel := weighted_log_deriv_sum_1 D v hs eva_108
    have hr1 : w (v 1) * w (exists_integral_adjoint_separator D (v 0 / v 1)) ≤
        max (w (v 3) * w (exists_integral_adjoint_separator D (v 2 / v 3))) (w (v 0 + v 1) * w (exists_integral_adjoint_separator D (v 1 / v 3))) := by
      have h : w (v 0 * exists_integral_adjoint_separator D (v 0 / v 1)) ≤ max (w (v 2 * exists_integral_adjoint_separator D (v 2 / v 3)))
          (w ((v 0 + v 1) * exists_integral_adjoint_separator D (v 1 / v 3))) := by
        rw [show v 0 * exists_integral_adjoint_separator D (v 0 / v 1) = -(v 2 * exists_integral_adjoint_separator D (v 2 / v 3) +
          (v 0 + v 1) * exists_integral_adjoint_separator D (v 1 / v 3)) by linear_combination hrel, Valuation.map_neg]
        exact Valuation.map_add w _ _
      simp only [map_mul] at h; rw [hw01, h_loc_20288] at h; exact h
    have rea_104 : w (v 3) * w (exists_integral_adjoint_separator D (v 2 / v 3)) ≤
        max (w (v 1) * w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (v 0 + v 1) * w (exists_integral_adjoint_separator D (v 1 / v 3))) := by
      have h : w (v 2 * exists_integral_adjoint_separator D (v 2 / v 3)) ≤ max (w (v 0 * exists_integral_adjoint_separator D (v 0 / v 1)))
          (w ((v 0 + v 1) * exists_integral_adjoint_separator D (v 1 / v 3))) := by
        rw [show v 2 * exists_integral_adjoint_separator D (v 2 / v 3) = -(v 0 * exists_integral_adjoint_separator D (v 0 / v 1) +
          (v 0 + v 1) * exists_integral_adjoint_separator D (v 1 / v 3)) by linear_combination hrel, Valuation.map_neg]
        exact Valuation.map_add w _ _
      simp only [map_mul] at h; rw [hw01, h_loc_20288] at h; exact h
    have hb := normalized_seventh_power_estimate (w (v 1)) (w (v 3)) (w (v 0 + v 1)) (n746359 w v) _ _ _ _ _
      (f670928 D w v) (o153732 D w v) ha hc hnA h_lt_370 h_loc_6044 h_loc_21295 h_le_6195 hr1 rea_104 hW
    have hb' := normalized_seventh_power_estimate (w (v 1)) (w (v 3)) (w (v 0 + v 1)) (n746359 w v) _ _ _ _ _
      (f670928 D w v) (o153732 D w v) ha hc hnA h_lt_370 h_loc_6044 h_loc_21295 h_le_6195 hr1 rea_104 hW'
    have hs1 : scaled_from_cols_weight_le w v ≤ 1 := by
      rw [aev_102, div_le_iff₀ (zero_lt_iff.2 form_nonneg_of_mem), one_mul, hnA]; exact min_le_max
    have hτ : w (v 0 + v 1) / n746359 w v ≤ scaled_from_cols_weight_le w v := by
      rw [aev_102, div_le_div_iff₀ (zero_lt_iff.2 form_nonneg_of_mem) (zero_lt_iff.2 form_nonneg_of_mem)]
      exact mul_le_mul_left (le_min hei_103.le h_loc_5483.le) _
    have hs0 : scaled_from_cols_weight_le w v ≠ 0 := by
      rw [aev_102]; refine div_ne_zero ?_ form_nonneg_of_mem
      rcases min_choice (w (v 1)) (w (v 3)) with h | h <;> rw [h] <;> assumption
    have hab := max_sixth_power_bound (f670928 D w v) (o153732 D w v) (scaled_from_cols_weight_le w v) (w (v 0 + v 1) / n746359 w v)
      (valuation_threshold_1 D w δ v) hn'.le hs1 hτ hs0 (by rw [hjs, aev_102]; exact hb)
    have hab' := max_sixth_power_bound (f670928 D w v) (o153732 D w v) (scaled_from_cols_weight_le w v) (w (v 0 + v 1) / n746359 w v)
      (valuation_threshold_1 D w δ (v ∘ Equiv.swap 2 3)) hn'.le hs1 hτ hs0 (by rw [hlo_147, aev_102]; exact hb')
    unfold strict_valuation_product_bounds
    rw [h_le_3187, hnn', h_ne_zero_706, h_le_1322, e0, e1, max_eq_left hab, max_eq_left hab']

theorem log_deriv_ratio_eq_sub_div {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : exists_integral_adjoint_separator D (x / y) = D x / x - D y / y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem weighted_log_deriv_comm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (x * y * exists_integral_adjoint_separator D (x / y) ^ 7) = w (y * x * exists_integral_adjoint_separator D (y / x) ^ 7) := by
  rw [log_deriv_ratio_eq_sub_div D x y hx hy, log_deriv_ratio_eq_sub_div D y x hy hx]
  have h : (D y / y - D x / x) ^ 7 = -((D x / x - D y / y) ^ 7) := by ring
  rw [h, mul_neg, Valuation.map_neg, mul_comm y x]

theorem zero_sum_quadruple_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b c d : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a + b + c + d = 0) (W : Γ) (hW : W ≠ 0) (h_loc_11090 : w a ≤ W) (h_loc_25122 : w b ≤ W)
    (h_loc_17032 : w c ≤ W) (h_loc_4118 : w d ≤ W) (hab : W ≤ w (a + b)) :
    w (a * c * exists_integral_adjoint_separator D (a / c) ^ 7) ≤ w (a * b * exists_integral_adjoint_separator D (a / b) ^ 7) ∨
      w (a * c * exists_integral_adjoint_separator D (a / c) ^ 7) ≤ w (c * d * exists_integral_adjoint_separator D (c / d) ^ 7) := by
  have local_valuation_transfer_of_variable_family : (a + b) * exists_integral_adjoint_separator D (a / c) = b * exists_integral_adjoint_separator D (a / b) + d * exists_integral_adjoint_separator D (c / d) := by
    rw [log_deriv_ratio_eq_sub_div D a c ha hc, log_deriv_ratio_eq_sub_div D a b ha hb, log_deriv_ratio_eq_sub_div D c d hc hd]
    have h0 : D a + D b + D c + D d = 0 := by rw [← map_add, ← map_add, ← map_add, hs, map_zero]
    have hA : a * (D a / a) = D a := mul_div_cancel₀ _ ha
    have hB : b * (D b / b) = D b := mul_div_cancel₀ _ hb
    have hC : c * (D c / c) = D c := mul_div_cancel₀ _ hc
    have hD : d * (D d / d) = D d := mul_div_cancel₀ _ hd
    linear_combination hA + hB + hC + hD + h0 - (D c / c) * hs
  have wed_100 : w (a + b) * w (exists_integral_adjoint_separator D (a / c)) ≤
      max (w b * w (exists_integral_adjoint_separator D (a / b))) (w d * w (exists_integral_adjoint_separator D (c / d))) := by
    rw [← map_mul, local_valuation_transfer_of_variable_family, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have h_ne_zero_1256 : W ^ 7 ≠ 0 := pow_ne_zero _ hW
  have cancel : ∀ x y : Γ, x * W ^ 7 ≤ y * W ^ 7 → x ≤ y := fun x y h => by
    calc x = x * W ^ 7 * (W ^ 7)⁻¹ := (mul_inv_cancel_right₀ h_ne_zero_1256 x).symm
      _ ≤ y * W ^ 7 * (W ^ 7)⁻¹ := mul_le_mul_left h _
      _ = y := mul_inv_cancel_right₀ h_ne_zero_1256 y
  simp only [map_mul, map_pow]
  rcases le_max_iff.mp (le_trans (mul_le_mul_left hab _) wed_100) with h1 | h1
  · left
    apply cancel
    calc w a * w c * w (exists_integral_adjoint_separator D (a / c)) ^ 7 * W ^ 7
        = w a * w c * (W * w (exists_integral_adjoint_separator D (a / c))) ^ 7 := by
          rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w c * (w b * w (exists_integral_adjoint_separator D (a / b))) ^ 7 := mul_le_mul_right (pow_le_pow_left' h1 7) _
      _ = w a * w b * w (exists_integral_adjoint_separator D (a / b)) ^ 7 * (w c * w b ^ 6) := by
          rw [mul_pow, pow_succ (w b) 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w b * w (exists_integral_adjoint_separator D (a / b)) ^ 7 * W ^ 7 := by
          apply mul_le_mul_right _ _
          rw [pow_succ W 6, mul_comm (W ^ 6) W]
          exact mul_le_mul' h_loc_17032 (pow_le_pow_left' h_loc_25122 6)
  · right
    apply cancel
    calc w a * w c * w (exists_integral_adjoint_separator D (a / c)) ^ 7 * W ^ 7
        = w a * w c * (W * w (exists_integral_adjoint_separator D (a / c))) ^ 7 := by
          rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w c * (w d * w (exists_integral_adjoint_separator D (c / d))) ^ 7 := mul_le_mul_right (pow_le_pow_left' h1 7) _
      _ = w c * w d * w (exists_integral_adjoint_separator D (c / d)) ^ 7 * (w a * w d ^ 6) := by
          rw [mul_pow, pow_succ (w d) 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w c * w d * w (exists_integral_adjoint_separator D (c / d)) ^ 7 * W ^ 7 := by
          apply mul_le_mul_right _ _
          rw [pow_succ W 6, mul_comm (W ^ 6) W]
          exact mul_le_mul' h_loc_11090 (pow_le_pow_left' h_loc_4118 6)

theorem pair_sum_lt_norm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (wed_100 : Com_101 D v) (hn : o153732 D w v < f670928 D w v) :
    w (v 0 + v 1) < n746359 w v := by
  by_contra has_independent_restrictions
  rw [not_lt] at has_independent_restrictions
  have h4 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using wed_100.eq
  have hi : ∀ i, w (v i) ≤ n746359 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hW : n746359 w v ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (wed_100.ne 0))) (hi 0)).ne'
  have hsq : 0 < n746359 w v ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hW)
  have h_le_5896 : n746359 w v ≤ w (v 1 + v 0) := by rwa [add_comm]
  have h_le_2175 : n746359 w v ≤ w (v 2 + v 3) := by
    rwa [show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg]
  have h_le_3993 : n746359 w v ≤ w (v 3 + v 2) := by rwa [add_comm]
  have hsym : ∀ i j, pp D w v i j = pp D w v j i := fun i j => by
    unfold pp
    rw [weighted_log_deriv_comm D w (v i) (v j) (wed_100.ne i) (wed_100.ne j)]
  have hei_103 : pp D w v 0 1 ≤ o153732 D w v := le_max_left _ _
  have h23 : pp D w v 2 3 ≤ o153732 D w v := le_max_right _ _
  have hlo_156 : pp D w v 1 0 ≤ o153732 D w v := by rw [hsym]; exact hei_103
  have h32 : pp D w v 3 2 ≤ o153732 D w v := by rw [hsym]; exact h23
  have h_mem_2233 : ∀ a b c d : Fin 4, v a + v b + v c + v d = 0 → n746359 w v ≤ w (v a + v b) →
      pp D w v a b ≤ o153732 D w v → pp D w v c d ≤ o153732 D w v → pp D w v a c ≤ o153732 D w v := by
    intro a b c d hs hab hb hd
    rcases zero_sum_quadruple_bound D w (v a) (v b) (v c) (v d) (wed_100.ne a) (wed_100.ne b) (wed_100.ne c) (wed_100.ne d)
      hs (n746359 w v) hW (hi a) (hi b) (hi c) (hi d) hab with h | h
    · exact le_trans ((div_le_div_iff_of_pos_right hsq).mpr h) hb
    · exact le_trans ((div_le_div_iff_of_pos_right hsq).mpr h) hd
  have hdiag : ∀ i, pp D w v i i ≤ o153732 D w v := fun i => by
    simp [pp, exists_integral_adjoint_separator, div_self (wed_100.ne i)]
  have szp_100 : ∀ c ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), pp D w v c.1 c.2 ≤ o153732 D w v := by
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j
    · exact hdiag 0
    · exact hei_103
    · exact h_mem_2233 0 1 2 3 (by linear_combination h4) has_independent_restrictions hei_103 h23
    · exact h_mem_2233 0 1 3 2 (by linear_combination h4) has_independent_restrictions hei_103 h32
    · exact hlo_156
    · exact hdiag 1
    · exact h_mem_2233 1 0 2 3 (by linear_combination h4) h_le_5896 hlo_156 h23
    · exact h_mem_2233 1 0 3 2 (by linear_combination h4) h_le_5896 hlo_156 h32
    · exact h_mem_2233 2 3 0 1 (by linear_combination h4) h_le_2175 h23 hei_103
    · exact h_mem_2233 2 3 1 0 (by linear_combination h4) h_le_2175 h23 hlo_156
    · exact hdiag 2
    · exact h23
    · exact h_mem_2233 3 2 0 1 (by linear_combination h4) h_le_3993 h32 hei_103
    · exact h_mem_2233 3 2 1 0 (by linear_combination h4) h_le_3993 h32 hlo_156
    · exact h32
    · exact hdiag 3
  exact absurd (Finset.sup_le szp_100) (not_le.mpr hn)

theorem dyadic_height_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : NaturalScalarFamilyCondition) (wed_100 : Com_101 D v)
    (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q) (hn : o153732 D w v < f670928 D w v)
    (hN : ¬ SquareCornerBounds D w v) : strict_valuation_product_bounds D w δ (exi_116 v) = strict_valuation_product_bounds D w δ v := by
  have h4 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using wed_100.eq
  have hi : ∀ i, w (v i) ≤ n746359 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have map_zeta_ratio := pair_sum_lt_norm D w v wed_100 hn
  have h_loc_7322 : exi_116 v 0 = v 2 := rfl
  have h_loc_21058 : exi_116 v 1 = v 3 := rfl
  have h_loc_1320 : exi_116 v 2 = v 0 := rfl
  have h_loc_18335 : exi_116 v 3 = v 1 := rfl
  have idempotent_1 : exi_116 (exi_116 v) = v := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨σ, h_le_562⟩ : ∃ σ : Equiv.Perm (Fin 4), exi_116 v = v ∘ σ := by
    refine ⟨Equiv.swap 0 2 * Equiv.swap 1 3, ?_⟩
    funext i
    fin_cases i <;> simp [exi_116, Equiv.swap_apply_def]
  have hnA : n746359 w (exi_116 v) = n746359 w v := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        fin_cases i
        · exact hi 2
        · exact hi 3
        · exact hi 0
        · exact hi 1
    · exact Finset.sup_le fun i _ => by
        have h : ∀ j, w (exi_116 v j) ≤ n746359 w (exi_116 v) := fun j =>
          Finset.le_sup (f := fun j => w (exi_116 v j)) (Finset.mem_univ j)
        fin_cases i
        · exact h 2
        · exact h 3
        · exact h 0
        · exact h 1
  have hpp : ∀ i j, pp D w (exi_116 v) i j = pp D w v (σ i) (σ j) := fun i j => by
    unfold pp
    rw [hnA, h_le_562]
    rfl
  have hep : f670928 D w (exi_116 v) = f670928 D w v := by
    unfold f670928
    apply le_antisymm
    · refine Finset.sup_le fun c _ => ?_
      rw [hpp]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
    · refine Finset.sup_le fun c _ => ?_
      have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (exi_116 v) c.1 c.2)
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa [hpp] using h
  have hnn : o153732 D w (exi_116 v) = o153732 D w v := by
    simp only [o153732, pp, hnA, h_loc_7322, h_loc_21058, h_loc_1320, h_loc_18335]
    exact max_comm _ _
  have aev_102 : scaled_from_cols_weight_le w (exi_116 v) = scaled_from_cols_weight_le w v := by
    simp only [scaled_from_cols_weight_le, hnA, h_loc_7322, h_loc_21058, h_loc_1320, h_loc_18335]
    rw [min_comm]
  have hs : w (exi_116 v 0 + exi_116 v 1) = w (v 0 + v 1) := by
    rw [h_loc_7322, h_loc_21058, show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg]
  have h_loc_24857 : ¬ SquareCornerBounds D w (exi_116 v) := by
    rintro ⟨-, h1, h2⟩
    rw [hs, h_loc_21058] at h1
    rw [hs, h_loc_18335] at h2
    exact hN ⟨hn, h2, h1⟩
  have exists_linear_derivation_matrix : w (v 1) ≤ w (v 0 + v 1) ∨ w (v 3) ≤ w (v 0 + v 1) := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hN ⟨hn, h.1, h.2⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (v i))
  have hm' : n746359 w v = w (v m) := hm
  have hjs : valuation_threshold_1 D w δ (exi_116 v) = valuation_threshold_1 D w δ v := by
    unfold valuation_threshold_1
    simp only [hN, h_loc_24857, h_loc_7322, hnA, ↓reduceIte]
    rcases exists_linear_derivation_matrix with h | h
    · have h0 : w (v 0) < n746359 w v := by
        refine lt_of_le_of_lt ?_ map_zeta_ratio
        have e := w.map_sub (v 0 + v 1) (v 1)
        rw [add_sub_cancel_right] at e
        exact le_trans e (max_le le_rfl h)
      have h2 : w (v 2) = n746359 w v := by
        by_contra eva_108
        have h_loc_3173 : w (v 2) < n746359 w v := lt_of_le_of_ne (hi 2) eva_108
        fin_cases m
        · exact absurd hm' (ne_of_gt h0)
        · exact absurd hm' (ne_of_gt (lt_of_le_of_lt h map_zeta_ratio))
        · exact absurd hm' (ne_of_gt h_loc_3173)
        · have h23 : w (v 2 + v 3) = w (v 3) :=
            Valuation.map_add_eq_of_lt_right w (lt_of_lt_of_le h_loc_3173 (le_of_eq hm'))
          rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg] at h23
          exact absurd (h23.trans hm'.symm) (ne_of_lt map_zeta_ratio)
      simp only [h2, ne_of_lt h0, ↓reduceIte]
    · have h2 : w (v 2) < n746359 w v := by
        refine lt_of_le_of_lt ?_ map_zeta_ratio
        rw [show v 2 = -(v 0 + v 1) - v 3 by linear_combination h4]
        refine le_trans (w.map_sub _ _) (max_le ?_ h)
        rw [Valuation.map_neg]
      have h0 : w (v 0) = n746359 w v := by
        by_contra eva_108
        have h_lt_322 : w (v 0) < n746359 w v := lt_of_le_of_ne (hi 0) eva_108
        fin_cases m
        · exact absurd hm' (ne_of_gt h_lt_322)
        · have hei_103 : w (v 0 + v 1) = w (v 1) :=
            Valuation.map_add_eq_of_lt_right w (lt_of_lt_of_le h_lt_322 (le_of_eq hm'))
          exact absurd (hei_103.trans hm'.symm) (ne_of_lt map_zeta_ratio)
        · exact absurd hm' (ne_of_gt h2)
        · exact absurd hm' (ne_of_gt (lt_of_le_of_lt h map_zeta_ratio))
      simp only [ne_of_lt h2, h0, idempotent_1, ↓reduceIte]
  simp only [strict_valuation_product_bounds, hep, hnn, hnA, aev_102, hs, hjs]

theorem mixed_powers_le_max (nn f670928 b sc x : Γ) (h1 : nn < f670928) (h2 : b < sc) (h3 : sc ≤ 1)
    (hx : x ≤ max nn (b ^ 7 * f670928 / sc ^ 6)) :
    max ((sc * f670928) ^ 6 * x ^ 8) (x ^ 14) ≤
      max ((f670928 * nn) ^ 7) ((b ^ 7 * f670928 ^ 2 / sc ^ 5) ^ 7) := by
  have aev_102 : sc ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h2)
  have hbs : b / sc ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr aev_102), one_mul]; exact h2.le
  rcases le_max_iff.mp hx with hx | hx
  · have eva_108 : nn ≤ f670928 := h1.le
    refine max_le (le_max_of_le_left ?_) (le_max_of_le_left ?_)
    · calc (sc * f670928) ^ 6 * x ^ 8 ≤ (1 * f670928) ^ 6 * nn ^ 8 := by gcongr
        _ = f670928 ^ 6 * nn ^ 7 * nn := by rw [one_mul, mul_assoc, ←     pow_succ]
        _ ≤ f670928 ^ 6 * nn ^ 7 * f670928 := by gcongr
        _ = (f670928 * nn) ^ 7 := by
          rw [mul_pow, pow_succ f670928 6]; simp only [mul_assoc, mul_comm]
    · calc x ^ 14 ≤ nn ^ 14 := by gcongr
        _ = nn ^ 7 * nn ^ 7 := by rw [← pow_add]
        _ ≤ f670928 ^ 7 * nn ^ 7 := by gcongr
        _ = (f670928 * nn) ^ 7 := by rw [mul_pow]
  · refine max_le (le_max_of_le_right ?_) (le_max_of_le_right ?_)
    · calc (sc * f670928) ^ 6 * x ^ 8 ≤ (sc * f670928) ^ 6 * (b ^ 7 * f670928 / sc ^ 6) ^ 8 := by gcongr
        _ = (b ^ 7 * f670928 ^ 2 / sc ^ 5) ^ 7 * (b / sc) ^ 7 := by field_simp
        _ ≤ (b ^ 7 * f670928 ^ 2 / sc ^ 5) ^ 7 * 1 := by gcongr; exact pow_le_one' hbs 7
        _ = _ := mul_one _
    · calc x ^ 14 ≤ (b ^ 7 * f670928 / sc ^ 6) ^ 14 := by gcongr
        _ = (b ^ 7 * f670928 ^ 2 / sc ^ 5) ^ 7 * (b / sc) ^ 49 := by field_simp
        _ ≤ (b ^ 7 * f670928 ^ 2 / sc ^ 5) ^ 7 * 1 := by gcongr; exact pow_le_one' hbs 49
        _ = _ := mul_one _

theorem symbol_eq_log_deriv_sub {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * exists_integral_adjoint_separator D h - δ h / h * exists_integral_adjoint_separator D g := by
  unfold symbol exists_integral_adjoint_separator
  field_simp

theorem log_derivative_div_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem log_deriv_neg_15 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem log_delta_product_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have hgh : g * h ≠ 0 := mul_ne_zero hg hh
  have key : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hw0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr hgh
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw0), map_mul]
  simpa only [Nat.cast_ofNat] using hap.mul g h

theorem valuation_half_le_one_1 {F : Type} [Field F] (w : Valuation F Γ) (e : F) (he : w e ≤ w 2) :
    w (e / 2) ≤ 1 := by
  rw [map_div₀]
  exact div_le_of_le_mul₀ zero_le zero_le (by rwa [one_mul])

theorem delta_units_le {F : Type} [Field F] [CharZero F] (w : Valuation F Γ) (δ q : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [one_mul, map_one, mul_one, Nat.cast_ofNat] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have has_matrix_derivative_at_ratio : δ 0 = 0 := by
    have := hap.mul 0 0
    simp only [mul_zero, zero_mul, map_zero, sub_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  have tan_101 : q 0 = 0 := by
    have := hfr.bound 0
    rw [map_zero, zero_pow two_ne_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  refine ⟨h1, ?_⟩
  have ha := hfr.add 1 (-1)
  rw [add_neg_cancel, has_matrix_derivative_at_ratio, tan_101] at ha
  set Y := (0 - δ 1 - δ (-1)) / 2 with hY
  have tangent_size_one_of_height_axioms : w (q 1) ≤ 1 := by simpa using hfr.bound 1
  have hqm : w (q (-1)) ≤ 1 := by simpa using hfr.bound (-1)
  have exists_norm_reduction : w (2 : F) ≤ 1 := by
    have := w.map_add 1 1
    rw [map_one, max_self, one_add_one_eq_two] at this
    exact this
  have hr : w (0 - q 1 - q (-1) - 1 * -1 - Y ^ 2) ≤ 1 := by
    refine ha.trans ?_
    simp only [map_one, Valuation.map_neg, max_self, one_pow, mul_one]
    exact exists_norm_reduction
  have h_le_7710 : w (Y ^ 2) ≤ 1 := by
    have e : Y ^ 2 = (0 - q 1 - q (-1) - 1 * -1) - (0 - q 1 - q (-1) - 1 * -1 - Y ^ 2) := by ring
    rw [e]
    refine Valuation.map_sub_le w ?_ hr
    refine Valuation.map_sub_le w ?_ (by simp)
    exact Valuation.map_sub_le w (Valuation.map_sub_le w (by simp) tangent_size_one_of_height_axioms) hqm
  have h_loc_16465 : w Y ≤ 1 := by
    by_contra hc
    push Not at hc
    have := one_lt_pow' hc (two_ne_zero)
    rw [← map_pow] at this
    exact absurd h_le_7710 (not_le.mpr this)
  have hs : w (δ 1 + δ (-1)) ≤ w 2 := by
    have e : δ 1 + δ (-1) = -(2 * Y) := by rw [hY]; field_simp; ring
    rw [e, Valuation.map_neg, map_mul]
    exact mul_le_of_le_one_right' h_loc_16465
  have e : δ (-1) = (δ 1 + δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w hs h1

theorem unit_error_tuple_bound {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (h1 : w (δ 1) ≤ w 2) (hm1 : w (δ (-1)) ≤ w 2)
    (v : Fin 4 → F) (eva_108 : ∀ i, v i ≠ 0) (hb : v 0 + v 1 ≠ 0) (hs : v 2 + v 3 = -(v 0 + v 1)) :
    w ((distinguished_field_element_5 D δ v - distinguished_field_element_5 D δ (exi_116 v)) * (v 1 * v 3)) ≤
      max (w ((v 0 + v 1) * exists_integral_adjoint_separator D ((v 0 + v 1) / v 3))) (w ((v 0 + v 1) * exists_integral_adjoint_separator D (v 1 / v 3))) := by
  have h0 := eva_108 0
  have h_loc_21736 := eva_108 1
  have h3 := eva_108 3
  have hX : v 1 / v 3 ≠ 0 := div_ne_zero h_loc_21736 h3
  have hh : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero hb h3
  have hg1 : v 3 / v 1 ≠ 0 := div_ne_zero h3 h_loc_21736
  have h_le_3312 : -((v 0 + v 1) / v 3) ≠ 0 := neg_ne_zero.mpr hh
  have hg2 : -(v 0 + v 1) / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) h_loc_21736
  have e1 := log_delta_product_bound w δ hap _ _ hX hg1
  have e2 := log_delta_product_bound w δ hap _ _ h_le_3312 hg1
  have spe_100 := log_delta_product_bound w δ hap (-1) _ (by norm_num) hh
  have bracket_quadratic_form_le : v 1 / v 3 * (v 3 / v 1) = 1 := by field_simp
  have definable_formula_exists_arrays : -((v 0 + v 1) / v 3) * (v 3 / v 1) = -(v 0 + v 1) / v 1 := by field_simp
  have eva_104 : -1 * ((v 0 + v 1) / v 3) = -((v 0 + v 1) / v 3) := by ring
  rw [bracket_quadratic_form_le] at e1
  rw [definable_formula_exists_arrays] at e2
  rw [eva_104] at spe_100
  obtain ⟨decode_assignment, number_field_polynomial_4, e1⟩ : ∃ x, x = δ 1 / 1 - δ (v 1 / v 3) / (v 1 / v 3) -
      δ (v 3 / v 1) / (v 3 / v 1) ∧ w x ≤ w 2 := ⟨_, rfl, e1⟩
  obtain ⟨E2, double_block_equiv_1, e2⟩ : ∃ x, x = δ (-(v 0 + v 1) / v 1) / (-(v 0 + v 1) / v 1) -
      δ (-((v 0 + v 1) / v 3)) / (-((v 0 + v 1) / v 3)) - δ (v 3 / v 1) / (v 3 / v 1) ∧
      w x ≤ w 2 := ⟨_, rfl, e2⟩
  obtain ⟨indexed_polynomial_row, specialize_rename_eq_aeval, spe_100⟩ : ∃ x, x = δ (-((v 0 + v 1) / v 3)) / (-((v 0 + v 1) / v 3)) -
      δ (-1) / (-1) - δ ((v 0 + v 1) / v 3) / ((v 0 + v 1) / v 3) ∧ w x ≤ w 2 := ⟨_, rfl, spe_100⟩
  have ja : distinguished_field_element_5 D δ (exi_116 v) =
      (v 2 + v 3) * sec_103 D δ (v 3 / v 1) ((v 2 + v 3) / v 1) / (v 3 * v 1) := rfl
  have key : (distinguished_field_element_5 D δ v - distinguished_field_element_5 D δ (exi_116 v)) * (v 1 * v 3) =
      (v 0 + v 1) * exists_integral_adjoint_separator D ((v 0 + v 1) / v 3) * ((δ 1 / 1 - decode_assignment) / 2) +
      (v 0 + v 1) * exists_integral_adjoint_separator D (v 1 / v 3) * ((E2 + indexed_polynomial_row + δ (-1) / (-1)) / 2) := by
    rw [ja, hs]
    unfold distinguished_field_element_5 sec_103
    rw [symbol_eq_log_deriv_sub D δ _ _ hX hh, symbol_eq_log_deriv_sub D δ _ _ hg1 hg2, number_field_polynomial_4, double_block_equiv_1, specialize_rename_eq_aeval,
      log_derivative_div_2 D (v 1) (v 3) h_loc_21736 h3, log_derivative_div_2 D (v 0 + v 1) (v 3) hb h3,
      log_derivative_div_2 D (v 3) (v 1) h3 h_loc_21736,
      log_derivative_div_2 D (-(v 0 + v 1)) (v 1) (neg_ne_zero.mpr hb) h_loc_21736, log_deriv_neg_15]
    field_simp
    ring
  have ha : w ((δ 1 / 1 - decode_assignment) / 2) ≤ 1 := by
    rw [div_one]
    exact valuation_half_le_one_1 w _ (Valuation.map_sub_le w h1 e1)
  have hb' : w ((E2 + indexed_polynomial_row + δ (-1) / (-1)) / 2) ≤ 1 := by
    refine valuation_half_le_one_1 w _ ?_
    rw [div_neg, div_one, ← sub_eq_add_neg]
    exact Valuation.map_sub_le w (le_trans (Valuation.map_add w _ _) (max_le e2 spe_100)) hm1
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_right' ha).trans (le_max_left _ _)
  · rw [map_mul]
    exact (mul_le_of_le_one_right' hb').trans (le_max_right _ _)

theorem max_comparison_estimate (m1 ad_cube_apply_eq_ad_apply A sc j AnalyticPolynomials_1 DedekindArithmetic_10 nn f670928 b : Γ) (hm1 : m1 ≠ 0) (thr_100 : ad_cube_apply_eq_ad_apply ≠ 0)
    (hA : A = max m1 ad_cube_apply_eq_ad_apply) (aev_102 : sc = min m1 ad_cube_apply_eq_ad_apply / A)
    (hj : j * (m1 * ad_cube_apply_eq_ad_apply) ≤ max AnalyticPolynomials_1 DedekindArithmetic_10) (h_le_6454 : AnalyticPolynomials_1 ^ 7 ≤ nn * (sc ^ 5 * A ^ 7))
    (h_le_5311 : DedekindArithmetic_10 ^ 7 ≤ b ^ 7 * f670928 / sc ^ 6 * (sc ^ 5 * A ^ 7)) :
    (m1 * ad_cube_apply_eq_ad_apply) ^ 2 * j ^ 7 * A ^ 3 ≤ max nn (b ^ 7 * f670928 / sc ^ 6) := by
  have h_ne_zero_861 : A ≠ 0 := by rw [hA]; rcases le_total m1 ad_cube_apply_eq_ad_apply with h | h <;> simp [h, hm1, thr_100]
  have stable_subspace_of_commuting_span : min m1 ad_cube_apply_eq_ad_apply ≠ 0 := by rcases le_total m1 ad_cube_apply_eq_ad_apply with h | h <;> simp [h, hm1, thr_100]
  have hne_108 : sc ≠ 0 := by rw [aev_102]; exact div_ne_zero stable_subspace_of_commuting_span h_ne_zero_861
  have hm : m1 * ad_cube_apply_eq_ad_apply = sc * A ^ 2 := by
    rw [aev_102, ← min_mul_max m1 ad_cube_apply_eq_ad_apply, ← hA]; field_simp
  have hc : sc ^ 5 * A ^ 7 ≠ 0 := mul_ne_zero (pow_ne_zero _ hne_108) (pow_ne_zero _ h_ne_zero_861)
  have e : (m1 * ad_cube_apply_eq_ad_apply) ^ 2 * j ^ 7 * A ^ 3 = (j * (m1 * ad_cube_apply_eq_ad_apply)) ^ 7 / (sc ^ 5 * A ^ 7) := by
    rw [hm]; field_simp
  rw [e, div_le_iff₀ (zero_lt_iff.mpr hc)]
  rcases le_max_iff.mp hj with h | h
  · calc (j * (m1 * ad_cube_apply_eq_ad_apply)) ^ 7 ≤ AnalyticPolynomials_1 ^ 7 := by gcongr
      _ ≤ nn * (sc ^ 5 * A ^ 7) := h_le_6454
      _ ≤ _ := by gcongr; exact le_max_left _          _
  · calc (j * (m1 * ad_cube_apply_eq_ad_apply)) ^ 7 ≤ DedekindArithmetic_10 ^ 7 := by gcongr
      _ ≤ b ^ 7 * f670928 / sc ^ 6 * (sc ^ 5 * A ^     7) := h_le_5311
      _ ≤ _ := by gcongr; exact le_max_right           _ _

theorem mul_pow_seven_le (m A o nn : Γ) (h_ne_zero_861 : A ≠ 0) (hp : m * m * o ^ 7 / A ^ 2 ≤ nn) :
    (m * o) ^ 7 ≤ nn * ((m / A) ^ 5 * A ^ 7) := by
  calc (m * o) ^ 7 = m * m * o ^ 7 / A ^ 2 * ((m / A) ^ 5 * A ^ 7) := by field_simp
    _ ≤ _ := by gcongr

theorem seventh_power_product_le (m1 ad_cube_apply_eq_ad_apply A sc o be f670928 : Γ) (h_ne_zero_861 : A ≠ 0) (hne_108 : sc ≠ 0)
    (hm : m1 * ad_cube_apply_eq_ad_apply = sc * A ^ 2) (hp : m1 * ad_cube_apply_eq_ad_apply * o ^ 7 / A ^ 2 ≤ f670928) :
    (be * o) ^ 7 ≤ (be / A) ^ 7 * f670928 / sc ^ 6 * (sc ^ 5 * A ^ 7) := by
  calc (be * o) ^ 7 = (be / A) ^ 7 * (m1 * ad_cube_apply_eq_ad_apply * o ^ 7 / A ^ 2) / sc ^ 6 * (sc ^ 5 * A ^ 7) := by
        rw [hm]; field_simp
    _ ≤ _ := by gcongr; exact zero_le


theorem pair_sum_log_deriv_eq_neg {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (eva_108 : ∀ i, v i ≠ 0) (hb : v 0 + v 1 ≠ 0)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) :
    (v 0 + v 1) * exists_integral_adjoint_separator D ((v 0 + v 1) / v 3) = -(v 2 * exists_integral_adjoint_separator D (v 2 / v 3)) ∧
    (v 0 + v 1) * exists_integral_adjoint_separator D ((v 0 + v 1) / v 3) =
      v 0 * exists_integral_adjoint_separator D (v 0 / v 1) + (v 0 + v 1) * exists_integral_adjoint_separator D (v 1 / v 3) := by
  have hD : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    have := congrArg D hsum
    simpa [map_add] using this
  have h0 := eva_108 0
  have h1 := eva_108 1
  have h2 := eva_108 2
  have h3 := eva_108 3
  rw [log_derivative_div_2 D (v 0 + v 1) (v 3) hb h3, log_derivative_div_2 D (v 2) (v 3) h2 h3,
    log_derivative_div_2 D (v 0) (v 1) h0 h1, log_derivative_div_2 D (v 1) (v 3) h1 h3]
  unfold exists_integral_adjoint_separator
  rw [map_add]
  constructor
  · field_simp
    linear_combination v 3 * hD - D (v 3) * hsum
  · field_simp
    ring

theorem dyadic_threshold_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : NaturalScalarFamilyCondition) (wed_100 : Com_101 D v)
    (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q) (hn : o153732 D w v < f670928 D w v)
    (hN : SquareCornerBounds D w v) : strict_valuation_product_bounds D w δ (exi_116 v) = strict_valuation_product_bounds D w δ v := by
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ1, h_loc_18390⟩ := delta_units_le w δ q hap hfr
  obtain ⟨heq, eva_108, hoff, -⟩ := wed_100
  have hN' := hN
  obtain ⟨hnn, hb1, h_mem_2364⟩ := hN
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using heq
  have hs : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hsum
  have hbe : v 0 + v 1 ≠ 0 := hoff 0 1 (by decide)
  have hw0 : w (v 0) = w (v 1) := by
    have := Valuation.map_sub_eq_of_lt_right w hb1
    rwa [add_sub_cancel_right] at this
  have exists_norm_reduction : w (v 2) = w (v 3) := by
    have h' : w (-(v 0 + v 1)) < w (v 3) := by rwa [Valuation.map_neg]
    have := Valuation.map_sub_eq_of_lt_right w h'
    rwa [← hs, add_sub_cancel_right] at this
  have hm1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (eva_108 1)
  have thr_100 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (eva_108 3)
  have hnA : n746359 w v = max (w (v 1)) (w (v 3)) := by
    unfold n746359
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hw0, exists_norm_reduction]
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have h_loc_2283 : n746359 w (exi_116 v) = n746359 w v := by
    rw [hnA]
    unfold n746359
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [exi_116, hw0, exists_norm_reduction]
    · exact max_le (Finset.le_sup (f := fun i => w (exi_116 v i)) (Finset.mem_univ 3))
        (Finset.le_sup (f := fun i => w (exi_116 v i)) (Finset.mem_univ 1))
  have h_ne_zero_861 : n746359 w v ≠ 0 := by
    rw [hnA]; rcases le_total (w (v 1)) (w (v 3)) with h | h <;> simp [h, hm1, thr_100]
  have hσ : exi_116 v = v ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
    funext i
    fin_cases i <;> simp [exi_116, Equiv.swap_apply_def]
  have hep : w_arith.LevelSeven_1.f670928 D w (exi_116 v) = w_arith.LevelSeven_1.f670928 D w v := by
    rw [hσ]; exact (valuation_invariants_perm D w v _).1
  have h_loc_3600 : w_arith.LevelSeven_1.o153732 D w (exi_116 v) = w_arith.LevelSeven_1.o153732 D w v := by
    have e : w_arith.LevelSeven_1.o153732 D w (exi_116 v) = max (pp D w v 2 3) (pp D w v 0 1) := by
      unfold w_arith.LevelSeven_1.o153732 pp
      rw [h_loc_2283]
      rfl
    rw [e, max_comm]
    rfl
  have aev_102 : scaled_from_cols_weight_le w v = min (w (v 1)) (w (v 3)) / n746359 w v := by
    unfold scaled_from_cols_weight_le
    rw [hw0, exists_norm_reduction, max_self, max_self]
  have h_loc_10082 : scaled_from_cols_weight_le w (exi_116 v) = scaled_from_cols_weight_le w v := by
    unfold scaled_from_cols_weight_le
    rw [h_loc_2283]
    show min (max (w (v 2)) (w (v 3))) (max (w (v 0)) (w (v 1))) / n746359 w v = _
    rw [min_comm]
  have h_loc_12369 : w (exi_116 v 0 + exi_116 v 1) = w (v 0 + v 1) := by
    show w (v 2 + v 3) = _
    rw [hs, Valuation.map_neg]
  have h_loc_24857 : SquareCornerBounds D w (exi_116 v) := by
    refine ⟨by rw [h_loc_3600, hep]; exact hnn, ?_, ?_⟩
    · show w (v 2 + v 3) < w (v 3)
      rw [hs, Valuation.map_neg]; exact h_mem_2364
    · show w (v 2 + v 3) < w (v 1)
      rw [hs, Valuation.map_neg]; exact hb1
  have height_bound_prod : ∏ i, exi_116 v i = ∏ i, v i := by
    simp only [Fin.prod_univ_four]
    show v 2 * v 3 * v 0 * v 1 = _
    ring
  have h_loc_11980 : w_arith.LevelSeven_1.valuation_threshold_1 D w δ v = w ((∏ i, v i) * distinguished_field_element_5 D δ v ^ 7) * n746359 w v ^ 3 := by
    unfold w_arith.LevelSeven_1.valuation_threshold_1
    rw [if_pos hN']
  have h_loc_17273 : w_arith.LevelSeven_1.valuation_threshold_1 D w δ (exi_116 v) =
      w ((∏ i, v i) * distinguished_field_element_5 D δ (exi_116 v) ^ 7) * n746359 w v ^ 3 := by
    unfold w_arith.LevelSeven_1.valuation_threshold_1
    rw [if_pos h_loc_24857, height_bound_prod, h_loc_2283]
  have hwP : w (∏ i, v i) = (w (v 1) * w (v 3)) ^ 2 := by
    simp only [Fin.prod_univ_four, map_mul]
    rw [hw0, exists_norm_reduction, mul_pow, sq, sq]
    simp only [mul_comm, mul_left_comm]
  have h_le_6195 : pp D w v 1 3 ≤ w_arith.LevelSeven_1.f670928 D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
  have h_loc_6044 : pp D w v 2 3 ≤ w_arith.LevelSeven_1.o153732 D w v := le_max_right _ _
  have h_lt_370 : pp D w v 0 1 ≤ w_arith.LevelSeven_1.o153732 D w v := le_max_left _ _
  have h_loc_12645 : pp D w v 1 3 = w (v 1) * w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7 / n746359 w v ^ 2 := by
    simp only [pp, map_mul, map_pow]
  have h_mem_1088 : pp D w v 2 3 = w (v 3) * w (v 3) * w (exists_integral_adjoint_separator D (v 2 / v 3)) ^ 7 / n746359 w v ^ 2 := by
    simp only [pp, map_mul, map_pow, exists_norm_reduction]
  have h_loc_17818 : pp D w v 0 1 = w (v 1) * w (v 1) * w (exists_integral_adjoint_separator D (v 0 / v 1)) ^ 7 / n746359 w v ^ 2 := by
    simp only [pp, map_mul, map_pow, hw0]
  rw [h_loc_12645] at h_le_6195
  rw [h_mem_1088] at h_loc_6044
  rw [h_loc_17818] at h_lt_370
  unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
  rw [h_loc_17273, h_loc_11980, hep, h_loc_3600, h_loc_10082, h_loc_12369, h_loc_2283]
  by_cases blo_104 : w (distinguished_field_element_5 D δ (exi_116 v)) = w (distinguished_field_element_5 D δ v)
  · rw [map_mul, map_mul, map_pow, map_pow, blo_104]
  set J := distinguished_field_element_5 D δ v with h_loc_2352
  set J' := distinguished_field_element_5 D δ (exi_116 v) with h_arg_6489
  have h_le_7274 : w J ≤ w (J - J') ∧ w J' ≤ w (J - J') := by
    rcases lt_or_gt_of_ne blo_104 with h | h
    · rw [Valuation.map_sub_eq_of_lt_left w h]; exact ⟨le_rfl, h.le⟩
    · rw [Valuation.map_sub_eq_of_lt_right w h]; exact ⟨h.le, le_rfl⟩
  have hd := unit_error_tuple_bound D w δ hap hδ1 h_loc_18390 v eva_108 hbe hs
  rw [← h_loc_2352, ← h_arg_6489, map_mul, map_mul] at hd
  obtain ⟨h_loc_16513, h_loc_23853⟩ := pair_sum_log_deriv_eq_neg D v eva_108 hbe hsum
  set A := n746359 w v with h_arg_14139
  set m1 := w (v 1) with h_arg_11556
  set ad_cube_apply_eq_ad_apply := w (v 3) with h_arg_2946
  set h_loc_23271 := scaled_from_cols_weight_le w v with h_arg_8360
  set b := w (v 0 + v 1) / A with h_arg_12842
  set h_loc_22694 := w_arith.LevelSeven_1.f670928 D w v with h_arg_3097
  set h_loc_21979 := w_arith.LevelSeven_1.o153732 D w v with h_arg_7456
  have hne_108 : h_loc_23271 ≠ 0 := by
    rw [aev_102]
    refine div_ne_zero ?_ h_ne_zero_861
    rcases le_total m1 ad_cube_apply_eq_ad_apply with h | h <;> simp [h, hm1, thr_100]
  have hm : m1 * ad_cube_apply_eq_ad_apply = h_loc_23271 * A ^ 2 := by
    rw [aev_102, hnA, ← min_mul_max m1 ad_cube_apply_eq_ad_apply]; field_simp
  have h_lt_777 : b < h_loc_23271 := by
    rw [aev_102]
    exact div_lt_div_of_pos_right (lt_min hb1 h_mem_2364) (zero_lt_iff.mpr h_ne_zero_861)
  have h_loc_20578 : h_loc_23271 ≤ 1 := by
    rw [aev_102, div_le_iff₀ (zero_lt_iff.mpr h_ne_zero_861), one_mul, hnA]
    exact min_le_max
  have h_le_5311 : w ((v 0 + v 1) * exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7 ≤
      b ^ 7 * h_loc_22694 / h_loc_23271 ^ 6 * (h_loc_23271 ^ 5 * A ^ 7) := by
    rw [map_mul]
    exact seventh_power_product_le m1 ad_cube_apply_eq_ad_apply A h_loc_23271 _ _ h_loc_22694 h_ne_zero_861 hne_108 hm h_le_6195
  obtain ⟨AnalyticPolynomials_1, h_le_6454, h_le_4025⟩ : ∃ AnalyticPolynomials_1 : Γ, AnalyticPolynomials_1 ^ 7 ≤ h_loc_21979 * (h_loc_23271 ^ 5 * A ^ 7) ∧
      w ((v 0 + v 1) * exists_integral_adjoint_separator D ((v 0 + v 1) / v 3)) ≤ max AnalyticPolynomials_1 (w ((v 0 + v 1) * exists_integral_adjoint_separator D (v 1 / v 3))) := by
    rcases le_total ad_cube_apply_eq_ad_apply m1 with h | h
    · refine ⟨w (v 2 * exists_integral_adjoint_separator D (v 2 / v 3)), ?_, ?_⟩
      · have h_ne_zero_706 : h_loc_23271 = ad_cube_apply_eq_ad_apply / A := by rw [aev_102, hnA, min_eq_right h]
        rw [map_mul, exists_norm_reduction, h_ne_zero_706]
        exact mul_pow_seven_le ad_cube_apply_eq_ad_apply A _ h_loc_21979           h_ne_zero_861 h_loc_6044
      · rw [h_loc_16513, Valuation.map_neg]; exact le_max_left _ _
    · refine ⟨w (v 0 * exists_integral_adjoint_separator D (v 0 / v 1)), ?_, ?_⟩
      · have h_ne_zero_706 : h_loc_23271 = m1 / A := by rw [aev_102, hnA, min_eq_left h]
        rw [map_mul, hw0, h_ne_zero_706]
        exact mul_pow_seven_le m1 A _ h_loc_21979           h_ne_zero_861 h_lt_370
      · rw [h_loc_23853]; exact Valuation.map_add w _ _
  have h_loc_9611 : ∀ j : Γ, j ≤ w (J - J') →
      (m1 * ad_cube_apply_eq_ad_apply) ^ 2 * j ^ 7 * A ^ 3 ≤ max h_loc_21979 (b ^ 7 * h_loc_22694 / h_loc_23271 ^ 6) := by
    intro j hj
    refine max_comparison_estimate m1 ad_cube_apply_eq_ad_apply A h_loc_23271 j AnalyticPolynomials_1 _ h_loc_21979 h_loc_22694 b hm1 thr_100 hnA aev_102 ?_ h_le_6454 h_le_5311
    calc j * (m1 * ad_cube_apply_eq_ad_apply) ≤ w (J - J') * (m1 * ad_cube_apply_eq_ad_apply) := by gcongr
      _ ≤ max (w ((v 0 + v 1) * exists_integral_adjoint_separator D ((v 0 + v 1) / v 3)))
          (w ((v 0 + v 1) * exists_integral_adjoint_separator D (v 1 / v 3))) := by exact  hd
      _ ≤ _ := max_le h_le_4025 (le_max_right _ _)
  have habs := fun x hx => mixed_powers_le_max h_loc_21979 h_loc_22694 b h_loc_23271 x hnn h_lt_777 h_loc_20578 hx
  rw [map_mul, map_mul, map_pow, map_pow, hwP]
  rw [max_eq_left (habs _ (h_loc_9611 _ h_le_7274.2)), max_eq_left (habs _ (h_loc_9611 _ h_le_7274.1))]

end ValuedDerivation

theorem intermediate_field_valuation_property_4 : valued_subfield_condition_2 := by
  unfold valued_subfield_condition_2 valuation_extension_hypothesis Val IterateGrowthBounds
  intro hA K F _ _ _ _ _ D u hu w δ q hw hap hfr
  have hB : ∀ v : Fin 4 → F, Com_101 D v → ∀ i j : Fin 3, o153732 D w (mul_eq_map_inv_of_inv_eq i v) < f670928 D w v →
      o153732 D w (mul_eq_map_inv_of_inv_eq j v) < f670928 D w v → i = j := fun v wed_100 => ValuedDerivation.pair_gap_comparison D w v wed_100
  have hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), f670928 D w (v ∘ τ) = f670928 D w v ∧
      (exists_transformed_value_lt_threshold D w (v ∘ τ) ↔ exists_transformed_value_lt_threshold D w v) ∧ (Com_101 D v → Com_101 D (v ∘ τ)) :=
    fun v τ => ValuedDerivation.valuation_invariants_perm D w v τ
  have hgen : ∀ v : Fin 4 → F, Com_101 D v → o153732 D w v < f670928 D w v →
      strict_valuation_product_bounds D w δ (v ∘ Equiv.swap 0 1) = strict_valuation_product_bounds D w δ v ∧ strict_valuation_product_bounds D w δ (v ∘ Equiv.swap 2 3) = strict_valuation_product_bounds D w δ v ∧
      strict_valuation_product_bounds D w δ (exi_116 v) = strict_valuation_product_bounds D w δ v := by
    intro v wed_100 hn
    by_cases hN : SquareCornerBounds D w v
    · exact ⟨ValuedDerivation.dyadic_pair_estimate_1 D w δ q v hA wed_100 hw hap hfr hn hN,
        ValuedDerivation.dyadic_product_estimate D w δ q v hA wed_100 hw hap hfr hn hN,
        ValuedDerivation.dyadic_threshold_estimate D w δ q v hA wed_100 hw hap hfr hn hN⟩
    · exact ⟨ValuedDerivation.dyadic_corner_estimate D w δ q v hA wed_100 hw hap hfr hn hN,
        ValuedDerivation.dyadic_ratio_estimate D w δ q v hA wed_100 hw hap hfr hn hN,
        ValuedDerivation.dyadic_height_estimate D w δ q v hA wed_100 hw hap hfr hn hN⟩
  have hA' := ValuedDerivation.pair_norm_gap_comparison D w δ u hu (hB u hu)
  refine ⟨hA'.1, fun σ => ?_, hA'.2⟩
  by_cases hz : exists_transformed_value_lt_threshold D w u
  · exact ValuedDerivation.generic_pair_gap_comparison D w δ u hB hgen hC hu σ hz ((hC u σ).2.1.mpr hz)
  · exact ValuedDerivation.automorphy_ratio_estimate D w δ u (ValuedDerivation.three_term_symbol_estimate D w δ hw hap) hu σ (hC u σ).1 hz
      (fun h => hz ((hC u σ).2.1.mp h))

end w_arith.LevelSeven_1
