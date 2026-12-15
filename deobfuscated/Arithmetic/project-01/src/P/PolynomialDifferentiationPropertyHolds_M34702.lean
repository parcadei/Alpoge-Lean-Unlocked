import P.BoundedDoubledCoordinates_M38260
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
open SiegelGeometry.weighted_degree_sequence_condition.G

theorem exists_linear_le_two_pow (A B : ℕ) : ∃ m, A * m + B ≤ 2 ^ m := by
  refine ⟨2 * (2 * A + B), ?_⟩
  have h : 2 * A + B + 1 ≤ 2 ^ (2 * A + B) := Nat.lt_two_pow_self
  rw [two_mul (2 * A + B), pow_add]
  nlinarith [Nat.mul_le_mul h h]

theorem exists_bounded_matrix_witness {κ : Type} [Fintype κ] [DecidableEq κ] (J : ℕ) (v : ℕ → κ → κ → ℤ) (B E : ℝ) (hB : 1 ≤ B)
    (hE : 0 ≤ E) (wed_100 : ∀ j < J, ∀ a b, ‖v j a b‖ ≤ B)
    (blo_104 : (3 * B) ^ (Fintype.card κ * Fintype.card κ) * E ≤ J) :
    ∃ (w : κ → κ → ℤ) (P : Finset ℕ), E ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w := by
  obtain ⟨w, -, hw⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := Finset.range J) (f := v)
    (t := Fintype.piFinset fun _ : κ => Fintype.piFinset fun _ : κ => Finset.Icc (-(⌊B⌋₊ : ℤ)) ⌊B⌋₊) (b := E)
    (fun j hj => Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.2 fun b => by
      have h := wed_100 j (Finset.mem_range.1 hj) a b
      rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.le_floor, ← Int.natCast_floor_eq_floor (by linarith)] at h
      exact Finset.mem_Icc.2 (abs_le.1 h))
    ⟨0, Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.2 fun b => by simp⟩ (by
      have h1 : (Finset.Icc (-(⌊B⌋₊ : ℤ)) ⌊B⌋₊).card = 2 * ⌊B⌋₊ + 1 := by
        rw [Int.card_Icc]
        omega
      have h2 := Nat.floor_le (zero_le_one.trans hB)
      rw [Finset.card_range, nsmul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hE) blo_104
      rw [Fintype.card_piFinset]
      simp only [Fintype.card_piFinset, h1, Finset.prod_const, Finset.card_univ]
      push_cast
      rw [← pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _)
  exact ⟨w, _, hw, fun j hj => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2⟩⟩

theorem polynomial_differentiation_property_holds : differential_degree_condition := by
  intro count_le_succ_height_mul_pi polynomial_matrix_data_5 polynomial_differentiation valuation_aeval_eq_one_map polynomial_specialization_condition_holds_10 g c₀
  obtain ⟨C0, -, hE⟩ := valuation_aeval_eq_one_map g
  obtain ⟨C, hC, hT⟩ := polynomial_specialization_condition_holds_10 g
  obtain ⟨c1, h1⟩ := exists_pow_bound (16 * C) 4
  set n := Fintype.card (power_series_order_ideal g × power_series_order_ideal g) * Fintype.card (power_series_order_ideal g × power_series_order_ideal g) with hn
  obtain ⟨m, hm⟩ := exists_linear_le_two_pow (c₀ * n) ((c1 + c₀ + 1) * n + 7)
  obtain ⟨p, hp⟩ : ∃ p, p = c1 + (m + 1) * c₀ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (p + 1) * n + 1 := ⟨_, rfl⟩
  have h_loc_21879 : (D + 6 : ℝ) ≤ 2 ^ m := by
    have : D + 6 ≤ 2 ^ m := le_trans (le_of_eq (by rw [hD, hp]; ring)) hm
    exact_mod_cast this
  obtain ⟨c2, h2⟩ := exists_pow_bound p 1
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, h3⟩ := exists_pow_bound ((D + 6) ^ c₀) c₀
  refine ⟨c2 + curve_point_vanishing_of_fiber_hypotheses, fun G _ ρ 𝒯 A a τ₀ Y Z hG hτ h_loc_1991 => ?_⟩
  obtain ⟨evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ := hG.base
  have hY := hG.two
  have hR := evr_100.1
  have map_zeta_ratio : 1 ≤ Z := by linarith
  set E := Real.exp Z with hle_121
  have h_loc_11651 : Z + 1 ≤ E := Real.add_one_le_exp Z
  have number_field_polynomial_4 : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 h_loc_1991
  have h_le_6454 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with blo_104
  have bracket_quadratic_form_le : 18 * E ≤ q := Nat.le_ceil _
  have complex_sequence_estimate : E ^ D ≤ J := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have complex_block_matrix : 0 < J := Nat.ceil_pos.2 (by positivity)
  have h_ne_zero_368 : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 complex_block_matrix
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have definable_formula_exists_arrays : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have mutual_dependence_and_separation_1 : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ number_field_polynomial_4
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp h_ne_zero_368, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul definable_formula_exists_arrays mutual_dependence_and_separation_1 (Nat.cast_nonneg _) (by positivity)
  have ht : ∀ j < J, (j : ℝ) / (q * J : ℕ) ≤ a.R / 18 := fun j hj => by
    have h4 : 1 ≤ a.R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul def_100 hYE (by linarith) hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ h_ne_zero_368, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / (q * J : ℕ) - a.c‖ = (j : ℝ) / (q * J : ℕ) := fun j => by
    rw [blm_100, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j : ℕ, ∃ v : HomogeneousDerivationPolynomial g ℤ, j < J → has_normalized_inverse_data (E ^ p) v ∧ ∃ τ ∈ 𝒯, τ false = sym (a.β (j / (q * J : ℕ))) ∧
      ∃ 𝔥 N, root_coordinate_condition 𝔥 (τ false) ∧ HomogeneousMetricData 𝔥 N v ∧ (N : ℝ) ≤ Z ^ (c2 + curve_point_vanishing_of_fiber_hypotheses) := fun j => by
    by_cases hj : j < J
    swap
    · exact ⟨0, fun h => absurd h hj⟩
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / (q * J : ℕ) := by positivity
    obtain ⟨τ, hτ1, hτ2, 𝔥, N, a1, a2, a3⟩ := hG.pairing_bound_of_geometric_decay j (q * J) (mul_pos q0 complex_block_matrix)
      (hj.le.trans (Nat.le_mul_of_pos_left J q0)) (by linarith)
    have hN := ((polynomial_matrix_data_5 g _).2.1 𝔥 a1.1).1
    obtain ⟨v, wed_100⟩ := ((count_le_succ_height_mul_pi g 𝔥 _ hN).2.2.2.1 N).1 a2
    have le_one_sub_inv_mul : (N : ℝ) ≤ ((D + 6) * Z) ^ c₀ := a3.trans (pow_le_pow_left₀
      (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _)
    have e1 := polynomial_differentiation g a evr_100 (j / (q * J : ℕ)) (by rw [mem_ball, dist_eq_norm, hnm]; linarith)
    rw [hnm, ← hτ2, blm_100, ← auxiliary_height_bound] at e1
    have e2 := ((hE _ (hG.pro_100.mem _ par_102 false)).2.2.2 _ a1.1.1).2
    have spe_100 := (e2 2 one_le_two ((e2 _ (by
      rw [le_div_iff₀ (by linarith)]
      linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]
      linarith))).2.2.2.2.1 _ hτ
    refine ⟨v, fun _ => ⟨normalized_inverse_mono ((hT 𝔥 _ N v hN wed_100).2.2.1 _ (by linarith) spe_100) ?_, τ, hτ1, hτ2, 𝔥, N, a1, wed_100, ?_⟩⟩
    · have iterate_two_pow_le_ack : (N : ℝ) ≤ (E ^ (m + 1)) ^ c₀ := le_one_sub_inv_mul.trans (pow_le_pow_left₀ (by positivity) (by
        rw [pow_succ]
        exact mul_le_mul (h_loc_21879.trans (pow_le_pow_left₀ zero_le_two (by linarith) m)) (by linarith) (by linarith)
          (by positivity)) _)
      calc C * N * (2 * Real.exp Y) ^ 4 ≤ C * N * (2 * E) ^ 4 := by gcongr
        _ = 16 * C * E ^ 4 * N := by ring
        _ ≤ E ^ c1 * (E ^ (m + 1)) ^ c₀ := mul_le_mul (h1 E (by linarith)) iterate_two_pow_le_ack (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [hp, pow_add E c1, pow_mul]
    · rw [mul_pow] at le_one_sub_inv_mul
      exact (le_one_sub_inv_mul.trans (h3 Z (by linarith))).trans (pow_le_pow_right₀ map_zeta_ratio (by omega))
  choose v wed_100 using key
  obtain ⟨w, P, p1, p2⟩ : ∃ (w : HomogeneousDerivationPolynomial g ℤ) (P : Finset ℕ), E ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w :=
    exists_bounded_matrix_witness J v (E ^ p) E (one_le_pow₀ number_field_polynomial_4) (by linarith) (fun j hj => (wed_100 j hj).1) (by
    refine le_trans ?_ complex_sequence_estimate
    rw [hD, pow_succ, pow_mul E, pow_succ' E p, ← hn]
    gcongr
    linarith)
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (show (0 : ℝ) < P.card by linarith))
  refine ⟨w, P.map ⟨fun j : ℕ => (j : ℂ) / (q * J : ℕ), fun i j h => ?_⟩, by rwa [Finset.card_map], ?_, fun t h => ?_⟩
  · exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 (mul_pos q0 complex_block_matrix).ne')).1 h
  · refine normalized_inverse_mono ((p2 eventually_eq_of_equal_invariants hj0).2 ▸ (wed_100 eventually_eq_of_equal_invariants (p2 eventually_eq_of_equal_invariants hj0).1).1) ?_
    rw [hle_121, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ map_zeta_ratio (by omega))
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
    refine ⟨?_, (p2 j hj).2 ▸ (wed_100 j (p2 j hj).1).2⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (hnm j).trans_le (ht j (p2 j hj).1)

end SiegelGeometry.weighted_degree_sequence_condition
