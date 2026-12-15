import P.PairedRepresentationBounds_M00384
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)

theorem exists_bounded_nat_eval_ne_zero {d : Type} [Fintype d] (D : MvPolynomial d ℂ) (hD : D ≠ 0) :
    ∃ o : d → ℕ, (∀ i, o i ≤ D.totalDegree) ∧ eval (fun i => (o i : ℂ)) D ≠ 0 := by
  classical
  by_contra hc
  refine hD (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset D
    (fun _ => (Finset.range (D.totalDegree + 1)).image (Nat.cast : ℕ → ℂ)) (fun i => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree D i)
  · choose o ho e using fun i => Finset.mem_image.1 (hx i)
    by_contra h0
    exact hc ⟨o, fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (ho i)), by rwa [funext e]⟩

theorem auxiliary_power_bounds_1 (X Z : ℝ) (hX : 2 ≤ X) (int_109 : Z = X ^ 3 + X + 8) :
    2 * X + 3 ≤ Z ∧ 2 * Z + 1 ≤ X ^ 14 ∧ X * (2 * Z + 2) + 3 ≤ X ^ 9 ∧ 2 * (X + 1) ^ 2 ≤ X ^ 5 ∧ X ^ 9 ≤ X ^ 14 := by
  have d : ∀ n : ℕ, 2 * X ^ n ≤ X ^ (n + 1) := fun n => by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_right hX (by positivity)
  have d1 := d 1; have d2 := d 2; have d3 := d 3; have analytic_complexity_bound := d 4; have valuation_bound_of_zero_free_polydisc := d 5; have derivation_six_eq_zero := d 6
  have h_loc_23559 := d 7; have h_loc_15802 := d 8
  have e : X ^ 9 ≤ X ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
  norm_num at d1 d2 d3 analytic_complexity_bound valuation_bound_of_zero_free_polydisc derivation_six_eq_zero h_loc_23559 h_loc_15802
  have h7 : 2 * Z + 2 ≤ X ^ 7 := by linarith
  have h_loc_9582 : X * (2 * Z + 2) ≤ X ^ 8 := by
    rw [pow_succ' X 7]; exact mul_le_mul_of_nonneg_left h7 (by linarith)
  refine ⟨by linarith, by linarith, by linarith, ?_, e⟩
  rw [add_sq]
  linarith

theorem bounded_pow : analytic_regularity_condition_3 := by
  classical
  intro scaled_ball_mean_le_integral sep res exists_small_nonvanishing_neighborhood
  refine ⟨14, fun d _ h X hX hS h0 hz => ?_⟩
  obtain ⟨a, ε, hε, ha, eva_108⟩ := exists_small_nonvanishing_neighborhood d h X hX hS h0
  obtain ⟨Z, int_109⟩ : ∃ Z, Z = X ^ 3 + X + 8 := ⟨_, rfl⟩
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := auxiliary_power_bounds_1 X Z hX int_109
  obtain ⟨q, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ : ∃ q : ℕ, Real.exp (X ^ 3 + 7) ≤ q ∧ (q : ℝ) ≤ Real.exp (X ^ 3 + 8) := by
    refine ⟨⌈Real.exp (X ^ 3 + 7)⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans ?_⟩
    have h1 : 1 ≤ Real.exp (X ^ 3 + 7) := Real.one_le_exp (by positivity)
    rw [show X ^ 3 + 8 = X ^ 3 + 7 + 1 by ring, Real.exp_add _ 1]
    nlinarith [Real.add_one_le_exp 1]
  have tan_101 : (0 : ℝ) < q := (Real.exp_pos _).trans_le tangent_size_one_of_height_axioms
  have module_condition_of_extension : 0 < q := by exact_mod_cast tan_101
  have h_loc_1915 : (q : ℂ) ≠ 0 := by exact_mod_cast module_condition_of_extension.ne'
  have h_loc_19606 : (q : ℝ) ≤ Real.exp Z := rat_norm_inv_two_le_one.trans (Real.exp_le_exp.2 (by linarith))
  have map_zeta_ratio : 1 ≤ Real.exp Z := Real.one_le_exp (by linarith)
  have hr : 0 < Real.exp (2 * Real.pi) / q := by positivity
  have h_mem_2089 : ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ u ∈ matrix_point_compatibility,
      eval (difference_eq_sum_self_pairings (Real.exp (2 * Real.pi) / q) y u) (complexify_polynomial_1 h) ≠ 0 := by
    intro y hy u hu
    refine eva_108 y hy _ (mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)) ?_
    have hu' : 0 < u.im := hu
    have e1 : ‖ex u‖ ≤ 1 := by
      unfold ex
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp
      positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine (mul_le_of_le_one_right hr.le e1).trans ?_
    rw [div_le_iff₀ tan_101]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left tangent_size_one_of_height_axioms (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [Real.pi_lt_d2])
  let A : Option d → ℤ := fun i => i.elim 1 fun j => a j * q
  have hb : difference_eq_sum_self_pairings (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I = fun i => (A i : ℂ) / q := by
    funext i
    rcases i with _ | i
    · change ((Real.exp (2 * Real.pi) / q : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * I) = ((1 : ℤ) : ℂ) / q
      rw [mul_assoc, I_mul_I]
      push_cast
      rw [div_mul_eq_mul_div, ← Complex.exp_add]
      simp
    · change (a i : ℂ) = ((a i * q : ℤ) : ℂ) / q
      push_cast
      rw [mul_div_cancel_right₀ _ h_loc_1915]
  have hA : ∀ i, |(A i : ℝ)| ≤ Real.exp Z := by
    rintro (_ | i)
    · simpa [A] using map_zeta_ratio
    · change |((a i * q : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_mul, abs_of_pos tan_101, int_109, show X ^ 3 + X + 8 = X + (X ^ 3 + 8) by ring, Real.exp_add]
      exact mul_le_mul ((ha i).trans (by linarith [Real.add_one_le_exp X])) rat_norm_inv_two_le_one tan_101.le (Real.exp_pos _).le
  have analytic_polynomial_condition_of_special_linear := h_mem_2089 _ (mem_ball_self hε) I (by simp [matrix_point_compatibility])
  obtain ⟨hfin, D, hD0, h_le_2598, hD⟩ := scaled_ball_mean_le_integral _ _ _ analytic_polynomial_condition_of_special_linear
  have exists_weighted_homogeneous_monic_relation : ((complexify_polynomial_1 h).totalDegree : ℝ) ≤ X :=
    le_trans (Nat.cast_le.2 (Finset.sup_mono (MvPolynomial.support_map_subset _ _))) hS.1
  obtain ⟨o, ho, h_le_8258⟩ := exists_bounded_nat_eval_ne_zero D hD0
  have h_loc_14404 : ∀ i, (o i : ℝ) ≤ Real.exp Z := by
    intro i
    have a1 : (o i : ℝ) ≤ 4 * (((complexify_polynomial_1 h).totalDegree : ℝ) + 1) ^ 2 := by exact_mod_cast (ho i).trans h_le_2598
    refine a1.trans (le_trans ?_ (Real.exp_le_exp.2 n1))
    rw [add_comm (2 * X), Real.exp_add, two_mul, Real.exp_add, ← sq]
    exact mul_le_mul (by linarith [Real.add_one_le_exp 3])
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp X]) 2) (by positivity) (by positivity)
  refine ⟨_, ε, _, fun i => (o i : ℂ), D, hr, hε, h_mem_2089, hD, h_le_8258, (hfin _).1, ?_,
    le_trans (Nat.cast_le.2 (hfin _).2) exists_weighted_homogeneous_monic_relation, ?_, fun m Q hQ hm => ?_⟩
  · refine Set.nonempty_of_ncard_ne_zero (lt_of_lt_of_le ?_ (hD _ h_le_8258 (Pi.single none 1))).ne'
    refine (Set.ncard_pos (hfin _).1).2 ⟨-difference_eq_sum_self_pairings (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I none, ?_⟩
    obtain ⟨h', rfl⟩ := hz
    simp [homogeneous_pullback_vanishing, complexify_polynomial_1]
  · obtain ⟨f, hf1, hf2, h_loc_17662⟩ := res _ h X Z q A (fun i => o i) hS module_condition_of_extension h_loc_19606 fun i => ⟨hA i, by simpa using h_loc_14404 i⟩
    simp only [Int.cast_natCast, ← hb] at h_loc_17662
    have eq_zero_of_rat_mul_integral : f ≠ 0 := by
      rintro rfl
      have := h_loc_17662 0
      rw [map_zero, zero_smul, add_zero] at this
      exact mul_ne_zero (pow_ne_zero _ h_loc_1915) analytic_polynomial_condition_of_special_linear this.symm
    have hs := sep (Polynomial.X * f) (f.natDegree + 1) _ (mul_ne_zero Polynomial.X_ne_zero eq_zero_of_rat_mul_integral)
      (Polynomial.natDegree_X_mul eq_zero_of_rat_mul_integral).le (fun i => by
        rcases i with _ | i
        · simpa using (Real.exp_pos (X * (2 * Z + 2))).le
        · rw [Polynomial.coeff_X_mul]; exact hf2 i)
    have hH : 1 ≤ Real.exp (X * (2 * Z + 2)) := Real.one_le_exp (by nlinarith)
    have h4 : 4 * Real.exp (X * (2 * Z + 2)) ≤ Real.exp (X ^ 9) := by
      refine le_trans ?_ (Real.exp_le_exp.2 polynomial_bound_by_sixth_power)
      rw [Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 3]) (Real.exp_pos _).le
    have h5 : (4 * Real.exp (X * (2 * Z + 2))) ^ (2 * (f.natDegree + 1) ^ 2) ≤ Real.exp (X ^ 14) := by
      refine (pow_le_pow_left₀ (by positivity) h4 _).trans ?_
      rw [← Real.exp_nat_mul, show X ^ 14 = X ^ 5 * X ^ 9 by ring]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_trans ?_ eight_mul_sq_le_add_three_cube) (by positivity))
      push_cast
      gcongr
    have abv_100 : ∀ α β : ℂ, Polynomial.aeval α (Polynomial.X * f) = 0 → Polynomial.aeval β (Polynomial.X * f) = 0 →
        α ≠ β → Real.exp (-X ^ 14) ≤ ‖α - β‖ := by
      intro α β h1 h2 h3
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      exact ((hs α h1).2 β h2 h3).trans (mul_le_mul_of_nonneg_left h5 (norm_nonneg _))
    have h7 : ∀ p ∈ homogeneous_pullback_vanishing (complexify_polynomial_1 h) (difference_eq_sum_self_pairings (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I) (fun i => (o i : ℂ)),
        Polynomial.aeval p (Polynomial.X * f) = 0 := by
      intro p hp
      rw [map_mul, h_loc_17662, show eval _ (complexify_polynomial_1 h) = 0 from hp, mul_zero, mul_zero]
    refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)), fun p hp => ⟨?_, ?_⟩,
      fun p hp p' hp' => abv_100 p p' (h7 p hp) (h7 p' hp')⟩
    · have := abv_100 p 0 (h7 p hp) (by simp) (by
        rintro rfl
        exact analytic_polynomial_condition_of_special_linear (by simpa [homogeneous_pullback_vanishing] using hp))
      rwa [sub_zero] at this
    · rw [Real.exp_neg, one_div, inv_inv]
      exact (hs p (h7 p hp)).1.trans (le_trans (by linarith) (h4.trans (Real.exp_le_exp.2 mixed_sum_le_cube)))
  · have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast hQ
    have h_loc_15488 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    have h_loc_17958 : (m : ℝ) ≤ Q := by exact_mod_cast hm
    have h2 : Real.exp Z * Real.exp   Z * 2 ≤ Real.exp (X ^ 14) := by
      refine le_trans ?_ (Real.exp_le_exp.2 power_growth_estimate_of_le_pow)
      rw [Real.exp_add, two_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (by positivity)
    have h3 : Real.exp Z ≤ Real.exp   Z * Real.exp Z := le_mul_of_one_le_right (by positivity) map_zeta_ratio
    refine ⟨q * Q, fun i => A i *     Q + q * o i * m, by positivity, ?_, fun i => ⟨?_, ?_⟩⟩
    · rw [Real.exp_add, Real.exp_log  h_ne_zero_368]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_368.le
    · rw [Real.exp_add, Real.exp_log  h_ne_zero_368]
      push_cast
      refine (abs_add_le _ _).trans   ?_
      rw [abs_mul, abs_of_pos h_ne_zero_368, abs_of_nonneg (a := (q : ℝ) * o i * m) (by positivity)]
      have a1 := mul_le_mul_of_nonneg_right ((hA i).trans h3) h_ne_zero_368.le
      have a2 : (q : ℝ) * o i * m     ≤ Real.exp Z * Real.exp Z * Q :=
        mul_le_mul (mul_le_mul h_loc_19606 (h_loc_14404 i) (by positivity) (by positivity)) h_loc_17958 (by positivity) (by positivity)
      have a3 := mul_le_mul_of_nonneg_right h2 h_ne_zero_368.le
      linarith
    · rw [hb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp

end SiegelGeometry.weighted_degree_sequence_condition
