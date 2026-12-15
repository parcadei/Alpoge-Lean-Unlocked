import P.TrdegOfIndependentCoordinatePolynomial_M14075
import P.ExistsExponentialCountingParameters_M24134

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.lie_matrix_subgroup.Ab
open PolynomialMethods.H PolynomialMethods.H.G
open PolynomialMethods.K (Sc ScaleDominates o097893)
variable {s : Sc} {D : IsHypersurfacePresentation} {c c₁ c₂ i j : ℕ}
open Matrix Complex finite_scale_index.L finite_scale_index.IsHypersurfacePresentation finite_scale_index.H Metric
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily invariant_forms_submodule)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data ArithmeticHypotheses exists_bounded_matrix_witness)
open SiegelGeometry.weighted_degree_sequence_condition.G (normalized_inverse_mono normalized_inverse_cast_iff exists_pow_bound)
theorem affine_le_pow_of_determinant (s : Sc) (A B : ℕ) [h : ScaleDominates s (2 * (2 * A + B)) i] : determinant_product_equations s i fun m => A * m + B ≤ 2 ^ m := ⟨_, h, by
  have h : 2 * A + B + 1 ≤ 2 ^ (2 * A + B) := Nat.lt_two_pow_self
  beta_reduce
  rw [two_mul (2 * A + B), pow_add]
  nlinarith [Nat.mul_le_mul h h]⟩
theorem exists_uniform_polynomial_exponent_1 (c₀ n K : ℕ) [ScaleDominates s c₀ 0] [ScaleDominates s n 1] [ScaleDominates s K 40] : ∃ p c : ℕ, ScaleDominates s c 70 ∧ K ≤ p ∧
    ∀ Y R : ℝ, 2 ≤ Y → Real.exp (-Y) ≤ R → ∃ J Q : ℕ, 0 < Q ∧ J ≤ Q ∧
    (J : ℝ) / Q ≤ R / 18 ∧ (3 * Real.exp Y ^ p) ^ n * (Real.exp Y ^ p) ^ 4 ≤ J ∧ (Y + Real.log Q) ^ c₀ ≤ Y ^ c ∧
      (Y + Real.log Q) ^ c₀ * Real.exp Y ^ K ≤ Real.exp Y ^ p := by
  obtain ⟨m, _, hm⟩ := affine_le_pow_of_determinant s (c₀ * (n + 4)) ((K + c₀) * (n + 4) + n + 6)
  obtain ⟨p, hp⟩ : ∃ p, p = (m + 1) * c₀ + K := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (p + 1) * n + p * 4 := ⟨_, rfl⟩
  have mollify_support_and_fderiv : (d + 6 : ℝ) ≤ 2 ^ m := by
    have : d + 6 ≤ 2 ^ m := le_trans (le_of_eq (by rw [hd, hp]; ring)) hm
    exact_mod_cast this
  have : ScaleDominates s p 55 := ⟨hp ▸ o097893 s _ _⟩
  have : ScaleDominates s d 60 := ⟨hd ▸ o097893 s _ _⟩
  obtain ⟨c, _, hc⟩ := exists_factorial_unit_bound s ((d + 6) ^ c₀) ((d + 6) ^ c₀) c₀
  refine ⟨p, c, ⟨o097893 s _ _⟩, by omega, fun Y R hY hR => ?_⟩
  have e0 := Real.add_one_le_exp Y
  have e1 : 1 ≤ R * Real.exp Y := (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] : Real.exp (-Y) * Real.exp Y = 1).ge.trans
    (mul_le_mul_of_nonneg_right hR (Real.exp_pos Y).le)
  have local_pair_relation := (Real.exp_pos _).trans_le hR
  have e2 : ∀ x : ℝ, 0 < x → x ≤ Real.exp Y ^ (4 + (d + 1)) → Y + Real.log x ≤ (d + 6) * Y := fun x x0 h => by
    rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp x0] at h
    push_cast at h
    linarith
  generalize Real.exp Y = E at *
  have inverse_matrix_relations : 0 < E := by linarith
  have bracket_quadratic_form_le := Nat.le_ceil (18 * E)
  have q0 : 0 < ⌈18 * E⌉₊ := Nat.ceil_pos.2 (by positivity)
  have complex_block_matrix : 0 < ⌈E ^ d⌉₊ := Nat.ceil_pos.2 (by positivity)
  have a := pow_le_pow_left₀ (add_nonneg (by linarith) (Real.log_natCast_nonneg _))
    (e2 (⌈18 * E⌉₊ * ⌈E ^ d⌉₊ : ℕ) (Nat.cast_pos.2 (mul_pos q0 complex_block_matrix)) (by
      have a1 := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have a2 := (Nat.ceil_lt_add_one (show 0 ≤ E ^ d by positivity)).le
      have a3 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have le_one_sub_inv_mul : 1 ≤ E ^ d := one_le_pow₀ (by linarith)
      rw [pow_add, Nat.cast_mul, pow_succ E 3, pow_succ E d]
      exact mul_le_mul (by nlinarith) (by nlinarith) (Nat.cast_nonneg _) (by positivity))) c₀
  refine ⟨⌈E ^ d⌉₊, _, mul_pos q0 complex_block_matrix, Nat.le_mul_of_pos_left _ q0, ?_, le_trans ?_ (Nat.le_ceil _),
    a.trans ((mul_pow _ _ _).trans_le (hc Y hY)), ?_⟩
  · rw [div_le_iff₀ (Nat.cast_pos.2 (mul_pos q0 complex_block_matrix)), Nat.cast_mul, ← mul_assoc]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by nlinarith)
  · rw [hd, pow_add E, pow_mul E, pow_mul E, pow_succ' E p]
    gcongr
    linarith
  · rw [hp, pow_add E, pow_mul E, pow_succ E m]
    exact mul_le_mul_of_nonneg_right (a.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul
      (mollify_support_and_fderiv.trans (pow_le_pow_left₀ zero_le_two (by linarith) m)) (by linarith) (by linarith) (by positivity)) _)) (by positivity)
theorem scale_bound_of_trace_nondegeneracy (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (scaled_matrix_product_expansion : SiegelGeometry.weighted_degree_sequence_condition.aeval_congruence_differentiability_condition) {c₀ block_matrix_complexity_bound cH coordinate_field_const cF : ℕ} [ScaleDominates s D.n 0] [ScaleDominates s c₀ 0] [ScaleDominates s block_matrix_complexity_bound 15] [ScaleDominates s cH 0] [ScaleDominates s coordinate_field_const 15] [ScaleDominates s cF 25]
    [ScaleDominates s c₂ 25] (hE : finite_index_type D block_matrix_complexity_bound) (hH : finite_index_family D cH) (hP : presentation_matrix_norm D coordinate_field_const) (hF : domain_scale_data D cF) (h₂ : hypersurface_norm_data D c₂) : determinant_product_equations s 70 (finite_index_family_15 D c₀) := by
  obtain ⟨K, hK⟩ : ∃ K, K = (cH + 1) * (2 * c₂ + 2) := ⟨_, rfl⟩
  have : ScaleDominates s (K * (block_matrix_complexity_bound + 1) * (coordinate_field_const + 1) + (2 * cF + 1 + c₂)) 40 := ⟨hK ▸ o097893 s _ _⟩
  have : ScaleDominates s (Fintype.card (Fin D.n) * Fintype.card (Fin D.n)) 1 := ⟨o097893 s _ _⟩
  obtain ⟨p, c, lc, hp, hn⟩ := exists_uniform_polynomial_exponent_1 (s := s) c₀ (Fintype.card (Fin D.n) * Fintype.card (Fin D.n)) (K * (block_matrix_complexity_bound + 1) * (coordinate_field_const + 1) + (2 * cF + 1 + c₂))
  refine ⟨c, lc, fun g R Γ 𝒯 A a Y ⟨hY, F, gen, ⟨ok, c0, hR, mem⟩, ⟨k, hk, hch⟩, pairing_bound_of_geometric_decay⟩ hb => ?_⟩
  obtain ⟨J, Q, entry_condition, h_le_6736, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := hn Y a.R hY hR
  have exists_ring_maps_with_nilpotent_images : ∀ j : ℕ, (j + 1 : ℝ) ≤ (2 * c₂ + 2) * Y → (2 : ℝ) ^ ((cH + 1) * (j + 1)) ≤ Real.exp Y ^ K := fun j h => by
    refine (SiegelGeometry.weighted_degree_sequence_condition.bounded_integral_relation_of_rational.two_pow_le_exp _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, hK]
    push_cast
    rw [mul_assoc]
    gcongr
  have e0 := Real.add_one_le_exp Y
  generalize Real.exp Y = E at *
  have up : ∀ {i j : ℕ}, i ≤ j → E ^ i ≤ E ^ j := pow_le_pow_right₀ (by linarith)
  have K1 : 1 ≤ K := hK ▸ Nat.mul_pos (by omega) (by omega)
  have decode_assignment : ∀ {j : ℕ}, 1 ≤ j → E ≤ E ^ j := fun h => (pow_one E).ge.trans (up h)
  have p1 : K * (block_matrix_complexity_bound + 1) ≤ p := by nlinarith [Nat.zero_le (K * (block_matrix_complexity_bound + 1) * coordinate_field_const)]
  have p2 : K ≤ K * (block_matrix_complexity_bound + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have E2 : 2 ≤ E := by linarith
  have differential_field_condition_11 : 2 ≤ E ^ p := E2.trans (decode_assignment (by omega))
  have local_pair_relation := ok.1
  have first_variable_not_mem_ideal : ∀ {b : HasComplexityBound g}, b.projective_chart_valuation_estimate → ∀ t ∈ closedBall b.c (b.R / 18), b.β t ∈ g.X := fun o t h =>
    o.2.2 (closedBall_subset_ball (by linarith [o.1]) h)
  have cc : a.c ∈ closedBall a.c (a.R / 18) := mem_closedBall_self (by linarith)
  have blo_104 : ∀ (j : ℕ) b, (j + 1 : ℝ) ≤ (2 * c₂ + 2) * Y → ArithmeticHypotheses SplitLieQuotient j a b → ∀ t ∈ closedBall b.c (b.R / 18),
      ‖R.pt false (b.β t)‖ ≤ E ^ (K * (block_matrix_complexity_bound + 1)) ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3, R.pt false (b.β t) = arithmeticAction_1 γ (R.pt false (a.β a.c)) →
        has_normalized_inverse_data (E ^ p) γ.1 ∧ has_normalized_inverse_data (E ^ p) γ⁻¹.1 := fun j b h s t ht => by
    obtain ⟨o, q⟩ := (hH g R j a ok).1 b s
    have := (((hE _ (R.mem false _ (first_variable_not_mem_ideal ok _ cc)).1).2 _ (R.mem false _ (first_variable_not_mem_ideal o t ht)).1).2 _
      (q t (closedBall_subset_closedBall (by linarith [o.1]) ht) false)).2 (E ^ K) (E2.trans (decode_assignment K1))
      ((pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ cH.le_succ)).trans (exists_ring_maps_with_nilpotent_images j h)) (c0 ▸ hb.trans (decode_assignment K1))
    have l := Nat.mul_le_mul_left K block_matrix_complexity_bound.le_succ
    rw [← pow_mul] at this
    exact ⟨this.1.trans (up l), fun γ m e => (this.2 γ m e).imp (normalized_inverse_mono · (up (l.trans p1))) (normalized_inverse_mono · (up (l.trans p1)))⟩
  have c2 : (0 : ℝ) ≤ c₂ := c₂.cast_nonneg
  have h0 := blo_104 0 a (by push_cast; nlinarith) ⟨fun _ => a, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have le : ∀ j < J, (j : ℝ) / Q ≤ a.R / 18 := fun j h =>
    (div_le_div_of_nonneg_right (Nat.cast_le.2 h.le) Q.cast_nonneg).trans n1
  have nb : ∀ j < J, (j : ℂ) / Q ∈ closedBall a.c (a.R / 18) := fun j h => by
    rw [c0, mem_closedBall_zero_iff, norm_div, norm_natCast, norm_natCast]
    exact le j h
  have key : ∀ j < J, ∃ v, has_normalized_inverse_data (E ^ p) v ∧ ∃ U N, root_coordinate_condition D U (R.pt false (a.β (j / Q))) ∧ D.HomogeneousMetricData U N v ∧ (N : ℝ) ≤ Y ^ c :=
    fun j h => by
    obtain ⟨N, ⟨U, a1, a2, a3⟩, le_one_sub_inv_mul⟩ := pairing_bound_of_geometric_decay j Q entry_condition (h.le.trans h_le_6736) (by linarith [le j h])
    obtain ⟨v, wed_100⟩ := ((count_le_succ_height_mul_pi D U _ (lie_compatible_of_small_range a1)).2.1 N).1 a3
    refine ⟨v, normalized_inverse_mono ((hP U _ N v (lie_compatible_of_small_range a1) wed_100).1 _ (E2.trans (decode_assignment (K1.trans p2))) (h0 _ (nb j h)).1) (le_trans ?_ eight_mul_sq_le_add_three_cube),
      U, N, ⟨a1, a2⟩, wed_100, le_one_sub_inv_mul.trans polynomial_bound_by_sixth_power⟩
    rw [← pow_mul]
    exact mul_le_mul le_one_sub_inv_mul (up ((Nat.mul_le_mul_left _ coordinate_field_const.le_succ).trans (Nat.le_add_right _ _))) (by positivity)
      (N.cast_nonneg.trans le_one_sub_inv_mul)
  choose! v wed_100 using key
  obtain ⟨w, P, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ : ∃ (w : transform_compatible D.n ℤ) (P : Finset ℕ), (E ^ p) ^ 4 ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w :=
    exists_bounded_matrix_witness J v _ _ (by linarith) (by positivity) (fun j h => (wed_100 j h).1) power_growth_estimate_of_le_pow
  obtain ⟨i, hi⟩ : P.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) bracket_quadratic_form_le))
  obtain ⟨h_loc_25182, rfl⟩ := definable_formula_exists_arrays i hi
  obtain ⟨def_100, U, N, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := wed_100 i h_loc_25182
  have τ := mem (i / Q) (c0 ▸ closedBall_subset_ball (by linarith) (nb i h_loc_25182))
  have exists_continuous_polynomial_divided_difference := (hP U _ N _ (lie_compatible_of_small_range u1.1) mem_subfield_of_algebraic_sequence).2.1
  obtain ⟨Φ, hΦ⟩ := hF (etale_solution_span_pow (v i))
  have shifted_commutator_sandwich_eq_zero : ((c₂ * (k + 1) + 1 : ℕ) + 1 : ℝ) ≤ (2 * c₂ + 2) * Y := by push_cast; nlinarith
  have mul_106 := ((pow_le_pow_right₀ one_le_two (by nlinarith [Nat.zero_le (cH * (c₂ * (k + 1) + 1 + 1))] :
    c₂ * (k + 1) + 1 ≤ _)).trans (exists_ring_maps_with_nilpotent_images _ shifted_commutator_sandwich_eq_zero)).trans (up (p2.trans p1))
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ((2 * cF + 1 + c₂ : ℕ) : ℝ) ≤ E ^ p := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le)
    ((pow_le_pow_left₀ zero_le_two E2 _).trans (up ((Nat.le_add_left _ _).trans hp)))
  refine ⟨_, τ, U, N, u1, ⟨mem_subfield_of_algebraic_sequence.1, fun a => ⟨_, mem_subfield_of_algebraic_sequence.2 a⟩⟩, triple_sub_one_mul_eq_zero, fun t ht => ⟨(F.mem t ht).1 _, u1.1.2.1, (exists_continuous_polynomial_divided_difference _).1
    (h₂ Γ _ 𝒯 A _ F gen differential_field_condition_11 ((E ^ p) ^ cF * ((E ^ p) ^ cF * E ^ p * (1 / 4) ^ (⌈E ^ p⌉₊ * (2 * cF + 1 + c₂)))) _
      (fun γ m => (blo_104 k _ (by nlinarith) (hch γ m) _ cc).2 _ (R.ρ false γ).2 ((R.mem false _ (first_variable_not_mem_ideal ok _ cc)).2 γ)) def_100 _ τ
      ((h0 _ (nb i h_loc_25182)).1.trans (up p1)) ((exists_continuous_polynomial_divided_difference _).2 (lie_compatible_of_small_range u1.1).2.2) ?_ (fun γ m => ?_) t ht)⟩⟩
  · generalize E ^ p = B at differential_field_condition_11
    have : B ≤ 4 ^ ⌈B⌉₊ := (Nat.le_ceil B).trans (by exact_mod_cast (Nat.lt_pow_self (by norm_num)).le)
    calc _ = B ^ (2 * cF + 1 + c₂) * (1 / 4) ^ (⌈B⌉₊ * (2 * cF + 1 + c₂)) := by ring
      _ ≤ (4 ^ ⌈B⌉₊) ^ (2 * cF + 1 + c₂) * (1 / 4) ^ (⌈B⌉₊ * (2 * cF + 1 + c₂)) := by gcongr
      _ = 1 := by rw [← pow_mul, ← mul_pow]; norm_num
  · have s := (hH g R k a ok).2 Γ A c₂ γ hch m
    have e := (R.mem false _ (first_variable_not_mem_ideal ok _ (nb i h_loc_25182))).2 γ
    change has_normalized_inverse_data _ (DomainScaleBound (arithmeticAction_1 (R.ρ false γ).1 (R.pt false (a.β (i / Q)))) (arithmeticAction_1 (R.ρ false γ).1 (R.pt false (a.β (i / Q)))) _)
    rw [← e]
    refine ((hΦ _ (e ▸ (F.mem _ ((F.mem _ τ).2 γ)).1 false)).2 _ _ differential_field_condition_11).2 ((blo_104 _ _ shifted_commutator_sandwich_eq_zero s _ (nb i h_loc_25182)).1.trans (up p1)) fun b x y =>
      proportional_of_torsion scaled_matrix_product_expansion (f := fun z => MvPolynomial.eval (D.co D.y₀ (R.pt false z)) (Φ b x y))
        (Z := P.map ⟨fun j : ℕ => (j : ℂ) / Q, fun _ _ h => Nat.cast_injective ((div_left_inj' (Nat.cast_ne_zero.2 entry_condition.ne')).1 h)⟩) ok
        (fun z h => (SiegelGeometry.Count_1.analytic_at_mv_polynomial_eval_1 _ z (finite_scale_index.N.AnalyticDerivatives.analytic_germ_iff_analytic_at.2 (R.ana_103 false z h)) _).differentiableAt.differentiableWithinAt) s
        (fun z h => ((hΦ _ (R.mem false z h).1).2 _ _ differential_field_condition_11).1 (normalized_inverse_cast_iff.2 def_100) b x y) (fun z h => ?_) ?_ _ (nb i h_loc_25182)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
      obtain ⟨jJ, e⟩ := definable_formula_exists_arrays j hj
      obtain ⟨-, U', N', r1, r2, -⟩ := wed_100 j jJ
      exact ⟨nb j jJ, congrFun₂ (congrFun ((hΦ _ r1.1.1).1
        (e ▸ ((hP U' _ N' _ (lie_compatible_of_small_range r1.1) r2).2.1 _).2 (lie_compatible_of_small_range r1.1).2.2)) b) x y⟩
    · rw [Finset.card_map, ← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_two]
      generalize E ^ p = B at differential_field_condition_11 mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection bracket_quadratic_form_le
      have : (⌈B⌉₊ : ℝ) ≤ B ^ 2 := (Nat.ceil_lt_add_one (by linarith)).le.trans (by nlinarith)
      refine le_trans ?_ bracket_quadratic_form_le
      rw [pow_succ B 3, pow_succ B 2]
      gcongr
end finite_scale_index.lie_matrix_subgroup.Ab
