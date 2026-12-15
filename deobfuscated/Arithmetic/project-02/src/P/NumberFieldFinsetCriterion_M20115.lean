import P.DegreeBudgetBounds_M44289
import P.PairingSingletonEqIntegral_M11882

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100
open NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

set_option maxHeartbeats 800000 in
theorem number_field_finset_criterion : core_existence_condition_1 := by
  intro field_condition_of_adjoint_spectrum house move homogeneous_elimination_bound metric gram finish order swap full aux finite_family_condition_1 A n L hN 𝒜 σ _ _ _ _ z w o α γ Y D c log_terms_le_fractional_powers step
    mat_109 Y₁ hY lift Z finite_index_condition_3
  obtain ⟨y, ⟨fin, scaled_pair_sum, hD⟩, rep⟩ := lift Z finite_index_condition_3
  obtain ⟨K, k, un⟩ : ∃ K k, local_factor_prime_condition.RankLevelSizeBounds L K k := ⟨_, _, local_factor_prime_condition.deg_101 hN⟩
  obtain ⟨weierstrass_invariants_and_torsion_mem, auxiliary_matrix_minor, h_loc_22736, errs, a, fact, coordinate_local_weight, h_arg_516⟩ := prime_distribution_condition_7.deg_101 hN
  have M := field_condition_of_adjoint_spectrum L.S
  have ne : α ≠ γ := fun e => by rw [e] at step; omega
  have order' : ∀ β, (o ∘ Equiv.swap α γ) β ≤ n := fun β => log_terms_le_fractional_powers.order _
  have sum' : ∑ β, (o ∘ Equiv.swap α γ) β = ∑ β, o β := Equiv.sum_comp (Equiv.swap α γ) o
  obtain ⟨sq, -, -, prods, -⟩ := order L.S o log_terms_le_fractional_powers.order
  obtain ⟨sq', weights, -⟩ := order L.S _ order'
  obtain ⟨h0, h_arg_4763, hT, below, -, -, -, multivariate_polynomial_condition_29⟩ := un.height
  obtain ⟨-, -, h_loc_15608, space⟩ := un.prime_density_constant
  obtain ⟨-, -, ex, x1, h_le_8477⟩ := un.range
  have h_loc_21582 := hN.hundred_le_u_of_scale_separation.1
  have h_loc_11205 : (c : ℝ) + 5 ≤ L.U := by exact_mod_cast (show c + 5 ≤ L.U by have := log_terms_le_fractional_powers.lie_102; omega)
  have logarithmic_error_bound : ∑ β, o β ≤ L.U := le_of_add_le_left log_terms_le_fractional_powers.sum
  have h_loc_13072 : ((∑ β, o β : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 logarithmic_error_bound
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left log_terms_le_fractional_powers.card
  have h_loc_21154 := hN.analytic_component_size.1
  have h_loc_22067 := un.polynomial_and_ideal_conditions.1
  have mu_ne_zero : 0 ≤ L.μ₁ := by linarith
  have com_109 := L.S.parameter_nonneg_4
  have h_le_8372 : c * L.ε + 5 * L.ε ≤ L.U * L.ε := (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h_loc_11205 (by linarith))
  have period_growth : c * L.μ₁ + 5 * L.μ₁ ≤ L.U * L.μ₁ := (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h_loc_11205 mu_ne_zero)
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have pro_100 : ∀ p, L.π ≤ p → L.S.Inv_100 Z p := fun p hp P hP => ((homogeneous_elimination_bound Z _ L.x finite_index_condition_3).1 L.S log_terms_le_fractional_powers.exi_138 P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.analytic_component_size).trans hp)⟩
  have etale_solution_of_valuation_le : ∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) < ∑ β, o β :=
    Finset.sum_lt_sum (fun β _ => min_le_left _ _) ⟨α, Finset.mem_univ α, by simp only [Function.comp, Equiv.swap_apply_left]; omega⟩
  have cubed_scale_parameters : g_of_lefschetz_and_symmetric_operators L.S (relation_of_nonmembership (o ∘ Equiv.swap α γ)) 0 = g_of_lefschetz_and_symmetric_operators L.S (relation_of_nonmembership o) 0 :=
    (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1 (sq'.trans (sum' ▸ sq.symm))
  obtain ⟨small, h_arg_14340, -⟩ := un.norm (g_of_lefschetz_and_symmetric_operators L.S (relation_of_nonmembership o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left com_109 (by exact_mod_cast Nat.one_le_of_lt etale_solution_of_valuation_le)) (sq ▸ mul_le_mul_of_nonneg_right h_loc_13072 com_109)
  have obj : A.ProbabilityAction L.ρ L.top y := ⟨fin, scaled_pair_sum, hD.trans (below D c log_terms_le_fractional_powers.ht (by linarith))⟩
  have adjoint_relation_of_local_coordinates := h0.trans hT
  have K0 : 0 < L.U ^ 13 := pow_pos (by omega) 13
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast K0
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 K0.ne'
  have split : (L.U : ℝ) ^ 45 * L.top = (L.U ^ 13 : ℕ) * ((L.U : ℝ) ^ 32 * L.top) := by push_cast; ring
  have low : ∀ {x : A.M.F}, A.ProbabilityAction L.ρ ((L.U : ℝ) ^ 32 * L.top) x → L.S.wit_100 x := fun h =>
    ⟨h.1, h.2.1.mono ((Nat.le_mul_of_pos_left _ K0).trans weierstrass_invariants_and_torsion_mem),
      h.2.2.trans (((le_mul_of_one_le_left (by linarith) K1).trans_eq split.symm).trans auxiliary_matrix_minor)⟩
  have sta_101 : uniform_polynomial_criterion (permute_configuration 1 (cont_diff_at_complex_linear_apply id Z)) Z L.π :=
    le_trans (show thi_100 (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [PrimeLocalAnalysis.thi_100]) h_loc_21154.le
  have gram_form_eq_sum : weight_map_compatible id w w := ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, bound_of_prescribed_local_factors⟩ := mat_109 Z finite_index_condition_3
  have quot : ∀ v : Fin (L.U ^ 13), ∃ t : ℤ, ((L.U ^ 13).factorial : ℤ) = -(((v : ℕ) : ℤ) + 1) * t := fun v =>
    neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v) v.2)
  choose t ht using quot
  have trdeg_le_of_adjoin_range_eq_top : ∀ v, |(t v : ℝ)| ≤ (L.U ^ 13).factorial := fun v => by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast Nat.factorial_pos _) ((abs_dvd _ _).2 (Dvd.intro_left _ (ht v).symm))
  have has_100 : ∀ Q : ℕ, 0 < Q → ((L.U ^ 13).factorial : ℝ) * Q ≤ Real.exp Y →
      ∃ C : A.FixedPairDecomposition (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g (t v * Q) • y,
        A.ProbabilityAction (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.exi_113 0) ∧ L.S.PeriodicSubmodule Z w (((L.U ^ 13 : ℕ) : ℝ≥0) •
          relation_of_nonmembership (o ∘ Equiv.swap α γ)) (C.exi_113 0) (((L.U ^ 13 : ℕ) : ℝ≥0) * (c * L.ε + L.ε / 2)) (90 * L.π)
          (c * L.μ₁ + L.μ₁) := fun Q entry_condition hQ => by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (L.U ^ 13).factorial * Q := ⟨_, rfl⟩
    have unit := M.mono (M.unit (m : A.Pol_101) (2 * L.J) (by rw [hm]; exact_mod_cast (mul_pos (Nat.factorial_pos _) entry_condition).ne')
      ((house _ 0).2.1.trans ((house (0 : A.Pol_101) 0).2.2.2.2.2.2.1 m _ (by linarith) (by
        rw [hm, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (by positivity)]
        exact hQ.trans (Real.exp_le_exp.2 hY))))) le_rfl
      (q' := fun P => IsUnit (m : witt_vector_ring P.1) ∧ ∀ β, IsUnit (P.2 (Function.update (1 : σ → A.Pol_101) γ m β))) fun P _ h =>
        ⟨map_intCast P.2 m ▸ h, fun β => by
          rcases eq_or_ne β γ with rfl | hβ
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hβ, Pi.one_apply, map_one]
            exact isUnit_one⟩
    obtain ⟨C, hC⟩ := full L hN Z (scale_family (Function.update 1 γ m) w) _ (fun _ : Unit => γ) (fun _ => α) y
      (fun v => g (t v * Q)) c _ order' (sum' ▸ logarithmic_error_bound) ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ => by
        simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega⟩ obj
      (M.mono (M.and rep unit) le_rfl fun P hP ⟨h, u₁, finite_index_system_data⟩ =>
        ⟨(((swap L.S P Z w o y _ _ hP log_terms_le_fractional_powers.order).1 _ finite_index_system_data).2 h).1, fun v => by
          obtain ⟨φ, o₁, o₂⟩ := bound_of_prescribed_local_factors (t v * Q) (by
            rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
            exact (mul_le_mul_of_nonneg_right (trdeg_le_of_adjoin_range_eq_top v) (Nat.cast_nonneg _)).trans hQ)
          have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t v * Q)) _ finite_index_condition_3.1 o₁ o₂
          exact (swap L.S P Z w o _ _ _ hP log_terms_le_fractional_powers.order).2 α γ _ _ m ne (by omega) (by rw [hm, ht v]; ring) u₁
            ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩⟩)
    obtain ⟨har_104, har_100⟩ := hC 0 (by simpa using (house (0 : A.Pol_101) 0).2.2.2.2.2.2.1 0 (2 * L.J) (by linarith) (by
      simpa using (Real.exp_pos _).le)) fun v _ h => by
        have : (0 : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
        omega
    rw [show ∀ w' : σ → 𝒜 → A.Pol_101, weighted_incidence_operator (fun _ : Unit => γ) (fun _ => α) (fun _ => (0 : A.Pol_101)) w' = w' from
      fun w' => by funext β l; simp [weighted_incidence_operator]] at har_100
    refine ⟨C, har_104, M.mono (M.and har_100 unit) (by linarith) fun P hP ⟨h, _, finite_index_system_data⟩ => ?_⟩
    have h₁ := (move L.S P Z _ _ _ _ _ hP h).smul ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹
    rw [inv_smul_smul₀ Kne] at h₁
    have h₂ := (move L.S P Z _ _ _ _ _ hP (((swap L.S P Z w _ _ _ _ hP order').1 _ finite_index_system_data).1 h₁)).smul (L.U ^ 13 : ℕ)
    rw [← mul_smul, ← mul_assoc, ← NNReal.coe_mul, mul_inv_cancel₀ Kne, one_smul, NNReal.coe_one, one_mul] at h₂
    exact ⟨h₂.1, fun E hE => (h₂.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; rfl)⟩
  have galois_measure_condition_3 : ∀ {b : ℝ}, 0 ≤ b → b ≤ Real.exp L.x → ((L.U ^ 13).factorial : ℝ) * b ≤ Real.exp Y := fun exi_122 hb =>
    (mul_le_mul fact hb exi_122 (Real.exp_pos _).le).trans (by rw [← Real.exp_add, Real.exp_le_exp]; linarith)
  obtain ⟨C₀, h_arg_6765, left_representation⟩ := has_100 1 one_pos (galois_measure_condition_3 (Nat.cast_nonneg _) (by simpa using zero_le_one.trans x1))
  obtain ⟨y', obj', sum_coeff_smul_monomial_eq_aeval⟩ := finish L hN Z Z id _ _ _ _ 1 _ ((L.U : ℝ) ^ 32 * L.top) _ _ (pos_iff_ne_zero.2 Kne) h_arg_6765.1
    (h_arg_6765.2.2.trans_eq (by rw [split, NNReal.coe_natCast])) left_representation (pro_100 _ le_rfl) finite_index_condition_3.1 sta_101 gram_form_eq_sum card
    (weights.trans (sum' ▸ h_loc_13072))
  have h_loc_11668 : L.S.wit_100 y := low ⟨fin, scaled_pair_sum, obj.2.2.trans (by linarith)⟩
  obtain ⟨-, prod, ny, -⟩ := metric L.S Z _ _ _ y y' _ _ _ _ _ (pro_100 _ (by linarith)) h_loc_11668 (low obj') rep sum_coeff_smul_monomial_eq_aeval (by linarith)
  have h_loc_12123 := (metric L.S Z _ _ _ y' y' _ _ _ _ _ (pro_100 _ (by linarith)) (low obj') (low obj') sum_coeff_smul_monomial_eq_aeval sum_coeff_smul_monomial_eq_aeval (by linarith)).2.2.1
  rw [prods _ order', cubed_scale_parameters, abs_le] at prod
  rw [cubed_scale_parameters, abs_le] at h_loc_12123
  rw [abs_le] at ny
  obtain ⟨q, h_arg_12942, qx, -, twist⟩ := aux L hN Z z w o (fun _ : Unit => α) (fun _ => γ) y y' g t 1 Y c finite_index_condition_3
    ⟨log_terms_le_fractional_powers.card, log_terms_le_fractional_powers.exi_138, log_terms_le_fractional_powers.order, log_terms_le_fractional_powers.sum, le_trans (by simp) log_terms_le_fractional_powers.ht, le_of_add_le_right log_terms_le_fractional_powers.lie_102⟩
    (by have := log_terms_le_fractional_powers.lie_102; omega) ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ => Nat.eq_sub_of_add_eq step⟩ obj rep
    bound_of_prescribed_local_factors hY
    (Fintype.card_fin _).le (fun v => ⟨Dvd.intro_left _ (ht v).symm,
      (mul_le_mul_of_nonneg_right (trdeg_le_of_adjoin_range_eq_top v) (by positivity)).trans (galois_measure_condition_3 (by positivity) ex)⟩) obj' (by linarith [h_loc_12123.2])
    one_ne_zero (by simpa using (house (0 : A.Pol_101) 0).2.2.2.2.2.2.1 1 (2 * L.J) (by linarith) (by
      simpa using zero_le_one.trans (x1.trans h_le_8477)))
  have bracket_quadratic_form_le : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have pair_eq_code_of_equality : (0 : ℝ) < (L.U ^ 13).factorial := by exact_mod_cast Nat.factorial_pos _
  have first : ((q : ℕ) : ℝ) ≤ Real.exp Y / (L.U ^ 13).factorial :=
    (le_div_iff₀' pair_eq_code_of_equality).2 (galois_measure_condition_3 (by linarith) ((Real.log_le_iff_le_exp (by linarith)).1 qx))
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (bracket_quadratic_form_le.le.trans first) bracket_quadratic_form_le
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by
    rw [e, zero_add, pow_one] at hi
    linarith
  rw [le_div_iff₀' pair_eq_code_of_equality] at lo
  have long : Y - (a + L.x) ≤ m * Real.log (q : ℕ) := by
    have := Real.log_le_log (by positivity) hi.le
    rw [Real.log_div (Real.exp_pos _).ne' pair_eq_code_of_equality.ne', Real.log_exp, Real.log_pow, Nat.cast_succ] at this
    linarith [(Real.log_le_iff_le_exp pair_eq_code_of_equality).2 fact]
  have minpoly_eq_of_monic_irreducible : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans lo).trans
      (Real.exp_le_exp.2 hY)
  have h_le_2086 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨coordinate_sum_and_unit_bound, mab_100⟩ := twist m m0
  obtain ⟨C, h_arg_2188, h_loc_1761⟩ := has_100 ((q : ℕ) ^ m) (pow_pos q.2.pos m) (by rwa [Nat.cast_pow])
  have law := hN.height_bound_of_log_estimate.1.local_exponent_sum_sub_correction C q 0 _ 0 ((m : ℝ≥0) • y) (fin.smul _) (scaled_pair_sum.smul m) (by omega) (fun v => by omega)
    (by rw [pow_zero]; exact isCoprime_one_right) (by
      have : NumberField.house (0 : A.F) = 0 := by simpa using house_intCast (K := A.F) 0
      simp [this])
  rw [show projective_interpolant C 0 ((q : ℕ) ^ 0) = C.exi_113 0 by rw [projective_interpolant, MaskedCoefficientBounds.FixedPairDecomposition.exi_113, pow_zero, Nat.cast_one], Nat.cast_zero, zero_mul,
    zero_mul, add_zero, add_assoc] at law
  have h_loc_20240 : L.S.wit_100 (((L.U ^ 13 : ℕ) : ℝ≥0) • y') := ⟨obj'.1.smul _, (obj'.2.1.smul _).mono weierstrass_invariants_and_torsion_mem, by
    rw [← A.height_scalar_action _ 0, A.density_shift_smul, NNReal.coe_natCast]
    exact ((mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _)).trans_eq split.symm).trans auxiliary_matrix_minor⟩
  have exists_uniform_weight_relation := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (pro_100 _ (by linarith)) ⟨h_arg_2188.1, h_arg_2188.2.1.mono weierstrass_invariants_and_torsion_mem, h_arg_2188.2.2.trans auxiliary_matrix_minor⟩
    h_loc_20240 h_loc_1761 (M.mono sum_coeff_smul_monomial_eq_aeval le_rfl fun P hP h => (move L.S P Z _ _ y' _ _ hP
      ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul _) (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at exists_uniform_weight_relation
  have ones : ∑ _v : Fin (L.U ^ 13), (1 : ℝ≥0) = (L.U ^ 13 : ℕ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have tr := hN.low.2.2.1
  have exists_full_root_presentation : ∀ a : configuration_permutation_subgroup, A.D (a • y) = A.D y := fun a => A.degree_invariant_of_weight_parity a fin
  have total := finite_family_condition_1 q y y' _ _ (fun v => g (t v * ((q : ℕ) ^ m : ℕ))) (fun _ => 1) m _ _ (5 * (L.U * L.ε)) 0 _
    (law.trans (add_le_add le_rfl errs)) rfl (fun v => by rw [one_smul, dist_self])
    (fun v => by rw [Nat.cast_pow]; exact mab_100 v ((mul_le_mul_of_nonneg_right (trdeg_le_of_adjoin_range_eq_top v) (by positivity)).trans lo)) (by
      rw [ones, NNReal.coe_natCast]
      linarith [mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (zero_le_one.trans K1)]) coordinate_sum_and_unit_bound
  rw [ones, NNReal.coe_natCast, mul_zero, zero_mul, add_zero, Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => exists_full_root_presentation _, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul] at total
  have bracket : matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - isi_100 y.exists_maximal_ideal_of_valuation ^ 2 + 2 * (5 * (L.U * L.ε)) * isi_100 y.exists_maximal_ideal_of_valuation ≤
      -L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U / 10 := by
    have drop := mul_le_mul_of_nonneg_right (show ((∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) : ℕ) : ℝ) + 1 ≤ (∑ β, o β : ℕ) by
      exact_mod_cast etale_solution_of_valuation_le) com_109
    rw [← sq] at drop
    generalize g_of_lefschetz_and_symmetric_operators L.S (relation_of_nonmembership o) 0 = r at drop small h_arg_14340 ny prod
    have e1 : 1 ≤ L.U * L.ε := by linarith
    have b₁ := mul_le_mul_of_nonneg_right (show c * L.ε ≤ L.U * L.ε by linarith) (show 0 ≤ r by linarith)
    have b₂ := mul_le_mul (show c * L.ε + L.ε / 2 + L.ε / 2 ≤ L.U * L.ε by linarith)
      (show r + 2 * (c * L.ε) ≤ 2 * r by linarith) (by linarith) (by linarith)
    have b₃ := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith) (show _ ≤ isi_100 y.exists_maximal_ideal_of_valuation by linarith [ny.1]) 2
    have b₄ := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith) (zero_le_one.trans e1)
    have h_loc_19190 := mul_le_mul_of_nonneg_right (show isi_100 y.exists_maximal_ideal_of_valuation ≤ L.U * L.S.lam by linarith [ny.2]) (zero_le_one.trans e1)
    have b₆ := one_le_mul_of_one_le_of_one_le (show 1 ≤ (L.U : ℝ) * L.S.lam by linarith) e1
    have h_le_8812 : L.S.trdeg_of_independent_coordinate_polynomials ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) tr
    linarith [prod.2, un.small.1, sq_nonneg (L.U * L.ε), mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sq_nonneg (L.U * L.ε))]
  have height : A.D (C.exi_113 0) ≤
      ((L.U ^ 13 : ℕ) : ℝ≥0) * (L.S.κ * (D - Y) + (c + 1 : ℕ) * L.local_log_height + (c + 1 : ℕ) * L.h) := by
    have b₁ := mul_le_mul_of_nonneg_left bracket h_le_2086
    have b₂ := mul_le_mul_of_nonneg_right minpoly_eq_of_monic_irreducible (show 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U by positivity)
    have b₃ := mul_le_mul_of_nonneg_left long com_109
    have e : L.local_log_height = L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by rw [ArithmeticScaleData.local_log_height]; ring
    rw [mul_left_comm, ← mul_add, ← mul_add] at total
    rw [NNReal.coe_natCast, Nat.cast_succ]
    exact total.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  obtain ⟨x, h_arg_2382, h_arg_7668⟩ := finish L hN Z Z id _ _ _ _ 1 _ _ _ _ (pos_iff_ne_zero.2 Kne) h_arg_2188.1 height h_loc_1761 (pro_100 _ le_rfl) finite_index_condition_3.1
    sta_101 gram_form_eq_sum card (weights.trans (sum' ▸ h_loc_13072))
  refine ⟨x, h_arg_2382, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at h_arg_7668

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
