import P.ExistsThetaMemMulWithSmulIdentity_M04602
import P.PairingSingletonEqIntegral_M11882
import P.ModelLiftingPrinciples_M89658
import P.ResidueMeasureTheorem_M77512

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100
open NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

set_option maxHeartbeats 800000 in
theorem number_field_finset_criterion : core_existence_condition_1 := by
  intro field_condition_of_adjoint_spectrum house move homogeneous_elimination_bound metric gram finish order swap full aux finite_family_condition_1 A n L hN 𝒜 σ _ _ _ _ z
      w o α γ Y D c log_terms_le_fractional_powers step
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
  have h_le_8372 : c * L.ε + 5 * L.ε ≤ L.U * L.ε :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h_loc_11205 (by linarith))
  have period_growth : c * L.μ₁ + 5 * L.μ₁ ≤ L.U * L.μ₁ :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h_loc_11205 mu_ne_zero)
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have pro_100 : ∀ p, L.π ≤ p → L.S.Inv_100 Z p :=
      fun p hp P hP => ((homogeneous_elimination_bound Z _ L.x finite_index_condition_3).1 L.S log_terms_le_fractional_powers.exi_138 P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.analytic_component_size).trans hp)⟩
  have etale_solution_of_valuation_le : ∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) < ∑ β, o β :=
    Finset.sum_lt_sum (fun β _ => min_le_left _ _)
        ⟨α, Finset.mem_univ α, by simp only [Function.comp, Equiv.swap_apply_left]; omega⟩
  have cubed_scale_parameters : g_of_lefschetz_and_symmetric_operators L.S (relation_of_nonmembership (o ∘ Equiv.swap α γ)) 0 = g_of_lefschetz_and_symmetric_operators L.S (relation_of_nonmembership o) 0 :=
    (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1
        (sq'.trans (sum' ▸ sq.symm))
  obtain ⟨small, h_arg_14340, -⟩ := un.norm (g_of_lefschetz_and_symmetric_operators L.S (relation_of_nonmembership o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left com_109 (by exact_mod_cast Nat.one_le_of_lt etale_solution_of_valuation_le))
        (sq ▸ mul_le_mul_of_nonneg_right h_loc_13072 com_109)
  have obj : A.ProbabilityAction L.ρ L.top y := ⟨fin, scaled_pair_sum, hD.trans (below D c log_terms_le_fractional_powers.ht (by linarith))⟩
  have adjoint_relation_of_local_coordinates := h0.trans hT
  have K0 : 0 < L.U ^ 13 := pow_pos (by omega) 13
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast K0
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 K0.ne'
  have split : (L.U : ℝ) ^ 45 * L.top = (L.U ^ 13 : ℕ) * ((L.U : ℝ) ^ 32 * L.top) := by
    push_cast; ring
  have low : ∀ {x : A.M.F}, A.ProbabilityAction L.ρ ((L.U : ℝ) ^ 32 * L.top) x → L.S.wit_100 x := fun h =>
    ⟨h.1, h.2.1.mono ((Nat.le_mul_of_pos_left _ K0).trans weierstrass_invariants_and_torsion_mem),
      h.2.2.trans (((le_mul_of_one_le_left (by linarith) K1).trans_eq split.symm).trans auxiliary_matrix_minor)⟩
  have sta_101 : uniform_polynomial_criterion (permute_configuration 1 (cont_diff_at_complex_linear_apply id Z)) Z L.π :=
    le_trans (show thi_100 (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [PrimeLocalAnalysis.thi_100]) h_loc_21154.le
  have gram_form_eq_sum : weight_map_compatible id w w := ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, bound_of_prescribed_local_factors⟩ := mat_109 Z finite_index_condition_3
  have quot : ∀ v : Fin (L.U ^ 13), ∃ t : ℤ, ((L.U ^ 13).factorial : ℤ) =
      -(((v : ℕ) : ℤ) + 1) * t := fun v =>
    neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v) v.2)
  choose t ht using quot
  have trdeg_le_of_adjoin_range_eq_top : ∀ v, |(t v : ℝ)| ≤ (L.U ^ 13).factorial := fun v => by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast Nat.factorial_pos _)
        ((abs_dvd _ _).2 (Dvd.intro_left _ (ht v).symm))
  have has_100 : ∀ Q : ℕ, 0 < Q → ((L.U ^ 13).factorial : ℝ) * Q ≤ Real.exp Y →
      ∃ C : A.FixedPairDecomposition (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g (t v * Q) • y,
        A.ProbabilityAction (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.exi_113 0) ∧
            L.S.PeriodicSubmodule Z w (((L.U ^ 13 : ℕ) : ℝ≥0) •
          relation_of_nonmembership (o ∘ Equiv.swap α γ)) (C.exi_113 0) (((L.U ^ 13 : ℕ) : ℝ≥0) * (c * L.ε + L.ε / 2))
              (90 * L.π)
          (c * L.μ₁ + L.μ₁) := fun Q entry_condition hQ => by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (L.U ^ 13).factorial * Q := ⟨_, rfl⟩
    have unit := M.mono (M.unit (m : A.Pol_101) (2 * L.J)
        (by rw [hm]; exact_mod_cast (mul_pos (Nat.factorial_pos _) entry_condition).ne')
      ((house _ 0).2.1.trans ((house (0 : A.Pol_101) 0).2.2.2.2.2.2.1 m _ (by linarith) (by
        rw [hm, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (by positivity)]
        exact hQ.trans (Real.exp_le_exp.2 hY))))) le_rfl
      (q' := fun P => IsUnit (m : witt_vector_ring P.1) ∧ ∀ β,
          IsUnit (P.2 (Function.update (1 : σ → A.Pol_101) γ m β))) fun P _ h =>
        ⟨map_intCast P.2 m ▸ h, fun β => by
          rcases eq_or_ne β γ with rfl | hβ
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hβ, Pi.one_apply, map_one]
            exact isUnit_one⟩
    obtain ⟨C, hC⟩ := full L hN Z (scale_family (Function.update 1 γ m) w) _ (fun _ : Unit => γ)
        (fun _ => α) y
      (fun v => g (t v * Q)) c _ order' (sum' ▸ logarithmic_error_bound)
          ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ => by
        simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega⟩ obj
      (M.mono (M.and rep unit) le_rfl fun P hP ⟨h, u₁, finite_index_system_data⟩ =>
        ⟨(((swap L.S P Z w o y _ _ hP log_terms_le_fractional_powers.order).1 _ finite_index_system_data).2 h).1, fun v => by
          obtain ⟨φ, o₁, o₂⟩ := bound_of_prescribed_local_factors (t v * Q) (by
            rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
            exact (mul_le_mul_of_nonneg_right (trdeg_le_of_adjoin_range_eq_top v) (Nat.cast_nonneg _)).trans hQ)
          have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t v * Q)) _ finite_index_condition_3.1 o₁ o₂
          exact (swap L.S P Z w o _ _ _ hP log_terms_le_fractional_powers.order).2 α γ _ _ m ne (by omega)
              (by rw [hm, ht v]; ring) u₁
            ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩⟩)
    obtain ⟨har_104, har_100⟩ := hC 0 (by simpa using (house (0 : A.Pol_101) 0).2.2.2.2.2.2.1 0 (2 * L.J)
                                            (by linarith) (by
      simpa using (Real.exp_pos _).le)) fun v _ h => by
        have : (0 : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
        omega
    rw [show ∀ w' : σ → 𝒜 → A.Pol_101, weighted_incidence_operator (fun _ : Unit => γ) (fun _ => α)
        (fun _ => (0 : A.Pol_101)) w' = w' from
      fun w' => by funext β l; simp [weighted_incidence_operator]] at har_100
    refine ⟨C, har_104, M.mono (M.and har_100 unit) (by linarith) fun P hP ⟨h, _, finite_index_system_data⟩ => ?_⟩
    have h₁ := (move L.S P Z _ _ _ _ _ hP h).smul ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹
    rw [inv_smul_smul₀ Kne] at h₁
    have h₂ := (move L.S P Z _ _ _ _ _ hP (((swap L.S P Z w _ _ _ _ hP order').1 _ finite_index_system_data).1 h₁)).smul
        (L.U ^ 13 : ℕ)
    rw [← mul_smul, ← mul_assoc, ← NNReal.coe_mul, mul_inv_cancel₀ Kne, one_smul, NNReal.coe_one,
        one_mul] at h₂
    exact ⟨h₂.1, fun E hE => (h₂.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; rfl)⟩
  have galois_measure_condition_3 : ∀ {b : ℝ}, 0 ≤ b → b ≤ Real.exp L.x → ((L.U ^ 13).factorial : ℝ) * b ≤ Real.exp Y :=
      fun exi_122 hb =>
    (mul_le_mul fact hb exi_122 (Real.exp_pos _).le).trans
        (by rw [← Real.exp_add, Real.exp_le_exp]; linarith)
  obtain ⟨C₀, h_arg_6765, left_representation⟩ := has_100 1 one_pos
      (galois_measure_condition_3 (Nat.cast_nonneg _) (by simpa using zero_le_one.trans x1))
  obtain ⟨y', obj', sum_coeff_smul_monomial_eq_aeval⟩ := finish L hN Z Z id _ _ _ _ 1 _ ((L.U : ℝ) ^ 32 * L.top) _ _
      (pos_iff_ne_zero.2 Kne) h_arg_6765.1
    (h_arg_6765.2.2.trans_eq (by rw [split, NNReal.coe_natCast])) left_representation
        (pro_100 _ le_rfl) finite_index_condition_3.1 sta_101 gram_form_eq_sum card
    (weights.trans (sum' ▸ h_loc_13072))
  have h_loc_11668 : L.S.wit_100 y := low ⟨fin, scaled_pair_sum, obj.2.2.trans (by linarith)⟩
  obtain ⟨-, prod, ny, -⟩ := metric L.S Z _ _ _ y y' _ _ _ _ _ (pro_100 _ (by linarith)) h_loc_11668
      (low obj') rep sum_coeff_smul_monomial_eq_aeval (by linarith)
  have h_loc_12123 := (metric L.S Z _ _ _ y' y' _ _ _ _ _ (pro_100 _ (by linarith)) (low obj')
      (low obj') sum_coeff_smul_monomial_eq_aeval sum_coeff_smul_monomial_eq_aeval (by linarith)).2.2.1
  rw [prods _ order', cubed_scale_parameters, abs_le] at prod
  rw [cubed_scale_parameters, abs_le] at h_loc_12123
  rw [abs_le] at ny
  obtain ⟨q, h_arg_12942, qx, -, twist⟩ := aux L hN Z z w o (fun _ : Unit => α)
      (fun _ => γ) y y' g t 1 Y c finite_index_condition_3
    ⟨log_terms_le_fractional_powers.card, log_terms_le_fractional_powers.exi_138, log_terms_le_fractional_powers.order, log_terms_le_fractional_powers.sum, le_trans (by simp) log_terms_le_fractional_powers.ht,
        le_of_add_le_right log_terms_le_fractional_powers.lie_102⟩
    (by have := log_terms_le_fractional_powers.lie_102; omega) ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ =>
        Nat.eq_sub_of_add_eq step⟩ obj rep
    bound_of_prescribed_local_factors hY
    (Fintype.card_fin _).le (fun v => ⟨Dvd.intro_left _ (ht v).symm,
      (mul_le_mul_of_nonneg_right (trdeg_le_of_adjoin_range_eq_top v) (by positivity)).trans (galois_measure_condition_3 (by positivity) ex)⟩) obj'
          (by linarith [h_loc_12123.2])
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
    exact ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans
        lo).trans
      (Real.exp_le_exp.2 hY)
  have h_le_2086 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨coordinate_sum_and_unit_bound, mab_100⟩ := twist m m0
  obtain ⟨C, h_arg_2188, h_loc_1761⟩ := has_100 ((q : ℕ) ^ m) (pow_pos q.2.pos m) (by rwa [Nat.cast_pow])
  have law := hN.height_bound_of_log_estimate.1.local_exponent_sum_sub_correction C q 0 _ 0 ((m : ℝ≥0) • y) (fin.smul _) (scaled_pair_sum.smul m) (by omega)
      (fun v => by omega)
    (by rw [pow_zero]; exact isCoprime_one_right) (by
      have : NumberField.house (0 : A.F) = 0 := by simpa using house_intCast (K := A.F) 0
      simp [this])
  rw [show projective_interpolant C 0 ((q : ℕ) ^ 0) = C.exi_113
      0 by rw [projective_interpolant, MaskedCoefficientBounds.FixedPairDecomposition.exi_113, pow_zero, Nat.cast_one], Nat.cast_zero, zero_mul,
    zero_mul, add_zero, add_assoc] at law
  have h_loc_20240 : L.S.wit_100 (((L.U ^ 13 : ℕ) : ℝ≥0) • y') := ⟨obj'.1.smul _, (obj'.2.1.smul _).mono weierstrass_invariants_and_torsion_mem, by
    rw [← A.height_scalar_action _ 0, A.density_shift_smul, NNReal.coe_natCast]
    exact ((mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _)).trans_eq split.symm).trans auxiliary_matrix_minor⟩
  have exists_uniform_weight_relation := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (pro_100 _ (by linarith))
      ⟨h_arg_2188.1, h_arg_2188.2.1.mono weierstrass_invariants_and_torsion_mem, h_arg_2188.2.2.trans auxiliary_matrix_minor⟩
    h_loc_20240 h_loc_1761 (M.mono sum_coeff_smul_monomial_eq_aeval le_rfl fun P hP h => (move L.S P Z _ _ y' _ _ hP
      ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul _) (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at exists_uniform_weight_relation
  have ones : ∑ _v : Fin (L.U ^ 13), (1 : ℝ≥0) = (L.U ^ 13 : ℕ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have tr := hN.low.2.2.1
  have exists_full_root_presentation : ∀ a : configuration_permutation_subgroup, A.D (a • y) = A.D y := fun a => A.degree_invariant_of_weight_parity a fin
  have total := finite_family_condition_1 q y y' _ _ (fun v => g (t v * ((q : ℕ) ^ m : ℕ))) (fun _ => 1) m _ _
      (5 * (L.U * L.ε)) 0 _
    (law.trans (add_le_add le_rfl errs)) rfl (fun v => by rw [one_smul, dist_self])
    (fun v => by rw [Nat.cast_pow]; exact mab_100 v
                   ((mul_le_mul_of_nonneg_right (trdeg_le_of_adjoin_range_eq_top v) (by positivity)).trans lo)) (by
      rw [ones, NNReal.coe_natCast]
      linarith [mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (zero_le_one.trans K1)]) coordinate_sum_and_unit_bound
  rw [ones, NNReal.coe_natCast, mul_zero, zero_mul, add_zero,
      Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => exists_full_root_presentation _, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul] at total
  have bracket : matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - isi_100 y.exists_maximal_ideal_of_valuation ^ 2 + 2 *
      (5 * (L.U * L.ε)) * isi_100 y.exists_maximal_ideal_of_valuation ≤
      -L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U / 10 := by
    have drop := mul_le_mul_of_nonneg_right
        (show ((∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) : ℕ) : ℝ) + 1 ≤ (∑ β, o β : ℕ) by
      exact_mod_cast etale_solution_of_valuation_le) com_109
    rw [← sq] at drop
    generalize g_of_lefschetz_and_symmetric_operators L.S (relation_of_nonmembership o) 0 = r at drop small h_arg_14340 ny prod
    have e1 : 1 ≤ L.U * L.ε := by linarith
    have b₁ := mul_le_mul_of_nonneg_right (show c * L.ε ≤ L.U * L.ε by linarith)
        (show 0 ≤ r by linarith)
    have b₂ := mul_le_mul (show c * L.ε + L.ε / 2 + L.ε / 2 ≤ L.U * L.ε by linarith)
      (show r + 2 * (c * L.ε) ≤ 2 * r by linarith) (by linarith) (by linarith)
    have b₃ := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith)
        (show _ ≤ isi_100 y.exists_maximal_ideal_of_valuation by linarith [ny.1]) 2
    have b₄ := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith)
        (zero_le_one.trans e1)
    have h_loc_19190 := mul_le_mul_of_nonneg_right (show isi_100 y.exists_maximal_ideal_of_valuation ≤ L.U * L.S.lam by linarith [ny.2])
        (zero_le_one.trans e1)
    have b₆ := one_le_mul_of_one_le_of_one_le (show 1 ≤ (L.U : ℝ) * L.S.lam by linarith) e1
    have h_le_8812 : L.S.trdeg_of_independent_coordinate_polynomials ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) tr
    linarith [prod.2, un.small.1, sq_nonneg (L.U * L.ε),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sq_nonneg (L.U * L.ε))]
  have height : A.D (C.exi_113 0) ≤
      ((L.U ^ 13 : ℕ) : ℝ≥0) * (L.S.κ * (D - Y) + (c + 1 : ℕ) * L.local_log_height + (c + 1 : ℕ) * L.h) := by
    have b₁ := mul_le_mul_of_nonneg_left bracket h_le_2086
    have b₂ := mul_le_mul_of_nonneg_right minpoly_eq_of_monic_irreducible (show 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U by positivity)
    have b₃ := mul_le_mul_of_nonneg_left long com_109
    have e : L.local_log_height = L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by rw [ArithmeticScaleData.local_log_height]; ring
    rw [mul_left_comm, ← mul_add, ← mul_add] at total
    rw [NNReal.coe_natCast, Nat.cast_succ]
    exact total.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  obtain ⟨x, h_arg_2382, h_arg_7668⟩ := finish L hN Z Z id _ _ _ _ 1 _ _ _ _
      (pos_iff_ne_zero.2 Kne) h_arg_2188.1 height h_loc_1761 (pro_100 _ le_rfl) finite_index_condition_3.1
    sta_101 gram_form_eq_sum card (weights.trans (sum' ▸ h_loc_13072))
  refine ⟨x, h_arg_2382, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at h_arg_7668

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

variable {A : MaskedCoefficientBounds} {n : ℕ}

private theorem scale_separation_lower_bound {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) : 101 ≤ L.J := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.hundred_le_u_of_scale_separation.1
  have hx : (100 : ℝ) ≤ L.x := hU.trans hL.size.2.2.2
  have hH : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have ten_101 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have := mul_le_mul ten_101 (le_refl (L.H + L.x)) (by linarith) (by linarith)
  linarith [hL.size.1]

private theorem height_nonneg_of_separation {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) : 0 ≤ L.h := by
  have := scale_separation_lower_bound hL
  unfold ArithmeticScaleData.h
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

private theorem local_log_height_eq_sum {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) : L.local_log_height = (L.U : ℝ) ^ 2 * L.h := by
  have hU : (0 : ℝ) < L.U := by exact_mod_cast (by have := hL.hundred_le_u_of_scale_separation.1; omega : 0 < L.U)
  unfold ArithmeticScaleData.local_log_height ArithmeticScaleData.h
  field_simp

private theorem weighted_log_sum_nonneg {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) : 0 ≤ L.local_log_height := by
  rw [local_log_height_eq_sum hL]
  exact mul_nonneg (by positivity) (height_nonneg_of_separation hL)

private theorem epsilon_nonneg_1 (L : ArithmeticScaleData A n) : 0 ≤ L.ε := by
  unfold ArithmeticScaleData.ε
  positivity

private theorem first_scale_nonneg {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.prime_density_constant.2.2.1

private theorem twice_step_le_scale {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) : 2 * L.J ≤ L.μ₁ := by
  have blo_104 := scale_separation_lower_bound hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.hundred_le_u_of_scale_separation.1
  have ten_101 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have h1 : 2 * L.J ≤ L.J ^ 2 := by nlinarith
  have h2 : L.J ^ 2 ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := le_mul_of_one_le_left (by positivity) ten_101
  linarith [hL.prime_density_constant.2.2.1]

private theorem periodic_submodule_mono (S : SubobjectIntervalQuotient A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → augmented_index_sum} {w : σ → 𝒜 → A.Pol_101} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.PeriodicSubmodule Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.PeriodicSubmodule Z w a y e' p' m' := by
  unfold SubobjectIntervalQuotient.PeriodicSubmodule SubobjectIntervalQuotient.hol_101 SubobjectIntervalQuotient.weighted_realization_estimate at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.one_le_dim)),
    fun P hP h_loc_24806 => ⟨(hq P hP h_loc_24806).1, fun E hE => ((hq P hP h_loc_24806).2 E ?_).trans he⟩⟩
  unfold modular_observable_condition at *
  exact ⟨hE.1, hE.2.trans hp⟩

private theorem smooth_homogeneous_pair (hb : number_field_prime_condition_13) {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → augmented_index_sum} {z : 𝒜 → ℝ} (int_109 : CharZeroCoordinateData Z z 0)
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) : L.S.Inv_100 Z L.π := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.hundred_le_u_of_scale_separation.1
  have ten_101 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 := by
    have : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hcard : (Fintype.card 𝒜 : ℝ) ≤ L.N := by exact_mod_cast hN
  have lie_103 : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
  have h2 : 2 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have hle : 2 * (Fintype.card 𝒜 : ℝ) * Real.exp (n * L.S.residue_polynomial_1 - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.analytic_component_size.2.2.1
  intro P hP
  obtain ⟨E, hE⟩ := (hb Z z L.x int_109).1 L.S hz P hP
  unfold modular_observable_condition at *
  exact ⟨E, hE.1, hE.2.trans hle⟩

private theorem sum_weights_relation {σ σ' : Type} (o : σ → ℕ) (o' : σ' → ℕ) :
    sum_weights (relation_of_nonmembership (n := n) o) (relation_of_nonmembership o') = relation_of_nonmembership (Sum.elim o o') := by
  funext q
  rcases q with ⟨α | α, j⟩ <;> rfl

variable {L : ArithmeticScaleData A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.Pol_101} {o : σ → ℕ} {D : ℝ} {c : ℕ}

private theorem weighted_order_bound_zero (hlb : prime_degree_condition_3) (hL : L.ScaleSeparationBounds) (hw : ∀ P, projective_direction_relation P w) :
    L.weighted_order_bound z w 0 0 0 := by
  classical
  have h0 : relation_of_nonmembership (n := n) (0 : σ → ℕ) = 0 := by
    funext q
    simp [relation_of_nonmembership]
  unfold ArithmeticScaleData.weighted_order_bound
  rw [h0]
  simpa using ((hlb L hL).2 z w).1 hw

private theorem weighted_order_bound_mono (hlb : prime_degree_condition_3) (hL : L.ScaleSeparationBounds) (h : L.weighted_order_bound z w o D c) {D' : ℝ}
    {c' : ℕ} (hD : D ≤ D') (hc : c ≤ c') : L.weighted_order_bound z w o D' c' := by
  classical
  unfold ArithmeticScaleData.weighted_order_bound at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ hc
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  have h1 := mul_le_mul_of_nonneg_left hD L.S.parameter_nonneg_4
  have h2 := mul_le_mul_of_nonneg_right hc' (weighted_log_sum_nonneg hL)
  have h3 := mul_le_mul_of_nonneg_right hc' (height_nonneg_of_separation hL)
  linarith

private theorem weighted_order_bound_step (hlb : prime_degree_condition_3) (hL : L.ScaleSeparationBounds) (h : L.weighted_order_bound z w o D c) :
    L.weighted_order_bound z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) := by
  classical
  unfold ArithmeticScaleData.weighted_order_bound at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ (Nat.le_succ c)
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.hundred_le_u_of_scale_separation.1
  have hx : (0 : ℝ) ≤ L.x := by linarith [hL.size.2.2.2]
  have hH : (0 : ℝ) ≤ L.H := by linarith [hL.size.2.2.1]
  have ten_101 : (L.U : ℝ) ^ 31 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJx : (L.U : ℝ) ^ 30 * L.x * L.U ≤ L.J := by
    have e : (L.U : ℝ) ^ 30 * L.x * L.U = (L.U : ℝ) ^ 31 * L.x := by ring
    have h1 := mul_le_mul_of_nonneg_right ten_101 hx
    have h2 : (L.U : ℝ) ^ 36 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hL.size.1]
  have hκ : L.S.κ ≤ (L.S.lam : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by positivity
    linarith [hL.lam.2.2]
  have h_loc_7893 : (0 : ℝ) < L.U := by linarith
  have key : L.S.κ * ((L.U : ℝ) ^ 30 * L.x) ≤ L.local_log_height := by
    unfold ArithmeticScaleData.local_log_height
    rw [le_div_iff₀ h_loc_7893]
    have := mul_le_mul hκ hJx (by positivity) (by positivity)
    linarith
  have e : L.S.κ * (D - (L.U : ℝ) ^ 30 * L.x) = L.S.κ * D - L.S.κ * ((L.U : ℝ) ^ 30 * L.x) := by
    ring
  push_cast
  rw [e]
  linarith [height_nonneg_of_separation hL]

private theorem weighted_order_bound_comp (hlb : prime_degree_condition_3) (hL : L.ScaleSeparationBounds) (h : L.weighted_order_bound z w o D c) {τ : Type}
    [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ho : ∀ α, α ∉ Set.range f → o α = 0) : L.weighted_order_bound z (w ∘ f) (o ∘ f) D c := by
  classical
  unfold ArithmeticScaleData.weighted_order_bound at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).2.1 f hf fun q hq => ?_
  simp [relation_of_nonmembership, ho q.1 hq]

private theorem weighted_order_matrix_bound [DecidableEq σ] (uniform_intermediate_valuation_condition_1 : subobject_interval_small_exception_laws) (hb : number_field_prime_condition_13) (eventually_det_norm_controls_sum : local_factor_prime_field_condition)
    (hL : L.ScaleSeparationBounds) (h : L.weighted_order_bound z w o D c) (g : Matrix σ σ A.Pol_101) (ho : ∀ α, o α ≤ n)
    (dif_105 : g.det ≠ 0) (exh_100 : log_residue_norm g.det ≤ L.J) (hg : ∀ α β, g α β ≠ 0 → o α ≤ o β)
    (hz : ∀ α, L.x ≤ z α)
    (hN : Fintype.card 𝒜 ≤ L.N) : L.weighted_order_bound z (g * Matrix.of w) o D (c + 1) := by
  unfold ArithmeticScaleData.weighted_order_bound ArithmeticScaleData.Lift SubobjectIntervalQuotient.PeriodicSubmodule SubobjectIntervalQuotient.weighted_realization_estimate at *
  intro Z int_109
  obtain ⟨y, ⟨exists_map_of_commuting_action, h_loc_19286, exists_gl_of_dyadic_inverse⟩, hr⟩ := h Z int_109
  have extended_function_family := smooth_homogeneous_pair hb hL int_109 hz hN
  refine ⟨y, ⟨exists_map_of_commuting_action, h_loc_19286, ?_⟩, ?_⟩
  · push_cast
    linarith [weighted_log_sum_nonneg hL, height_nonneg_of_separation hL]
  · have hunit := (uniform_intermediate_valuation_condition_1 L.S).unit g.det L.J dif_105 exh_100
    refine (uniform_intermediate_valuation_condition_1 L.S).mono ((uniform_intermediate_valuation_condition_1 L.S).and hr hunit) ?_ ?_
    · push_cast
      linarith [twice_step_le_scale hL]
    · intro P hP hq
      obtain ⟨⟨hfr, hrep⟩, hu⟩ := hq
      obtain ⟨E₀, h_loc_16118⟩ := extended_function_family P hP
      refine ⟨(eventually_det_norm_controls_sum L.S P w E₀ o g hP hfr h_loc_16118.1 ho hu hg).1, fun E hE => ?_⟩
      rw [(eventually_det_norm_controls_sum L.S P w E o g hP hfr hE.1 ho hu hg).2]
      refine (hrep E hE).trans ?_
      push_cast
      linarith [epsilon_nonneg_1 L]

private theorem weighted_order_injective_reindex (hb : number_field_prime_condition_13) (hf : prime_decomposition_condition) (h_loc_9962 : arithmetic_mv_polynomial_condition) (hL : L.ScaleSeparationBounds)
    (h : L.weighted_order_bound z w o D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜)
    (w' : σ → 𝒜' → A.Pol_101) (hf' : Function.Injective f) (hw : ∀ α v, gram_form_eq_quadratic_of_sum w α v = gram_form_eq_quadratic_of_sum w' α (v ∘ f))
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) (ho : ∀ α, o α ≤ n)
    (hs : ∑ α, o α ≤ L.U) : L.weighted_order_bound (z ∘ f) w' o D (c + 1) := by
  classical
  obtain ⟨finite_measure_spec, -, -, -, -, -, -, finite_measure_condition_holds, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, finite_type_condition_holds⟩ := w_arith.E.residue_measure_theorem
  unfold ArithmeticScaleData.weighted_order_bound ArithmeticScaleData.Lift at *
  intro Z' hZ'
  obtain ⟨V, I, -, hV⟩ := finite_measure_condition_holds ∅ z
  have hV0 : CharZeroCoordinateData V z 0 := ⟨fun b => ⟨I, hV.1 b⟩, le_of_eq (by rw [hV.2, weighted_family_self])⟩
  have h_loc_1837 : CharZeroCoordinateData (V ∘ f) (z ∘ f) 0 := finite_measure_spec V z 0 hV0 ⟨f, hf'⟩
  obtain ⟨g, hg⟩ := finite_type_condition_holds (V ∘ f) Z' (z ∘ f) 0 0 h_loc_1837 hZ'
  obtain ⟨y, ⟨exists_map_of_commuting_action, -, exists_gl_of_dyadic_inverse⟩, hr⟩ := h V hV0
  have hD : A.D y ≤ ((1 : ℝ≥0) : ℝ) *
      (L.S.κ * D + ((c + 1 : ℕ) : ℝ) * L.local_log_height + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [weighted_log_sum_nonneg hL, height_nonneg_of_separation hL]
  have hrep : L.S.PeriodicSubmodule V w ((1 : ℝ≥0) • relation_of_nonmembership o) y (((1 : ℝ≥0) : ℝ) * (c * L.ε)) (90 * L.π)
      (c * L.μ₁) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact periodic_submodule_mono _ hr le_rfl (by linarith [hL.analytic_component_size.1]) le_rfl
  have hoff : uniform_polynomial_criterion (permute_configuration g (cont_diff_at_complex_linear_apply (fun v : 𝒜 → ℤ => v ∘ f) V)) Z' L.π := by
    unfold uniform_polynomial_criterion at hg ⊢
    exact hg.trans (by linarith [hL.analytic_component_size.1])
  have h_loc_4294 : weight_map_compatible (fun v : 𝒜 → ℤ => v ∘ f) w' w :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf'.extend_apply u 0 α⟩⟩,
      hw⟩
  have hcard : Fintype.card 𝒜' ≤ L.N := (Fintype.card_le_of_injective f hf').trans hN
  have hsum : ∑ q, (relation_of_nonmembership o q : ℝ) ≤ L.U := (h_loc_9962 L.S o ho).2.1.trans (by exact_mod_cast hs)
  obtain ⟨y', hy', hr'⟩ := hf L hL V Z' (fun v => v ∘ f) w w' (relation_of_nonmembership o) y g 1 _ _ _ one_pos exists_map_of_commuting_action hD
    hrep (smooth_homogeneous_pair hb hL hV0 hz hN) (fun α => hV0.1 α) hoff h_loc_4294 hcard hsum
  refine ⟨y', hy', periodic_submodule_mono _ hr' ?_ le_rfl ?_⟩
  · push_cast
    linarith [epsilon_nonneg_1 L]
  · push_cast
    linarith [first_scale_nonneg hL]

private theorem weighted_order_combine (hlb : prime_degree_condition_3) (hls : scale_lift_block_sum_laws) (hL : L.ScaleSeparationBounds) (h : L.weighted_order_bound z w o D c)
    {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] {z' : 𝒜' → ℝ}
    {w' : σ' → 𝒜' → A.Pol_101} {o' : σ' → ℕ} {D' : ℝ} {c' : ℕ} (h' : L.weighted_order_bound z' w' o' D' c')
    (h_loc_2816 : L.AffineRelationSystem (Sum.elim z z') (relation_of_nonmembership (Sum.elim o o'))
      (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.local_log_height) (c + c')) :
    L.weighted_order_bound (Sum.elim z z') (block_sum_weights w w') (Sum.elim o o') (D + D') (c + c' + 2) := by
  classical
  obtain ⟨finite_measure_spec, -⟩ := w_arith.E.residue_measure_theorem
  have hU : (2 : ℝ) ≤ L.U := by exact_mod_cast (by have := hL.hundred_le_u_of_scale_separation.1; omega : 2 ≤ L.U)
  have h0 := height_nonneg_of_separation hL
  have mat_110 : ∀ k : ℕ, k ≤ L.U → (k : ℝ) * L.h ≤ L.local_log_height / 2 := by
    intro k hk
    have hk' : (k : ℝ) ≤ L.U := by exact_mod_cast hk
    rw [local_log_height_eq_sum hL]
    have h1 := mul_le_mul_of_nonneg_right hk' h0
    have h3 : 0 ≤ (L.U : ℝ) * ((L.U : ℝ) - 2) * L.h :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h0
    have h2 : (L.U : ℝ) * L.h ≤ (L.U : ℝ) ^ 2 * L.h / 2 := by nlinarith
    linarith
  have hc : c ≤ L.U := le_trans (Nat.le_add_right c c') h_loc_2816.lie_102
  have hc' : c' ≤ L.U := le_trans (Nat.le_add_left c' c) h_loc_2816.lie_102
  unfold ArithmeticScaleData.weighted_order_bound at *
  intro Z int_109
  have h_loc_18142 : CharZeroCoordinateData (Z ∘ Sum.inl) z 0 := finite_measure_spec Z (Sum.elim z z') 0 int_109 Function.Embedding.inl
  have h_loc_12931 : CharZeroCoordinateData (Z ∘ Sum.inr) z' 0 := finite_measure_spec Z (Sum.elim z z') 0 int_109 Function.Embedding.inr
  obtain ⟨y₁, ⟨h_arg_4194, -, h_loc_14359⟩, -⟩ := h _ h_loc_18142
  obtain ⟨y₂, ⟨h_arg_5468, -, h_loc_17760⟩, -⟩ := h' _ h_loc_12931
  have n₁ := A.degree_nonneg_of_rank_zero h_arg_4194
  have n₂ := A.degree_nonneg_of_rank_zero h_arg_5468
  have hl₁ : L.Lift z w (relation_of_nonmembership o) (L.S.κ * D + c * L.local_log_height + L.local_log_height / 2) c :=
    (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ (by linarith [weighted_log_sum_nonneg hL]) le_rfl
  have hl₂ : L.Lift z' w' (relation_of_nonmembership o') (L.S.κ * D' + c' * L.local_log_height + L.local_log_height / 2) c' :=
    (((hlb L hL).2 z' w').2 _ _ _ h').1 _ _ (by linarith [weighted_log_sum_nonneg hL]) le_rfl
  have e : L.S.κ * D + c * L.local_log_height + L.local_log_height / 2 + (L.S.κ * D' + c' * L.local_log_height + L.local_log_height / 2) =
      L.S.κ * (D + D') + ((c + c' + 1 : ℕ) : ℝ) * L.local_log_height := by
    push_cast
    ring
  have h_loc_12685 := h_loc_2816
  rw [← e, ← sum_weights_relation o o'] at h_loc_12685
  have hsum := hls L hL z z' w w' _ _ _ _ c c' (by linarith [mat_110 c hc])
    (by linarith [mat_110 c' hc']) h_loc_12685 hl₁ hl₂
  rw [e, sum_weights_relation o o'] at hsum
  refine (((hlb L hL).2 _ _).2 _ _ _ hsum).1 _ _ ?_ (by omega) Z int_109
  push_cast
  linarith [weighted_log_sum_nonneg hL]

theorem compatibility_condition_holds_1 : compatibility_condition_13 := by
  intro uniform_intermediate_valuation_condition_1 _ hb hf hlb hls h_loc_9962 eventually_det_norm_controls_sum A n L hL 𝒜 σ _ _ _ _ z w o D c
  exact ⟨weighted_order_bound_zero hlb hL, fun h => ⟨fun _ _ hD hc => weighted_order_bound_mono hlb hL h hD hc,
    weighted_order_bound_step hlb hL h,
    fun g ho dif_105 exh_100 hg hz hN => weighted_order_matrix_bound uniform_intermediate_valuation_condition_1 hb eventually_det_norm_controls_sum hL h g ho dif_105 exh_100 hg hz hN,
    fun f hf' ho => weighted_order_bound_comp hlb hL h f hf' ho,
    fun f w' hf' hw hz hN ho hs => weighted_order_injective_reindex hb hf h_loc_9962 hL h f w' hf' hw hz hN ho hs,
    fun _ _ _ _ _ h_loc_2816 h' => weighted_order_combine hlb hls hL h h' h_loc_2816⟩⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end
