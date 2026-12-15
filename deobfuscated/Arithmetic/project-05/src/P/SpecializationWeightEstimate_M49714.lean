module
public import P.PoleBoundData_M70210
public import P.FgAdjoinAndIsTranscendenceBasis_M11848

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.ridout_form_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.translated_modular_norm

private theorem specialization_weight_estimate {r q : ℕ} (hr : 1 ≤ r) {h o A J : ℝ} {ℓ : SevenIndexConstraint r → ℝ} (ho : 0 ≤ o)
    (h_le_5712 : o ≤ h) (hA : 0 ≤ A) (h_le_5948 : A ≤ q * h + o) (blo_104 : 10 * (q + 2) * h ≤ J) (h_loc_16021 : 0 < J)
    (hℓ : ∀ x, 0 ≤ ℓ x) (szp_100 : ∀ x, 5 * ℓ x ≤ J) (ha : ℓ SevenIndexConstraint.auxiliary_variable_polynomial_transform ≤ h + o) (hb : ℓ SevenIndexConstraint.exists_common_polynomial_denominator ≤ h + o)
    (hβ : ℓ SevenIndexConstraint.beta ≤ (q * h - A + o) / r) (hc : ℓ SevenIndexConstraint.exists_quartic_duplication_matrix ≤ A + o) (x : SevenIndexConstraint r) :
    ℓ x ≤ seven_index_weight q r h o A J (fun y => ℓ y / J) x * J ∧ seven_index_weight q r h o A J (fun y => ℓ y / J) x ≤ 1 / 5 ∧
      0 ≤ seven_index_weight q r h o A J (fun y => ℓ y / J) x := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hh : 0 ≤ h := ho.trans h_le_5712
  have h_le_3097 : 0 ≤ q * h := mul_nonneg hq hh
  unfold seven_index_weight
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ h_loc_16021.ne']
      rcases h1 with rfl | rfl <;> assumption
    · rw [div_le_iff₀ h_loc_16021]
      linarith
  · subst h2
    refine ⟨?_, ?_, div_nonneg (by linarith) (by positivity)⟩
    · have e : (q * h - A + o) / (r * J) * J = (q * h - A + o) / r := by field_simp
      rw [e]
      exact hβ
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr') h_loc_16021.le]
  · subst h3
    refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ h_loc_16021.ne']
      exact hc
    · rw [div_le_iff₀ h_loc_16021]
      linarith
  · refine ⟨by rw [div_mul_cancel₀ _ h_loc_16021.ne'], ?_, div_nonneg (hℓ x) h_loc_16021.le⟩
    rw [div_le_iff₀ h_loc_16021]
    linarith [szp_100 x]

theorem number_field_specialization_condition_12 : pole_bound_data_of_witt_specialization := by
  intro h_loc_23519 h_arg_6986 h_mem_130 h_loc_13804 h_mem_2328 h_arg_5596 h_arg_12031 h_le_5382 cF hF hA hR s m κ d q t J₀ Q hd hq hc hO F _ _ h_diff_80 G hG hsq B hB a b
    hb hy h_ne_zero_861
  by_contra hcon
  obtain ⟨hgk, -, h_le_7234, -, -, exists_weighted_homogeneous_monic_relation, rea_104, hl, -⟩ := h_mem_130 s m κ d q t hd hq
  have hB0 : 0 ≤ B := (integer_invariant_nonneg _).trans (hB 0)
  have hL := one_le_number_field_log_bound_1 F
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hk' : (5 : ℝ) ≤ combined_polynomial_complexity_bound s m κ d q t := by exact_mod_cast h_le_7234
  have exc_101 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d q (marked_ideal_order q t) * (number_field_log_bound F + B) := ⟨_, rfl⟩
  have h_le_1001 : 0 ≤ o := by rw [ho]; positivity
  have hK0 : (0 : ℝ) ≤ lifting_degree_bound q s (six_mul_shifted_parameter_product s q t) m * o := mul_nonneg (Nat.cast_nonneg _) h_le_1001
  have h_ne_zero_368 : (0 : ℝ) ≤ Q * o := mul_nonneg (Nat.cast_nonneg _) h_le_1001
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d * o := mul_nonneg (by linarith) h_le_1001
  have h_loc_3150 : (3 * lifting_degree_bound q s (six_mul_shifted_parameter_product s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + J₀ + Q + 1 ≤
      AbcStatement_1.ht ((a : F) / b) := by
    have e : (recursive_complexity_bound cF s m d q t J₀ Q : ℝ) * (number_field_log_bound F + B) =
        (3 * lifting_degree_bound q s (six_mul_shifted_parameter_product s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + (J₀ + Q + 1) * (number_field_log_bound F + B) := by
      rw [ho, recursive_complexity_bound]
      push_cast
      ring
    have := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ J₀ + Q + 1) (by linarith : 1 ≤ number_field_log_bound F + B)
    linarith
  have h_loc_23428 : (Q : ℝ) * number_field_log_bound F ≤ AbcStatement_1.ht ((a : F) / b) := by
    have e : (recursive_complexity_bound cF s m d q t J₀ Q : ℝ) * (number_field_log_bound F + B) =
        (3 * lifting_degree_bound q s (six_mul_shifted_parameter_product s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + (J₀ + Q + 1) * (number_field_log_bound F + B) := by
      rw [ho, recursive_complexity_bound]
      push_cast
      ring
    have h1 : (Q : ℝ) * number_field_log_bound F ≤ Q * (number_field_log_bound F + B) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg Q)
    have h2 : (0 : ℝ) ≤ (J₀ + 1) * (number_field_log_bound F + B) := mul_nonneg (by positivity) (by linarith)
    have h3 : (0 : ℝ) ≤ (3 * lifting_degree_bound q s (six_mul_shifted_parameter_product s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o :=
      mul_nonneg (by positivity) h_le_1001
    linarith
  obtain ⟨h, G', s₀, n₀, M, Δ, A, z, hh, fd⟩ := hF F d q (marked_ideal_order q t) (arithmetic_growth_bound q m) h_diff_80 hq rea_104 G hG hsq B hB0
    hB a b hb hy (by rw [← ho]; linarith)
  rw [← ho] at fd
  have h_le_5712 := fd.small.2
  have h_le_3732 : 1 ≤ h := by linarith
  have h_loc_18297 : (3 * lifting_degree_bound q s (six_mul_shifted_parameter_product s q t) m + 8 * d : ℝ) * o ≤ h := by linarith
  have h_loc_9582 : 8 * d * o ≤ h := by linarith
  have h_loc_1754 : Q * (2 * o) ≤ h := by linarith
  have hN : binary_eval_weight q G a b ≤ ((q : ℝ) - 2 - 1 / (t + 1)) * h := by
    have hδ : 1 / ((t : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_left hh (by linarith : (0 : ℝ) ≤ q - 2 - 1 / (t + 1))
    linarith [not_le.1 hcon]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 * (arithmetic_growth_bound q m : ℝ) + 9 * d * q := ⟨_, rfl⟩
  have h_loc_19144 : binary_monomial_value d q m h = 10 * d * P * h := by rw [hP, binary_monomial_value]
  have log_height_linear_family : (0 : ℝ) ≤ h := by linarith
  have hP1 : q + 2 ≤ P := by
    have : (0 : ℝ) ≤ arithmetic_growth_bound q m := Nat.cast_nonneg _
    have : (q : ℝ) ≤ d * q := le_mul_of_one_le_left (by linarith) hd'
    rw [hP]
    linarith
  have h_loc_15897 : 0 ≤ P * h := mul_nonneg (by linarith) log_height_linear_family
  have hdP : 10 * P * h ≤ binary_monomial_value d q m h := by
    rw [h_loc_19144]
    linarith [mul_nonneg (sub_nonneg.2 hd') h_loc_15897]
  have h_diff_78 : 6 * d * h ≤ binary_monomial_value d q m h := by
    rw [h_loc_19144]
    have : (0 : ℝ) ≤ d * h := mul_nonneg (by linarith) log_height_linear_family
    linarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ P - 1)]
  have h_loc_16021 : 0 < binary_monomial_value d q m h := by
    have : (0 : ℝ) < d * h := mul_pos (by linarith) (by linarith)
    linarith
  have szp_100 : ∀ x, lie_hom_of_commutator (z x) ≤ P * h := fun x => by rw [hP]; exact fd.all x
  have padic_inv_norm_le_of_dvd : ∀ x, derivation_finset_prod (Algebra.norm ℤ (z x)) ≤ d * lie_hom_of_commutator (z x) := fun x => by
    have := norm_height_le_finrank_mul (z x)
    rwa [h_diff_80] at this
  have h_le_6852 : 10 * ((q : ℝ) + 2) * h ≤ binary_monomial_value d q m h := by
    linarith [mul_le_mul_of_nonneg_right hP1 log_height_linear_family]
  have hwt := specialization_weight_estimate (q := q) (J := binary_monomial_value d q m h) (ℓ := fun x => lie_hom_of_commutator (z x)) (by omega) h_le_1001 h_le_5712
    fd.mean.1 fd.mean.2 h_le_6852 h_loc_16021 (fun x => integer_invariant_nonneg _) (fun x => by linarith [szp_100 x])
    fd.point.1 fd.point.2 fd.beta fd.core
  have h_diff_48 : h ≤ d * h := le_mul_of_one_le_left log_height_linear_family hd'
  beta_reduce at hwt
  obtain ⟨τ, hτ⟩ : ∃ τ : SevenIndexConstraint (marked_ideal_order q t) → ℝ, τ = seven_index_weight q (marked_ideal_order q t) h o A (binary_monomial_value d q m h)
      (fun y => lie_hom_of_commutator (z y) / binary_monomial_value d q m h) := ⟨_, rfl⟩
  rw [← hτ] at hwt
  have h_loc_6533 : ∀ x, Real.log (max 1 (house ((z x : 𝓞 F) : F))) ≤ τ x * binary_monomial_value d q m h ∧ τ x ≤ 1 / 5 :=
    fun x => ⟨(hwt x).1, (hwt x).2.1⟩
  have h_le_6438 : ∀ x, derivation_finset_prod (Algebra.norm ℤ (z x)) ≤ binary_monomial_value d q m h / 5 := fun x => by
    have h1 := mul_le_mul_of_nonneg_left (szp_100 x) (by linarith : (0 : ℝ) ≤ d)
    have h2 := padic_inv_norm_le_of_dvd x
    have h3 : (0 : ℝ) ≤ d * (P * h) := mul_nonneg (by linarith) h_loc_15897
    rw [h_loc_19144]
    linarith
  have hrel : ∀ i, (rational_shadow_estimate (𝓞 F) (marked_ideal_order q t) (arithmetic_growth_bound q m) G' s₀ n₀ M i).totalDegree ≤
        combined_polynomial_complexity_bound s m κ d q t ∧
      (∀ c, (Q : ℝ) * Real.log (max 1 (house
        ((((rational_shadow_estimate (𝓞 F) (marked_ideal_order q t) (arithmetic_growth_bound q m) G' s₀ n₀ M i).coeff c : 𝓞 F) : F)))) ≤
          binary_monomial_value d q m h) ∧
      eval z (rational_shadow_estimate (𝓞 F) (marked_ideal_order q t) (arithmetic_growth_bound q m) G' s₀ n₀ M i) = 0 := fun i =>
    ⟨(h_loc_13804 (𝓞 F) q (marked_ideal_order q t) (arithmetic_growth_bound q m) G' s₀ n₀ M rea_104 fd.exists_homogeneous_substitution i).trans exists_weighted_homogeneous_monic_relation, fun c => by
      have h1 := h_mem_2328 F (marked_ideal_order q t) (arithmetic_growth_bound q m) G' s₀ n₀ M o rea_104 h_le_1001 fd.coeff fd.const.1 fd.const.2.1
        fd.const.2.2.1 i c
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
      change (Q : ℝ) * lie_hom_of_commutator _ ≤ _
      linarith, fd.rel i⟩
  have hst : ∀ j < d + 1, geometric_stage_bound d q s (six_mul_shifted_parameter_product s q t) m κ j ≤ combined_polynomial_complexity_bound s m κ d q t ∧
      derivation_finset_prod (Algebra.norm ℤ (z (exists_alg_closed_valuation_extension (marked_ideal_order q t) j))) ≤ binary_monomial_value d q m h / 5 ∧
      0 ≤ recursive_weight_bound_1 d q (marked_ideal_order q t) s (six_mul_shifted_parameter_product s q t) m κ τ j ∧
      recursive_weight_bound_1 d q (marked_ideal_order q t) s (six_mul_shifted_parameter_product s q t) m κ τ j + 1 / (combined_polynomial_complexity_bound s m κ d q t : ℝ) ≤
        geometric_stage_bound d q s (six_mul_shifted_parameter_product s q t) m κ j *
          (derivation_finset_prod (Algebra.norm ℤ (z (exists_alg_closed_valuation_extension (marked_ideal_order q t) j))) / binary_monomial_value d q m h) := by
    intro j hj
    refine ⟨hgk j (by omega), h_le_6438 _, ?_⟩
    cases j with
    | zero =>
      obtain ⟨symmetric_shear_conjugation, g1⟩ := h_loc_23519 d q t s m κ h o A (binary_eval_weight q G a b) (fun y => lie_hom_of_commutator (z y) / binary_monomial_value d q m h)
        hd hq (by linarith) h_le_1001 h_loc_18297 fd.mean.1 fd.mean.2 hN
      rw [← hτ] at symmetric_shear_conjugation g1
      exact ⟨symmetric_shear_conjugation, g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right fd.lead h_loc_16021.le)
        (Nat.cast_nonneg _))⟩
    | succ j =>
      obtain ⟨symmetric_shear_conjugation, g1⟩ := h_arg_6986 d q t s m κ h o A (fun y => lie_hom_of_commutator (z y) / binary_monomial_value d q m h) hd hq (by linarith) h_le_1001 h_loc_9582
        fd.mean.1 fd.mean.2 (j + 1) (by omega) (by omega)
      rw [← hτ] at symmetric_shear_conjugation g1
      exact ⟨symmetric_shear_conjugation, g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right fd.norm_a h_loc_16021.le)
        (Nat.cast_nonneg _))⟩
  obtain ⟨hs₀, hn₀, hM, hΔ, h_loc_8439⟩ := fd.ne
  have h_loc_10337 : s₀ * n₀ * M * Algebra.norm ℤ Δ * Algebra.norm ℤ (z SevenIndexConstraint.auxiliary_variable_polynomial_transform) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs₀ hn₀) hM) (Algebra.norm_ne_zero_iff.2 hΔ))
      (Algebra.norm_ne_zero_iff.2 h_loc_8439)
  have h_loc_21204 : derivation_finset_prod (s₀ * n₀ * M * Algebra.norm ℤ Δ * Algebra.norm ℤ (z SevenIndexConstraint.auxiliary_variable_polynomial_transform)) ≤
      combined_polynomial_complexity_bound s m κ d q t * binary_monomial_value d q m h := by
    have e1 := integer_height_mul_le (s₀ * n₀ * M * Algebra.norm ℤ Δ) (Algebra.norm ℤ (z SevenIndexConstraint.auxiliary_variable_polynomial_transform))
    have e2 := integer_height_mul_le (s₀ * n₀ * M) (Algebra.norm ℤ Δ)
    have spe_100 := integer_height_mul_le (s₀ * n₀) M
    have finite_prime_condition_of_max_valuation_diff := integer_height_mul_le s₀ n₀
    obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := fd.const
    have h_loc_5090 : (1 : ℝ) ≤ marked_ideal_order q t := by exact_mod_cast (by omega : 1 ≤ marked_ideal_order q t)
    have h_loc_7735 : derivation_finset_prod s₀ ≤ marked_ideal_order q t * derivation_finset_prod s₀ := le_mul_of_one_le_left (arithmetic_product_nonneg _) h_loc_5090
    have h_le_44 : derivation_finset_prod (Algebra.norm ℤ Δ) ≤ d * lie_hom_of_commutator Δ := by
      have := norm_height_le_finrank_mul Δ
      rwa [h_diff_80] at this
    have h_le_4748 : d * lie_hom_of_commutator Δ ≤ d * o := mul_le_mul_of_nonneg_left integer_ring_criterion_of_saturation (by linarith)
    have curve_point_bound_of_auxiliary_bounds : d * lie_hom_of_commutator (z SevenIndexConstraint.auxiliary_variable_polynomial_transform) ≤ d * (h + o) := mul_le_mul_of_nonneg_left fd.point.1 (by linarith)
    have h_le_1971 : d * o ≤ d * h := mul_le_mul_of_nonneg_left h_le_5712 (by linarith)
    have h_loc_12468 : binary_monomial_value d q m h ≤ combined_polynomial_complexity_bound s m κ d q t * binary_monomial_value d q m h :=
      le_mul_of_one_le_left h_loc_16021.le (by linarith)
    linarith [padic_inv_norm_le_of_dvd SevenIndexConstraint.auxiliary_variable_polynomial_transform]
  obtain ⟨p, hp, σ, h_loc_18412, hkp, hσ, h_loc_5765⟩ := hO F h_diff_80 (binary_monomial_value d q m h) z
    (rational_shadow_estimate (𝓞 F) (marked_ideal_order q t) (arithmetic_growth_bound q m) G' s₀ n₀ M) (exists_alg_closed_valuation_extension (marked_ideal_order q t))
    (geometric_stage_bound d q s (six_mul_shifted_parameter_product s q t) m κ) τ (recursive_weight_bound_1 d q (marked_ideal_order q t) s (six_mul_shifted_parameter_product s q t) m κ τ) _
    (by linarith) (by change (Q : ℝ) * number_field_log_bound F ≤ _; linarith) h_loc_6533 hrel hst h_loc_10337 h_loc_21204
  obtain ⟨h_loc_24364, u, w, h_loc_2170, h_loc_9115⟩ := fd.scaled_ball_mean_le_integral
  obtain ⟨CompatibleTorsionAction, complex_function_pairing, hconst⟩ := h_arg_12031 hR F p d q σ hσ G' s₀ n₀ M Δ h_loc_24364 u w (by omega) fd.exists_homogeneous_substitution h_loc_2170 h_loc_9115
    (fun hdvd => h_loc_18412 (hdvd.mul_right _))
  obtain ⟨e, he⟩ := hA q s (six_mul_shifted_parameter_product s q t) m κ d (marked_ideal_order q t) (combined_polynomial_complexity_bound s m κ d q t) hc hd hq rea_104 hl le_rfl p
    hkp CompatibleTorsionAction τ (fun x => (hwt x).2.2)
  have h_inj_100 := h_arg_5596 F p (PrimeLocalAnalysis.padic_matrix_set_transform p) d q (marked_ideal_order q t) m (arithmetic_growth_bound q m) σ G' s₀ n₀ M CompatibleTorsionAction complex_function_pairing hconst
  rw [weighted_polynomial_subspaces, ← h_inj_100] at he
  exact h_le_5382 F p d (marked_ideal_order q t) m σ z e hσ (fun hdvd => h_loc_18412 (hdvd.mul_left _)) (h_loc_5765 _ he)

end w_arith.ridout_form_condition
