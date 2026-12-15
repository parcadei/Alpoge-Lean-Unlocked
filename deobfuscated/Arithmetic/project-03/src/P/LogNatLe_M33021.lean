module
public import P.CardMixedEmbeddingIndex_M33463
public import P.Kappa32_M78252

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField Finset

private theorem log_nat_le (m : ℕ) : Real.log m ≤ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · have := Real.log_le_sub_one_of_pos (Nat.cast_pos.2 h : (0 : ℝ) < m)
    linarith

private theorem log_factorial_four_pow_le (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 := by
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos m) h1
  rw [Real.log_pow] at h2
  calc Real.log (m.factorial : ℝ) ≤ m * Real.log m := h2
    _ ≤ m * m := mul_le_mul_of_nonneg_left (log_nat_le m) (Nat.cast_nonneg _)
    _ = (m : ℝ) ^ 2 := by ring

private theorem adelic_constant_bounds (n R d : ℕ) :
    5 * d * n ^ 2 + d ^ 2 * n ^ 2 ≤ kappa34_1 n R d ∧ d * n ≤ kappa34_1 n R d ∧
      n ≤ kappa34_1 n R d ∧
      (d * d + d * R ^ n) * n ^ 2 + d * n ^ 2 ≤ kappa34_1 n R d ∧
      (d * d + d * R ^ n) * n ≤ kappa34_1 n R d := by
  set X := R ^ n with hX
  set Q := (n + 1) ^ 2 * (d + 1) ^ 2 * (X + d + 2) with hQ
  have hC : kappa34_1 n R d = 6 * Q := rfl
  have hn2 : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hn1 : n ≤ (n + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero (n + 1))
  have exists_normalized_moment_derivative : d ≤ (d + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero (d + 1))
  have h_mem_828 : d * (d + X + 1) ≤ (d + 1) ^ 2 * (X + d + 2) := Nat.mul_le_mul exists_normalized_moment_derivative (by omega)
  have h_le_7464 : d * (d + X) ≤ (d + 1) ^ 2 * (X + d + 2) := Nat.mul_le_mul exists_normalized_moment_derivative (by omega)
  have h_le_5719 : d * (d + 5) ≤ 6 * (d + 1) ^ 2 := by
    calc d * (d + 5) ≤ (d + 1) * (6 * (d + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * (d + 1) ^ 2 := by ring
  have hd : d ≤ (d + 1) ^ 2 * (X + d + 2) :=
    le_trans exists_normalized_moment_derivative (Nat.le_mul_of_pos_right _ (by omega))
  have h_loc_3705 : (n + 1) ^ 2 * (d + 1) ^ 2 ≤ Q := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc 5 * d * n ^ 2 + d ^ 2 * n ^ 2 = (d * (d + 5)) * n ^ 2 := by ring
      _ ≤ (6 * (d + 1) ^ 2) * (n + 1) ^ 2 := Nat.mul_le_mul h_le_5719 hn2
      _ = 6 * ((n + 1) ^ 2 * (d + 1) ^ 2) := by ring
      _ ≤ 6 * Q := Nat.mul_le_mul_left _ h_loc_3705
      _ = _ := hC.symm
  · calc d * n ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul hd hn1
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc n ≤ (n + 1) ^ 2 := hn1
      _ ≤ (n + 1) ^ 2 * ((d + 1) ^ 2 * (X + d + 2)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc (d * d + d * X) * n ^ 2 + d * n ^ 2 = (d * (d + X + 1)) * n ^ 2 := by ring
      _ ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul h_mem_828 hn2
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc (d * d + d * X) * n = (d * (d + X)) * n := by ring
      _ ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul h_le_7464 hn1
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm

theorem adelic_bound_of_matrix_estimate (hP : number_field_absolute_value_criterion_5) : absolute_value_bound_condition_3 kappa34_1 := by
  intro n R d K _ _ hd L h₁ hL hh T h_loc_6440 arithmetic_parameter_bound_3 hF a b x lam hS
  have h_le_7408 : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (NumberField.discr_ne_zero (K := K))
    exact_mod_cast this
  have hs1 : 1 ≤ number_field_height_bound_2 K h₁ := by unfold number_field_height_bound_2; linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hV : adelic_theta_height (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b = 0 := by simp [adelic_theta_height]
    rw [hV]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Real.log_one, mul_zero, add_zero,
      abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_ne_zero_372 : ∀ w, ((DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3).inf w).det ≠ 0 := fun w =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (h_loc_6440 w i) j)).mp (hF.1 w))).ne_zero
  have homogeneous_pred := adelic_minimum_pos _ a b x lam hS h_ne_zero_372
  have h_lt_117 : 0 < ∏ j, lam j := prod_pos fun j _ => homogeneous_pred j
  have h_le_1119 : ∀ v : FinitePlace K, 0 < finite_place_weight v := fun v => lt_trans one_pos (one_lt_finite_place_weight_1 v)
  have h_lt_1237 : 0 < ∏ v ∈ T, ∏ i, finite_place_weight v ^ a v i :=
    prod_pos fun v _ => prod_pos fun i _ => pow_pos (h_le_1119 v) _
  have h_mem_2439 : Real.log (∏ v ∈ T, ∏ i, finite_place_weight v ^ a v i) =
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (finite_place_weight v) := by
    rw [Real.log_prod fun v _ => (prod_pos fun i _ => pow_pos (h_le_1119 v) _).ne']
    refine sum_congr rfl fun v _ => ?_
    rw [Real.log_prod fun i _ => (pow_pos (h_le_1119 v) _).ne']
    exact sum_congr rfl fun i _ => Real.log_pow _ _
  have hV : adelic_theta_height (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
        Real.log (∏ v ∈ T, ∏ i, finite_place_weight v ^ a v i) := by
    rw [h_mem_2439]; rfl
  have h_loc_20768 := adelic_basis_det_product (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b x lam hS
  have h_lt_1020 := frame_height_bound L h₁ hL hh T h_loc_6440 arithmetic_parameter_bound_3 hF
  rw [hd] at h_loc_20768 h_lt_1020
  have hF0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h_le_1048 : ∏ v ∈ T, ∏ i, finite_place_weight v ^ a v i ≤
      ((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
        ((n.factorial : ℝ) ^ d * Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
          (∏ j, lam j) ^ d) := by
    calc ∏ v ∈ T, ∏ i, finite_place_weight v ^ a v i ≤
          (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
            ((∏ w : InfinitePlace K, w ((DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3).inf w).det ^ w.mult) *
              ∏ v ∈ T, v ((DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3).fin v).det)) *
            ∏ v ∈ T, ∏ i, finite_place_weight v ^ a v i := le_mul_of_one_le_left h_lt_1237.le h_lt_1020
      _ = ((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
            ((∏ w : InfinitePlace K, w ((DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3).inf w).det ^ w.mult) *
              (∏ v ∈ T, v ((DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3).fin v).det) *
              ∏ v ∈ T, ∏ i, finite_place_weight v ^ a v i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_loc_20768
            (pow_nonneg (mul_nonneg hF0.le (Real.exp_pos _).le) _)
  have h_loc_19283 := adelic_basis_bound_of_det hP (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b x lam hS h_ne_zero_372
    (fun v _ i j => (hL _ _).1) (fun w i j => (hL _ _).2) hn
  rw [hd] at h_loc_19283
  set P := ∏ j, lam j with h_loc_20177
  set NT := ∏ v ∈ T, ∏ i, finite_place_weight v ^ a v i with h_arg_6505
  set RootCorootAxioms := ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i with h_le_6888
  set analytic_line_restriction := Real.log |(discr K : ℝ)| with h_le_986
  set F := (n.factorial : ℝ) with h_loc_13165
  set bounded_field_representation := F * Real.exp (n * h₁) with h_le_5420
  set c0 : ℝ := 2 * n * 2 ^ n with h_arg_4609
  set IsQuasiperiodicLift := ((d * n).factorial : ℝ) with h_arg_8840
  set BoundedCentralizerWitness := (2 * n * Real.exp h₁) ^ (d * n) with h_arg_6690
  set IteratedIdealBounds := Real.sqrt |(discr K : ℝ)| ^ n with h_arg_13147
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hdn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h2n : (0 : ℝ) < 2 * n := by have : (0 : ℝ) < n := Nat.cast_pos.2 hn; linarith
  have hc0 : 0 < c0 := mul_pos h2n (pow_pos two_pos n)
  have hFa : 0 < IsQuasiperiodicLift := by rw [h_arg_8840]; exact_mod_cast Nat.factorial_pos _
  have hlo_121 : 0 < BoundedCentralizerWitness := pow_pos (mul_pos h2n (Real.exp_pos _)) _
  have hsq : 0 < Real.sqrt |(discr K : ℝ)| := Real.sqrt_pos.2 (abs_pos.2
    (by exact_mod_cast NumberField.discr_ne_zero (K := K)))
  have h_loc_16225 : 0 < IteratedIdealBounds := pow_pos hsq n
  have h_lt_975 : 0 < bounded_field_representation := mul_pos hF0 (Real.exp_pos _)
  have height_linear_forms_le : P ^ d / (c0 ^ n) ^ d ≤ Real.exp (-RootCorootAxioms) * (IsQuasiperiodicLift * BoundedCentralizerWitness) * (NT * IteratedIdealBounds) := by
    have h := h_loc_19283
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_pow] at h
    exact h
  have h_loc_17090 : P ^ d ≤ (c0 ^ n) ^ d * (Real.exp (-RootCorootAxioms) * (IsQuasiperiodicLift * BoundedCentralizerWitness) * (NT * IteratedIdealBounds)) := by
    rwa [div_le_iff₀ (pow_pos (pow_pos hc0 n) d), mul_comm] at height_linear_forms_le
  have hR1 : 0 < Real.exp (-RootCorootAxioms) * (IsQuasiperiodicLift * BoundedCentralizerWitness) := mul_pos (Real.exp_pos _) (mul_pos hFa hlo_121)
  have h_le_389 : 0 < NT * IteratedIdealBounds := mul_pos h_lt_1237 h_loc_16225
  have h_loc_15062 : Real.log ((c0 ^ n) ^ d * (Real.exp (-RootCorootAxioms) * (IsQuasiperiodicLift * BoundedCentralizerWitness) * (NT * IteratedIdealBounds))) =
      Real.log ((c0 ^ n) ^ d) + -RootCorootAxioms + Real.log IsQuasiperiodicLift + Real.log BoundedCentralizerWitness + Real.log NT + Real.log IteratedIdealBounds := by
    rw [Real.log_mul (pow_pos (pow_pos hc0 n) d).ne' (mul_pos hR1 h_le_389).ne',
      Real.log_mul hR1.ne' h_le_389.ne', Real.log_mul (Real.exp_pos _).ne' (mul_pos hFa hlo_121).ne',
      Real.log_exp, Real.log_mul hFa.ne' hlo_121.ne', Real.log_mul h_lt_1237.ne' h_loc_16225.ne']
    ring
  have h_loc_14044 : Real.log ((c0 ^ n) ^ d) = ((n : ℝ) * d) * Real.log c0 := by
    rw [← pow_mul, Real.log_pow]
    push_cast
    ring
  have h_loc_20876 : Real.log BoundedCentralizerWitness = ((d : ℝ) * n) * (Real.log (2 * n) + h₁) := by
    rw [h_arg_6690, Real.log_pow, Real.log_mul h2n.ne' (Real.exp_pos _).ne', Real.log_exp]
    push_cast
    ring
  have h_loc_21872 : Real.log IteratedIdealBounds = n * (analytic_line_restriction / 2) := by
    rw [h_arg_13147, Real.log_pow, Real.log_sqrt (abs_nonneg _)]
  have h_loc_24377 := Real.log_le_log (pow_pos h_lt_117 d) h_loc_17090
  rw [Real.log_pow, h_loc_15062, h_loc_14044, h_loc_20876, h_loc_21872] at h_loc_24377
  have coefficient_norm_4 : 0 < F ^ d * Real.exp RootCorootAxioms := mul_pos (pow_pos hF0 d) (Real.exp_pos _)
  have hL2 : 0 < F ^ d * Real.exp RootCorootAxioms * P ^ d := mul_pos coefficient_norm_4 (pow_pos h_lt_117 d)
  have h_lt_1073 := Real.log_le_log h_lt_1237 h_le_1048
  rw [Real.log_mul (pow_pos h_lt_975 _).ne' hL2.ne', Real.log_pow, Real.log_mul coefficient_norm_4.ne'
      (pow_pos h_lt_117 d).ne', Real.log_mul (pow_pos hF0 d).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_pow, Real.log_pow, h_le_5420, Real.log_mul hF0.ne' (Real.exp_pos _).ne',
    Real.log_exp] at h_lt_1073
  push_cast at h_lt_1073
  have h_loc_20849 : Real.log F ≤ (n : ℝ) ^ 2 := log_factorial_four_pow_le n
  have h_le_1591 : Real.log IsQuasiperiodicLift ≤ ((d : ℝ) * n) ^ 2 := by
    have := log_factorial_four_pow_le (d * n)
    push_cast at this
    exact this
  have h_le_3386 : Real.log (2 * n) ≤ 2 * n := by
    have := log_nat_le (2 * n)
    push_cast at this
    exact this
  have exc_100 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_le_8756 : Real.log c0 ≤ 3 * n := by
    rw [h_arg_4609, Real.log_mul h2n.ne' (pow_pos two_pos n).ne', Real.log_pow]
    have := mul_le_mul_of_nonneg_left exc_100 hnn
    linarith
  obtain ⟨skew_adjoint_of_hermitian_contraction, rational_matrix_bound_of_similitude, qc, period_lattice_transform, matrix_intertwines_complexification⟩ := adelic_constant_bounds n R d
  set ValuationPullbackBounds : ℝ := (kappa34_1 n R d : ℝ) with h_loc_1261
  have bounded_relation_complexity_of_section_coordinate : (5 * d * n ^ 2 + d ^ 2 * n ^ 2 : ℝ) ≤ ValuationPullbackBounds := by rw [h_loc_1261]; exact_mod_cast skew_adjoint_of_hermitian_contraction
  have norm_leading_coeff_mul_le : ((d : ℝ) * n) ≤ ValuationPullbackBounds := by rw [h_loc_1261]; exact_mod_cast rational_matrix_bound_of_similitude
  have rc : (n : ℝ) ≤ ValuationPullbackBounds := by rw [h_loc_1261]; exact_mod_cast qc
  have pow_100 : (((d : ℝ) * d + d * (R : ℝ) ^ n) * n ^ 2 + d * n ^ 2 : ℝ) ≤ ValuationPullbackBounds := by
    rw [h_loc_1261]; exact_mod_cast period_lattice_transform
  have re : (((d : ℝ) * d + d * (R : ℝ) ^ n) * n : ℝ) ≤ ValuationPullbackBounds := by rw [h_loc_1261]; exact_mod_cast matrix_intertwines_complexification
  have analytic_geometry : 0 ≤ ValuationPullbackBounds := Nat.cast_nonneg _
  have hCs : ValuationPullbackBounds * (1 + h₁ + analytic_line_restriction) = ValuationPullbackBounds + ValuationPullbackBounds * h₁ + ValuationPullbackBounds * analytic_line_restriction := by ring
  have h_le_2508 : 0 ≤ ValuationPullbackBounds * analytic_line_restriction := mul_nonneg analytic_geometry h_le_7408
  rw [hV]
  unfold number_field_height_bound_2
  rw [← h_le_986, abs_le]
  constructor
  ·
    set RingExtensionWithParameters : ℝ := (d : ℝ) * d + d * (R : ℝ) ^ n with h_loc_23715
    have shifted_commutator_sandwich_eq_zero : -(d * Real.log P + (RootCorootAxioms - Real.log NT)) ≤
        RingExtensionWithParameters * (Real.log F + n * h₁) + d * Real.log F := by linarith
    have mul_106 : RingExtensionWithParameters * (Real.log F + n * h₁) + d * Real.log F ≤
        (RingExtensionWithParameters * n ^ 2 + d * n ^ 2) + (RingExtensionWithParameters * n) * h₁ := by
      have e1 : RingExtensionWithParameters * Real.log F ≤ RingExtensionWithParameters * n ^ 2 := mul_le_mul_of_nonneg_left h_loc_20849 (by positivity)
      have e2 : (d : ℝ) * Real.log F ≤ d * n ^ 2 := mul_le_mul_of_nonneg_left h_loc_20849 hdn
      have spe_100 : RingExtensionWithParameters * (Real.log F + n * h₁) = RingExtensionWithParameters * Real.log F + (RingExtensionWithParameters * n) * h₁ := by ring
      linarith
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (RingExtensionWithParameters * n ^ 2 + d * n ^ 2) + (RingExtensionWithParameters * n) * h₁ ≤ ValuationPullbackBounds + ValuationPullbackBounds * h₁ := by
      have finite_prime_condition_of_max_valuation_diff : (RingExtensionWithParameters * n) * h₁ ≤ ValuationPullbackBounds * h₁ := mul_le_mul_of_nonneg_right re hh
      linarith
    linarith
  ·
    have shifted_commutator_sandwich_eq_zero : (d : ℝ) * Real.log P + (RootCorootAxioms - Real.log NT) ≤ ((n : ℝ) * d) * Real.log c0 +
        Real.log IsQuasiperiodicLift + ((d : ℝ) * n) * (Real.log (2 * n) + h₁) + n * (analytic_line_restriction / 2) := by linarith
    have e1 : ((n : ℝ) * d) * Real.log c0 ≤ ((n : ℝ) * d) * (3 * n) :=
      mul_le_mul_of_nonneg_left h_le_8756 (mul_nonneg hnn hdn)
    have e2 : ((d : ℝ) * n) * (Real.log (2 * n) + h₁) ≤ ((d : ℝ) * n) * (2 * n + h₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hdn hnn)
    have spe_100 : ((n : ℝ) * d) * (3 * n) + ((d : ℝ) * n) ^ 2 + ((d : ℝ) * n) * (2 * n + h₁) =
        (5 * d * n ^ 2 + d ^ 2 * n ^ 2 : ℝ) + ((d : ℝ) * n) * h₁ := by ring
    have finite_prime_condition_of_max_valuation_diff : ((d : ℝ) * n) * h₁ ≤ ValuationPullbackBounds * h₁ := mul_le_mul_of_nonneg_right norm_leading_coeff_mul_le hh
    have integral_polynomial_hypothesis_of_aux_conditions : (n : ℝ) * (analytic_line_restriction / 2) ≤ ValuationPullbackBounds * analytic_line_restriction := by
      have : (n : ℝ) * analytic_line_restriction ≤ ValuationPullbackBounds * analytic_line_restriction := mul_le_mul_of_nonneg_right rc h_le_7408
      have : (0 : ℝ) ≤ n * analytic_line_restriction := mul_nonneg hnn h_le_7408
      linarith
    linarith

end w_arith.Roth_1.Subspace_1
