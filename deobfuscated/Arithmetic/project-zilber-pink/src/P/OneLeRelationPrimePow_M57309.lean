import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ResidueMeasureTheorem_M77512

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

variable {A : MaskedCoefficientBounds} {n : ℕ} {L : ArithmeticScaleData A n}

private theorem two_le_scale_1 (h : L.ScaleSeparationBounds) : (2 : ℝ) ≤ L.U := by
  have h_loc_18083 : (100 : ℝ) ≤ L.U := by exact_mod_cast h.hundred_le_u_of_scale_separation.1
  linarith

private theorem two_le_scale_pow (h : L.ScaleSeparationBounds) {k : ℕ} (hk : 0 < k) : (2 : ℝ) ≤ (L.U : ℝ) ^ k :=
  (two_le_scale_1 h).trans (le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (two_le_scale_1 h)) hk.ne')

private theorem one_le_relation_prime_pow (h : L.ScaleSeparationBounds) (k : ℕ) : (1 : ℝ) ≤ (L.U : ℝ) ^ k :=
  one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (two_le_scale_1 h))

private theorem eventually_one_le_scale_1 (h : L.ScaleSeparationBounds) : (1 : ℝ) ≤ L.S.lam := (one_le_relation_prime_pow h 30).trans h.lam.1

private theorem scale_parameter_nonneg (h : L.ScaleSeparationBounds) : 0 ≤ L.J := by
  have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg _).trans h.size.2.2.2
  exact (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by linarith [h.size.2.2.1])).trans h.size.1

private theorem height_nonneg_of_separation (h : L.ScaleSeparationBounds) : 0 ≤ L.h :=
  div_nonneg (mul_nonneg (sq_nonneg _) (scale_parameter_nonneg h)) (pow_nonneg (Nat.cast_nonneg _) _)

private theorem top_nonneg_of_scale_separation (h : L.ScaleSeparationBounds) : 0 ≤ L.top :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (scale_parameter_nonneg h)

private theorem mul_height_le_top (h : L.ScaleSeparationBounds) {c : ℕ} (hc : c ≤ L.U) :
    (c : ℝ) * L.h ≤ L.top := by
  have hh : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    div_le_self (mul_nonneg (sq_nonneg _) (scale_parameter_nonneg h)) (one_le_relation_prime_pow h 3)
  calc (c : ℝ) * L.h ≤ L.U * ((L.S.lam : ℝ) ^ 2 * L.J) :=
        mul_le_mul (by exact_mod_cast hc) hh (height_nonneg_of_separation h) (Nat.cast_nonneg _)
    _ = L.top := by rw [ArithmeticScaleData.top]; ring

private theorem subspace_condition_of_probability_action (h : L.ScaleSeparationBounds) {y : A.M.F} {E : ℝ} (hy : A.ProbabilityAction L.ρ E y)
    (hE : E ≤ 2 * L.top) : L.S.wit_100 y := by
  obtain ⟨fin, scaled_pair_sum, hD⟩ := hy
  have hρ : L.ρ ≤ L.S.ThetaAdditionLaw :=
    (Nat.le_mul_of_pos_left _ (pow_pos (by linarith [h.hundred_le_u_of_scale_separation.1]) 15)).trans h.low.1
  have h_loc_21879 : 2 * L.top ≤ L.S.auxiliary_matrix_minor :=
    (mul_le_mul_of_nonneg_right (two_le_scale_pow h (by norm_num : 0 < 16)) (top_nonneg_of_scale_separation h)).trans
      h.low.2.1
  exact ⟨fin, weighted_atlas_transform.is_bounded_integral_filtration.mono scaled_pair_sum hρ, hD.trans (hE.trans h_loc_21879)⟩

private theorem integral_bound_of_scale_separation (h : L.ScaleSeparationBounds) : L.S.scaled_observable_preserves_invariant_tensors ≤ L.h := by
  rcases le_or_gt L.S.c₀ 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (height_nonneg_of_separation h)
  have hR : (1 : ℝ) ≤ L.S.ThetaAdditionLaw := by exact_mod_cast L.S.one_le
  have h_loc_369 : (0 : ℝ) < (L.U : ℝ) ^ 3 := pow_pos (by linarith [two_le_scale_1 h]) 3
  have hsq : (L.S.ThetaAdditionLaw : ℝ) ^ 2 ≤ (L.S.ThetaAdditionLaw : ℝ) ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have h_le_4445 : 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := by
    have := two_le_scale_pow h (by norm_num : 0 < 57)
    calc 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 57 * (L.U : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right this h_loc_369.le
      _ = (L.U : ℝ) ^ 60 := by ring
  have hc₀ : 0 ≤ L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3 := by positivity
  have blo_104 : L.J ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    le_mul_of_one_le_left (scale_parameter_nonneg h) (one_le_pow₀ (eventually_one_le_scale_1 h))
  rw [ArithmeticScaleData.h, le_div_iff₀ h_loc_369, SubobjectIntervalQuotient.scaled_observable_preserves_invariant_tensors]
  calc 2 * L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 2 * (L.U : ℝ) ^ 3
      ≤ 2 * (L.U : ℝ) ^ 3 * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3) := by
        have k : 0 ≤ 2 * L.S.c₀ * (L.U : ℝ) ^ 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsq k]
    _ ≤ (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3) := mul_le_mul_of_nonneg_right h_le_4445 hc₀
    _ ≤ L.J := h.height_margin_inequality
    _ ≤ _ := blo_104

private theorem valuation_comparison_of_local_agreement (h : L.ScaleSeparationBounds) : L.S.trdeg_of_independent_coordinate_polynomials ≤ L.ε / 2 := by
  have h_loc_1829 : (0 : ℝ) < (L.U : ℝ) ^ 5 := pow_pos (by linarith [two_le_scale_1 h]) 5
  have h2 : 2 ≤ L.ε := by
    rw [ArithmeticScaleData.ε, le_div_iff₀ h_loc_1829]
    calc 2 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (two_le_scale_pow h (by norm_num)) h_loc_1829.le
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := h.lam.1
  linarith [h.low.2.2.1]

private theorem auxiliary_power_bound (h : L.ScaleSeparationBounds) (h0 : 0 ≤ L.S.prime_density_constant) : L.S.prime_density_constant ≤ L.μ₁ :=
  (le_mul_of_one_le_left h0 (one_le_relation_prime_pow h 15)).trans h.prime_density_constant.1

private theorem scale_separation_exp_le (h : L.ScaleSeparationBounds) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (n * L.S.residue_polynomial_1 - L.x) ≤ L.π := by
  have hk' : (k : ℝ) ≤ L.N := by exact_mod_cast hk
  have he := (Real.exp_pos (n * L.S.residue_polynomial_1 - L.x)).le
  calc 2 * (k : ℝ) * Real.exp (n * L.S.residue_polynomial_1 - L.x)
      ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.residue_polynomial_1 - L.x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (two_le_scale_pow h (by norm_num)) hk' (Nat.cast_nonneg _)
          (pow_nonneg (Nat.cast_nonneg _) _)) he
    _ ≤ L.π := h.analytic_component_size.2.2.1

private theorem lower_bound_of_scale_separation (h : L.ScaleSeparationBounds) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (-L.x) ≤ L.π := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) (scale_separation_exp_le h hk)
  have : 0 ≤ (n : ℝ) * L.S.residue_polynomial_1 := mul_nonneg (Nat.cast_nonneg _) h.analytic_component_size.2.2.2.1
  linarith

theorem number_field_norm_bound_3 : prime_splitting_of_height_transfer := by
  intro arithmetic_bound_condition_2 transfer scale_condition_1 scale_condition_2 finish A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' _ _ _ _
    z z' w w' a a' D D' c c' hD hD' ok lift lift' Z int_109
  have K := arithmetic_bound_condition_2 L.S
  have h_loc_19892 : CharZeroCoordinateData (Z ∘ Sum.inl) z 0 := w_arith.E.residue_measure_theorem.1 Z _ 0 int_109 .inl
  have h_loc_16137 : CharZeroCoordinateData (Z ∘ Sum.inr) z' 0 := w_arith.E.residue_measure_theorem.1 Z _ 0 int_109 .inr
  obtain ⟨y₁, obj₁, h_arg_14608⟩ := lift _ h_loc_19892
  obtain ⟨y₂, obj₂, h_arg_11597⟩ := lift' _ h_loc_16137
  have hc : (c : ℝ) + c' ≤ L.U := by exact_mod_cast ok.lie_102
  have hc₁ : c ≤ L.U := (Nat.le_add_right c c').trans ok.lie_102
  have hc₂ : c' ≤ L.U := (Nat.le_add_left c' c).trans ok.lie_102
  have ht := ok.ht
  have h_loc_11668 : L.S.wit_100 y₁ := subspace_condition_of_probability_action hL obj₁ (by linarith [mul_height_le_top hL hc₁])
  have h_loc_18687 : L.S.wit_100 y₂ := subspace_condition_of_probability_action hL obj₂ (by linarith [mul_height_le_top hL hc₂])
  obtain ⟨h_arg_4972, h_arg_10974, h_arg_9238⟩ := transfer L.S y₁ y₂ h_loc_11668 h_loc_18687
  have rep : L.S.PeriodicSubmodule Z (block_sum_weights w w') (sum_weights a a') (y₁ ⊞₂ y₂)
      (c * L.ε + c' * L.ε + L.S.trdeg_of_independent_coordinate_polynomials) (90 * L.π) (c * L.μ₁ + c' * L.μ₁ + L.S.prime_density_constant) := by
    refine K.mono (K.and (K.and h_arg_14608 h_arg_11597) h_arg_9238) le_rfl fun P hP hq => ?_
    obtain ⟨⟨r₁, r₂⟩, -, t, -⟩ := hq
    have r := scale_condition_2 L.S P (Z ∘ Sum.inl) (Z ∘ Sum.inr) w w' a a' y₁ y₂ _ _ _ _ hP
      (fun α => int_109.1 _) (fun α => int_109.1 _) r₁ r₂ t
    rw [Sum.elim_comp_inl_inr] at r
    obtain ⟨fr, mab_100⟩ := r
    refine ⟨fr, fun E hE => mab_100 E ?_⟩
    obtain ⟨u, valuation_bound_polynomial_eval⟩ := hE
    exact ⟨u, valuation_bound_polynomial_eval.trans (by linarith [hL.analytic_component_size.1])⟩
  have pro_100 : L.S.Inv_100 Z L.π := by
    intro P hP
    obtain ⟨E, u, valuation_bound_polynomial_eval⟩ := (scale_condition_1 Z _ L.x int_109).1 L.S ok.exi_138 P hP
    exact ⟨E, u, valuation_bound_polynomial_eval.trans (scale_separation_exp_le hL ok.card)⟩
  obtain ⟨g, hg⟩ := (scale_condition_1 Z _ L.x int_109).2 ∅ (fun _ _ => 0) (fun _ => by intro _ _ _; rfl)
    (fun _ _ _ => rfl) fun _ _ _ => by simpa using (Real.exp_pos _).le
  have e : cont_diff_at_complex_linear_apply (fun v => v + (fun _ _ => (0 : ℤ)) v) Z = Z := by
    funext β ω
    simp [cont_diff_at_complex_linear_apply]
  rw [e] at hg
  have off : uniform_polynomial_criterion (permute_configuration g (cont_diff_at_complex_linear_apply id Z)) Z L.π := le_trans hg (lower_bound_of_scale_separation hL ok.card)
  have h_le_3096 : A.D (y₁ ⊞₂ y₂) ≤ ((1 : ℝ≥0) : ℝ) * (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h) := by
    obtain ⟨-, -, d₁⟩ := obj₁
    obtain ⟨-, -, d₂⟩ := obj₂
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [integral_bound_of_scale_separation hL]
  obtain ⟨integrable_point_shift_base, -, -⟩ := obj₁
  obtain ⟨integrable_base_shift_point, -, -⟩ := obj₂
  obtain ⟨y, h_arg_13820, h_arg_1456⟩ := finish L hL Z Z id (block_sum_weights w w') (block_sum_weights w w')
    (sum_weights a a') (y₁ ⊞₂ y₂) g 1 (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h)
    (c * L.ε + c' * L.ε + L.S.trdeg_of_independent_coordinate_polynomials) (c * L.μ₁ + c' * L.μ₁ + L.S.prime_density_constant)
    one_pos (integrable_point_shift_base.box integrable_base_shift_point) h_le_3096 (by rw [one_smul, NNReal.coe_one, one_mul]; exact rep) pro_100 int_109.1 off
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y, h_arg_13820, K.mono h_arg_1456 (by push_cast; linarith [auxiliary_power_bound hL h_arg_10974]) fun P _ hq => ?_⟩
  obtain ⟨fr, mab_100⟩ := hq
  exact ⟨fr, fun E hE => (mab_100 E hE).trans (by push_cast; linarith [valuation_comparison_of_local_agreement hL])⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
