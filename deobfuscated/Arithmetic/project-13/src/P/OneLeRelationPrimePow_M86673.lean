import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ResidueMeasureTheorem_M77512

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration DisjointConjugateSupports)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

namespace lift_of_scaled_weights

variable {𝒜 : Type}

def germ_linear_substitution (u : ℕ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 → ℤ := fun α => v (.inl α) + u * v (.inr α)

theorem germ_substitution_row_condition (u : ℕ) : matrix_row_condition (germ_linear_substitution (𝒜 := 𝒜) u) := by
  refine ⟨fun v v' => ?_, fun v => ⟨Sum.elim v 0, ?_⟩⟩
  · funext α
    simp only [germ_linear_substitution, Pi.add_apply]
    ring
  · funext α
    simp [germ_linear_substitution]

theorem germ_substitution_constant_family [Fintype 𝒜] {R : Type} [CommRing R] (u : ℕ) (w : 𝒜 → R) :
    weight_map_compatible (germ_linear_substitution u) (fun _ : Unit => w) fun _ : Unit => Sum.elim w fun l => u * w l := by
  refine ⟨germ_substitution_row_condition u, fun _ v => ?_⟩
  simp only [gram_form_eq_quadratic_of_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, germ_linear_substitution,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring

theorem coordinate_data_zero {β : Type} [Fintype β] {V : β → augmented_index_sum} {w : β → ℝ} {I : Finset prime_measure_index}
    (h : DisjointConjugateSupports V w I) : CharZeroCoordinateData V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, weighted_family_self])⟩

end lift_of_scaled_weights

open lift_of_scaled_weights in
theorem finite_number_field_criterion_1 : scaled_weight_lift_of_prime_decomposition := by
  intro arithmetic_bound_condition_2 scale_condition_6 scale_condition_1 height_control finish A n L hL 𝒜 _ _ z z₁ w a u D c h_loc_2816 hu hz hlift
    Z int_109
  obtain ⟨-, -, -, -, -, -, -, finite_measure_condition_holds, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    finite_residue_measure_property, -, -, -, finite_type_condition_holds⟩ := w_arith.E.residue_measure_theorem
  set z₂ : 𝒜 ⊕ 𝒜 → ℝ := Sum.elim z₁ fun α => z α - Real.log u with hz₂
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.hundred_le_u_of_scale_separation.1
  have ten_101 : (100 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    hU.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hcard : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast h_loc_2816.card
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-L.x) ≤ Real.exp (n * L.S.residue_polynomial_1 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [hL.analytic_component_size.2.2.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have h_loc_7596 := hL.analytic_component_size.2.2.1
  have h_le_1152 : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) = 2 * Fintype.card 𝒜 := by
    rw [Fintype.card_sum]; push_cast; ring
  have lie_103 : (0 : ℝ) ≤ L.N := le_trans (Nat.cast_nonneg _) hcard
  have he0 := (Real.exp_pos (n * L.S.residue_polynomial_1 - L.x)).le
  have h_loc_18716 : 20 * (Fintype.card 𝒜 : ℝ) * Real.exp (-L.x) ≤ L.π := by
    have h1 : 20 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
    calc _ ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.residue_polynomial_1 - L.x) :=
          mul_le_mul h1 parabolic_lie_automorphism_exp_of_nilpotent_ad (Real.exp_pos _).le (by positivity)
      _ ≤ L.π := h_loc_7596
  have h_loc_23949 : 2 * (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) * Real.exp (n * L.S.residue_polynomial_1 - L.x) ≤ L.π := by
    refine le_trans ?_ h_loc_7596
    exact mul_le_mul_of_nonneg_right (by nlinarith) he0
  have blo_104 : 0 ≤ L.J := by
    have := hL.size.1
    have : 0 ≤ L.H + L.x := by
      linarith [hL.size.2.2.1, hL.size.2.2.2, (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]
    nlinarith [pow_nonneg (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U) 36]
  have hh : 0 ≤ L.h := by unfold ArithmeticScaleData.h; positivity
  have hε : 0 ≤ L.ε := by unfold ArithmeticScaleData.ε; positivity
  have hμ : 0 ≤ L.μ₁ := le_trans (by positivity) hL.prime_density_constant.2.2.1
  obtain ⟨V, I, -, hV⟩ := finite_measure_condition_holds (∅ : Finset prime_measure_index) z₂
  have hVc : CharZeroCoordinateData V z₂ 0 := coordinate_data_zero hV
  obtain ⟨y, hy, h_loc_4497⟩ := hlift V hVc
  have height_bound_scaled_monomial := height_control V z z₁ u L.x hu (by linarith [hL.size.2.2.1, hL.size.2.2.2,
    (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]) hVc hz
  have happ : cont_diff_at_complex_linear_apply (fun v α => v (.inl α) + u * v (.inr α)) V = cont_diff_at_complex_linear_apply (germ_linear_substitution u) V := rfl
  rw [happ] at height_bound_scaled_monomial
  obtain ⟨g, hg⟩ := finite_type_condition_holds _ Z z _ 0 height_bound_scaled_monomial int_109
  have hoff : uniform_polynomial_criterion (permute_configuration g (cont_diff_at_complex_linear_apply (germ_linear_substitution u) V)) Z L.π := by
    unfold uniform_polynomial_criterion at hg ⊢
    linarith
  have extended_function_family : L.S.Inv_100 V L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := (scale_condition_1 V z₂ L.x hVc).1 L.S h_loc_2816.exi_138 P hP
    exact ⟨E, finite_residue_measure_property _ V E _ _ hE h_loc_23949⟩
  have hrep : L.S.PeriodicSubmodule V (fun _ : Unit => Sum.elim w fun l => u * w l) ((1 : ℝ≥0) • a) y
      (1 * (c * L.ε)) (90 * L.π) (c * L.μ₁) := by
    rw [one_smul, one_mul]
    refine (arithmetic_bound_condition_2 L.S).mono h_loc_4497 le_rfl fun P hP hq => ?_
    exact (scale_condition_6 L.S P V _ a y _ _ hP hq).mab_100 y _ _ (by rw [dist_self, zero_add])
      (by linarith [hL.analytic_component_size.1])
  have hD : A.D y ≤ (1 : ℝ≥0) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [hy.2.2]
  obtain ⟨y', hy', h_arg_3028⟩ :=
    finish L hL V Z (germ_linear_substitution u) _ (fun _ : Unit => w) a y g 1 _ _ _ one_pos
    hy.1 hD hrep extended_function_family (fun α => hVc.1 α) hoff (germ_substitution_constant_family u w)
    (by have := h_loc_2816.card; rw [Fintype.card_sum] at this; omega) h_loc_2816.sum
  refine ⟨y', hy', (arithmetic_bound_condition_2 L.S).mono h_arg_3028 ?_ fun P hP hq => ?_⟩
  · push_cast
    nlinarith
  · refine (scale_condition_6 L.S P Z _ a y' _ _ hP hq).mab_100 y' _ _ ?_ le_rfl
    rw [dist_self, zero_add]
    push_cast
    linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open NumberField Module w_arith.translated_modular_norm

variable {F : Type} [Field F] [NumberField F]

private theorem log_discriminant_nonneg_1 : 0 ≤ log_discriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem log_degree_sq_le_prime_constant : 4 * (1 + Real.log (finrank ℚ F)) ^ 2 ≤ number_field_prime_constant F := by
  have := log_discriminant_nonneg_1 (F := F)
  unfold number_field_prime_constant
  nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

private theorem prime_constant_nonneg : 0 ≤ number_field_prime_constant F :=
  le_trans (by positivity) (log_degree_sq_le_prime_constant (F := F))

private theorem pow_clog_double_succ_le (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (d + 1) ≤ 4 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < d + 1 at h
  omega

private theorem exists_option_finset_embedding {d r : ℕ} (h : d + 1 ≤ 2 ^ r) :
    ∃ e : Option (Fin d) ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option (Fin d) ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem arithmetic_weight_one : lie_hom_of_commutator (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [lie_hom_of_commutator, h]

private theorem arithmetic_weight_zero : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [lie_hom_of_commutator, h]

private theorem house_le_exp_height (x : 𝓞 F) : house (x : F) ≤ Real.exp (lie_hom_of_commutator x) := by
  rw [lie_hom_of_commutator, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem integral_basis_weight_bound {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (hω : SmallIntegralBasis F ω)
    (j : Fin (finrank ℚ F)) : lie_hom_of_commutator (ω j) ≤ number_field_prime_constant F := by
  have hS : 1 ≤ independence_constant F := Real.one_le_exp (by positivity)
  have hD : 1 ≤ Real.exp (log_discriminant F) := Real.one_le_exp log_discriminant_nonneg_1
  calc lie_hom_of_commutator (ω j) ≤ Real.log (independence_constant F * Real.exp (log_discriminant F)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (one_le_mul_of_one_le_of_one_le hS hD) (hω.norm_embedding_le_mul_height_of_ne_zero j))
    _ = 4 * (1 + Real.log (finrank ℚ F)) ^ 2 + log_discriminant F := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, independence_constant, Real.log_exp]
    _ ≤ number_field_prime_constant F := by
        unfold number_field_prime_constant
        nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

theorem number_field_bound_holds : uniformity_condition_5 := by
  intro basis F _ _
  classical
  obtain ⟨ω, hω⟩ := basis F
  have has_matrix_derivative_at_ratio : 0 < finrank ℚ F := finrank_pos
  obtain ⟨e, he⟩ := exists_option_finset_embedding (d := finrank ℚ F) (r := Nat.clog 2 (finrank ℚ F + 1))
    (Nat.le_pow_clog (by norm_num) _)
  let m : Option (Fin (finrank ℚ F)) → 𝓞 F := fun o => o.elim 1 fun j => ω j
  refine ⟨⟨Nat.clog 2 (finrank ℚ F + 1), pow_clog_double_succ_le _ has_matrix_derivative_at_ratio, Function.extend e m 0, ?_, ?_, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · intro I
    by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      cases o with
      | none => exact arithmetic_weight_one.trans_le prime_constant_nonneg
      | some j => exact integral_basis_weight_bound hω j
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, arithmetic_weight_zero]
      exact prime_constant_nonneg
  · intro x
    let c : Option (Fin (finrank ℚ F)) → ℤ := fun o => o.elim 0 fun j => ω.repr x j
    refine ⟨Function.extend e c 0, ?_, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option]
      · simp only [e.injective.extend_apply, c, m, Option.elim, Int.cast_zero, zero_mul, zero_add]
        conv_lhs => rw [← ω.sum_repr x]
        simp [zsmul_eq_mul]
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · rintro rfl
      funext I
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o <;> simp [c]
      · rw [Function.extend_apply' _ _ _ h]
    · intro I
      have hpos : 0 ≤ Real.exp (number_field_prime_constant F + lie_hom_of_commutator x) := (Real.exp_pos _).le
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o with
        | none => simpa [c] using hpos
        | some j =>
          have hS : independence_constant F ≤ Real.exp (number_field_prime_constant F) :=
            Real.exp_le_exp.2 log_degree_sq_le_prime_constant
          calc |((ω.repr x j : ℤ) : ℝ)| ≤ independence_constant F * house (x : F) := hω.abs_repr_le_mul_house x j
            _ ≤ Real.exp (number_field_prime_constant F) * Real.exp (lie_hom_of_commutator x) :=
              mul_le_mul hS (house_le_exp_height x) (house_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (number_field_prime_constant F + lie_hom_of_commutator x) := (Real.exp_add _ _).symm
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end
