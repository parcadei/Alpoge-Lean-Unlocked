import Mathlib
import P.AnalyticLocalSection_M21610
import P.ExistsCommonPolynomialDenominator_M63649
import P.PolynomialContinuityConditionHolds_M11101
import P.PrescribedLocalFactors_M31547
import P.SiegelLocusEstimate_M98298
import P.ReducedPeriodMatrixMonotone_M57080
import P.GermValueMul_M71076
import P.OneMatrixAction_M96409
import P.HalfPlaneMaximumBound_M93552
import P.BaseEstimateOfNormTransform_M32180
import P.WittConditionEliminant_M11106

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex
variable {g : ℕ}

private lemma germ_value_mul (a b : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (a * b) = exists_derivation_over_algebraic_extension a * exists_derivation_over_algebraic_extension b := by
  simp only [exists_derivation_over_algebraic_extension]
  exact Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma extension_map_one : exists_derivation_over_algebraic_extension (1 : upper_half_plane_relation g ℤ) = 1 := by
  simp [exists_derivation_over_algebraic_extension]

private lemma matrix_mul_action_eq_comp_apply (a b : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (a * b).1 τ = arithmeticAction_1 a.1 (arithmeticAction_1 b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := nondegenerate_matrix_conditions_hold g
  rw [h1, h1, h1, Submonoid.coe_mul, germ_value_mul]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1

private lemma matrix_action_mem_of_maps_le (a : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : arithmeticAction_1 a.1 τ ∈ exi_130 g := by
  obtain ⟨h1, h2, -, h4⟩ := nondegenerate_matrix_conditions_hold g
  rw [h1]
  exact ((h4 _ (h2 a).1).2 τ hτ).1

private lemma one_matrix_action {τ : WittCoordinateLift g} : arithmeticAction_1 (1 : GermExpressionBound g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := nondegenerate_matrix_conditions_hold g
  rw [h1, OneMemClass.coe_one, extension_map_one]
  exact (h3 τ).1

private lemma inverse_arithmetic_action (a : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : arithmeticAction_1 a⁻¹.1 (arithmeticAction_1 a.1 τ) = τ := by
  rw [← matrix_mul_action_eq_comp_apply _ _ hτ, inv_mul_cancel, one_matrix_action]

private lemma arithmetic_action_inv_cancel (a : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : arithmeticAction_1 a.1 (arithmeticAction_1 a⁻¹.1 τ) = τ := by
  rw [← matrix_mul_action_eq_comp_apply _ _ hτ, mul_inv_cancel, one_matrix_action]

private lemma arithmetic_action_continuous_on (a : GermExpressionBound g) : ContinuousOn (arithmeticAction_1 a.1) (exi_130 g) := by
  obtain ⟨h1, h2, -, h4⟩ := nondegenerate_matrix_conditions_hold g
  rw [show arithmeticAction_1 a.1 = upper_half_plane_action (exists_derivation_over_algebraic_extension a.1) from funext (h1 a.1)]
  exact (h4 _ (h2 a).1).1

private lemma witt_scale_affine_shift (σ : WittCoordinateLift g) (S : Matrix (Fin g) (Fin g) ℝ) (z : ℂ)
    (B : Matrix (Fin g) (Fin g) ℤ) :
    witt_lift_scale (σ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ)) = witt_lift_scale σ + z.im * S.trace := by
  simp [witt_lift_scale, Matrix.trace, Finset.sum_add_distrib, Finset.mul_sum]

private lemma exponential_decay_power_bound {δ C₁ η t τS : ℝ} (m k : ℕ) (hδ : 0 < δ) (hC : δ ≤ C₁) (hη : 0 < η)
    (ht : Real.log (4 * (C₁ / δ) ^ (2 * (m + 1))) / (δ * η ^ 2) ≤ t) (hS : η * t ≤ τS) :
    C₁ ^ (2 * (m * (k + 1) + k)) * Real.exp (-(δ * (k + 1) * τS * η)) ≤
      δ ^ (2 * (m * (k + 1) + k)) / 4 := by
  set q := C₁ / δ with hq
  have tangent_size_one_of_height_axioms : 1 ≤ q := by rw [hq, le_div_iff₀ hδ]; linarith
  set a := q ^ (2 * (m + 1)) with ha
  have harnack_imaginary_part : 1 ≤ a := one_le_pow₀ tangent_size_one_of_height_axioms
  have hC₁ : C₁ = δ * q := by rw [hq]; field_simp
  have exh_100 : (k + 1 : ℝ) * Real.log (4 * a) ≤ δ * (k + 1) * τS * η := by
    have h1 : Real.log (4 * a) ≤ δ * η ^ 2 * t := by
      rw [div_le_iff₀ (by positivity)] at ht; linarith
    have h2 : δ * η ^ 2 * t ≤ δ * η * τS := by
      have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ δ * η)
      nlinarith
    have h3 : (0 : ℝ) ≤ k + 1 := by positivity
    nlinarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-(δ * (k + 1) * τS * η)) ≤ ((4 * a) ^ (k + 1))⁻¹ := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 * a), ← Real.exp_nat_mul, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have ten_101 : q ^ (2 * (m * (k + 1) + k)) ≤ a ^ (k + 1) := by
    rw [ha, ← pow_mul]
    exact pow_le_pow_right₀ tangent_size_one_of_height_axioms (by nlinarith)
  rw [hC₁, mul_pow]
  have h_le_1979 : 0 < δ ^ (2 * (m * (k + 1) + k)) := by positivity
  calc δ ^ (2 * (m * (k + 1) + k)) * q ^ (2 * (m * (k + 1) + k)) *
        Real.exp (-(δ * (k + 1) * τS * η))
      ≤ δ ^ (2 * (m * (k + 1) + k)) * a ^ (k + 1) * ((4 * a) ^ (k + 1))⁻¹ := by
        gcongr
    _ = δ ^ (2 * (m * (k + 1) + k)) * (1 / 4) ^ (k + 1) := by
        have : a ^ (k + 1) ≠ 0 := by positivity
        rw [mul_pow, one_div, inv_pow]
        field_simp
    _ ≤ δ ^ (2 * (m * (k + 1) + k)) * (1 / 4) :=
        mul_le_mul_of_nonneg_left (pow_le_of_le_one (by norm_num) (by norm_num) (by omega)) h_le_1979.le
    _ = δ ^ (2 * (m * (k + 1) + k)) / 4 := by ring

private lemma normalized_coordinate_power_bound {D X Y weight_sequence_coordinate padic_matrix_condition SeparatingPolynomialData : ℝ} (m k : ℕ) (hD : 0 < D) (h_loc_6472 : 0 ≤ weight_sequence_coordinate)
    (hN : padic_matrix_condition ^ 2 = D * Y ^ 2) (hU : weight_sequence_coordinate ≤ SeparatingPolynomialData * padic_matrix_condition ^ k) :
    (D ^ m * X ^ 2) ^ (k + 1) * weight_sequence_coordinate ^ 2 / D ^ (m * (k + 1) + k) ≤ (X ^ 2) ^ (k + 1) * SeparatingPolynomialData ^ 2 * (Y ^ 2) ^ k := by
  have double_le_scaled_pow : weight_sequence_coordinate ^ 2 ≤ SeparatingPolynomialData ^ 2 * (D ^ k * (Y ^ 2) ^ k) := by
    calc weight_sequence_coordinate ^ 2 ≤ (SeparatingPolynomialData * padic_matrix_condition ^ k) ^ 2 := pow_le_pow_left₀ h_loc_6472 hU 2
      _ = SeparatingPolynomialData ^ 2 * (padic_matrix_condition ^ 2) ^ k := by ring
      _ = SeparatingPolynomialData ^ 2 * (D ^ k * (Y ^ 2) ^ k) := by rw [hN, mul_pow]
  rw [div_le_iff₀ (by positivity)]
  calc (D ^ m * X ^ 2) ^ (k + 1) * weight_sequence_coordinate ^ 2 ≤ (D ^ m * X ^ 2) ^ (k + 1) * (SeparatingPolynomialData ^ 2 * (D ^ k * (Y ^ 2) ^ k)) :=
        mul_le_mul_of_nonneg_left double_le_scaled_pow (by positivity)
    _ = (X ^ 2) ^ (k + 1) * SeparatingPolynomialData ^ 2 * (Y ^ 2) ^ k * D ^ (m * (k + 1) + k) := by ring

private lemma normalized_analytic_weight_bound {D Y analytic_weight_condition_1 padic_matrix_condition s : ℝ} (n : ℕ) (hD : 0 < D) (hF : 0 ≤ analytic_weight_condition_1)
    (hN : padic_matrix_condition ^ 2 = D * Y ^ 2) (h_ne_zero_193 : analytic_weight_condition_1 ≤ s * padic_matrix_condition ^ n) : analytic_weight_condition_1 ^ 2 / D ^ n ≤ s ^ 2 * (Y ^ 2) ^ n := by
  rw [div_le_iff₀ (by positivity)]
  calc analytic_weight_condition_1 ^ 2 ≤ (s * padic_matrix_condition ^ n) ^ 2 := pow_le_pow_left₀ hF h_ne_zero_193 2
    _ = s ^ 2 * (padic_matrix_condition ^ 2) ^ n := by ring
    _ = s ^ 2 * (Y ^ 2) ^ n * D ^ n := by rw [hN, mul_pow]; ring

private lemma analytic_weight_decay {D Y analytic_weight_condition_1 padic_matrix_condition s δ : ℝ} (n : ℕ) (hD : 0 < D) (hN : padic_matrix_condition ^ 2 = D * Y ^ 2)
    (hδ : 0 ≤ δ) (hY : δ ≤ Y) (hs : 0 ≤ s) (hF : 0 ≤ analytic_weight_condition_1) (h_loc_15339 : 0 ≤ padic_matrix_condition)
    (h : analytic_weight_condition_1 ^ 2 / D ^ n ≤ s ^ 2 * (δ ^ (2 * n) / 4)) : analytic_weight_condition_1 ≤ s / 2 * padic_matrix_condition ^ n := by
  rw [div_le_iff₀ (by positivity)] at h
  have h1 : δ ^ (2 * n) ≤ (Y ^ 2) ^ n := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hδ hY 2) n
  have h2 : analytic_weight_condition_1 ^ 2 ≤ (s / 2 * padic_matrix_condition ^ n) ^ 2 := by
    calc analytic_weight_condition_1 ^ 2 ≤ s ^ 2 * (δ ^ (2 * n) / 4) * D ^ n := h
      _ ≤ s ^ 2 * ((Y ^ 2) ^ n / 4) * D ^ n := by gcongr
      _ = (s / 2) ^ 2 * (padic_matrix_condition ^ 2) ^ n := by rw [hN, mul_pow]; ring
      _ = (s / 2 * padic_matrix_condition ^ n) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ hF (by positivity) two_ne_zero).1 h2

private theorem period_evaluation_uniform_bound {M : ℕ} {c' η : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}
    (hB : Base g M c' 𝒯) (h7 : ∀ γ : GermExpressionBound g, ∀ τ ∈ exi_130 g,
      ‖number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ)‖ ^ 2 = ‖(den γ.1 τ).det‖ * ‖number_field_evaluation_estimate M τ‖ ^ 2)
    (hη : 0 < η) {T : Finset (FiniteRelationWitnesses g M)} (hT : T ∈ 𝒯) :
    ∃ R₀ : ℝ, ∀ (γ : GermExpressionBound g) (σ : WittCoordinateLift g) (S : Matrix (Fin g) (Fin g) ℝ), R₀ ≤ witt_lift_scale σ →
      η * witt_lift_scale σ ≤ S.trace →
      (∀ z : ℂ, -η ≤ z.im → ∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧
        Med_100 c' (σ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ))) →
      ∀ (k : ℕ) (u : WittCoordinateLift g → ℂ) (s : ℝ), InvariantPeriodFunction M k u → 0 ≤ s →
      (∀ z : ℂ, -η ≤ z.im →
        ‖exists_bounded_eliminant_of_invariant_family M T (arithmeticAction_1 γ.1 (σ + z • S.map ofReal)) ^ (k + 1) * u (arithmeticAction_1 γ.1 (σ + z • S.map ofReal))‖ ≤
          s * ‖number_field_evaluation_estimate M (arithmeticAction_1 γ.1 (σ + z • S.map ofReal))‖ ^ (4 ^ g * (k + 1) + k)) →
      ‖exists_bounded_eliminant_of_invariant_family M T (arithmeticAction_1 γ.1 σ) ^ (k + 1) * u (arithmeticAction_1 γ.1 σ)‖ ≤
        s / 2 * ‖number_field_evaluation_estimate M (arithmeticAction_1 γ.1 σ)‖ ^ (4 ^ g * (k + 1) + k) := by
  obtain ⟨C, δ, hδ, h_mem_1416⟩ := hB.decay
  refine ⟨Real.log (4 * (max C δ / δ) ^ (2 * (4 ^ g + 1))) / (δ * η ^ 2), ?_⟩
  intro γ σ S hR hS h_mem_2089 k u s hu hs noe_100
  set C₁ := max C δ with hC₁
  have h_le_1863 : 0 < C₁ := hδ.trans_le (le_max_right _ _)
  obtain ⟨h_le_2529, h_arg_9195, -, h_arg_10057⟩ := nondegenerate_matrix_conditions_hold g
  have hact : ∀ τ ∈ exi_130 g, arithmeticAction_1 γ.1 τ ∈ exi_130 g := by
    intro τ hτ; rw [h_le_2529]; exact ((h_arg_10057 _ (h_arg_9195 γ).1).2 τ hτ).1
  obtain ⟨SeparatingPolynomialData, h_loc_20016⟩ := hu.bdd
  set n := 4 ^ g * (k + 1) + k with hn
  set lam : ℝ := δ * (k + 1) * S.trace with homogeneous_pred
  have h_loc_7532 : ∀ z : ℂ, -η ≤ z.im → σ + z • S.map ofReal ∈ exi_130 g := fun z hz => by
    obtain ⟨B, hBs, h_subset_119⟩ := h_mem_2089 z hz
    exact (FiniteMinor.mem_polynomial_cone_cast_iff _ hBs).1 h_subset_119.1
  have has_matrix_derivative_at_ratio : ∀ z : ℂ, -η ≤ z.im → (den γ.1 (σ + z • S.map ofReal)).det ≠ 0 :=
    fun z hz => ((h_arg_9195 γ).2 _ (h_loc_7532 z hz)).1
  obtain ⟨T', hT', h_loc_15538⟩ := FiniteMinor.norm_sq_eliminant_eq_det_pow hB hT γ
  have h_loc_21932 : ∀ z : ℂ, -η ≤ z.im → ‖number_field_evaluation_estimate M (σ + z • S.map ofReal)‖ ≤ C₁ := by
    intro z hz
    obtain ⟨B, hBs, h_subset_119⟩ := h_mem_2089 z hz
    obtain ⟨_, _, hn'⟩ := FiniteMinor.base_estimate_of_norm_transform lie_comparison_witness hB h7 hBs hT'
    rw [(hn' _ (h_loc_7532 z hz)).2]
    exact (pi_norm_le_iff_of_nonneg h_le_1863.le).2 fun i => ((h_mem_1416 _ h_subset_119).2.1 i).trans (le_max_left _ _)
  have h_loc_11032 : ∀ z : ℂ, -η ≤ z.im → ‖exists_bounded_eliminant_of_invariant_family M T' (σ + z • S.map ofReal)‖ ≤
      C₁ * Real.exp (-(δ * (witt_lift_scale σ + z.im * S.trace))) := by
    intro z hz
    obtain ⟨B, hBs, h_subset_119⟩ := h_mem_2089 z hz
    obtain ⟨T'', hT'', hn'⟩ := FiniteMinor.base_estimate_of_norm_transform lie_comparison_witness hB h7 hBs hT'
    rw [(hn' _ (h_loc_7532 z hz)).1, ← witt_scale_affine_shift σ S z B]
    exact ((h_mem_1416 _ h_subset_119).2.2 T'' hT'').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h0 : σ + (0 : ℂ) • S.map ofReal = σ := by simp
  have hlt_103 : -η ≤ (0 : ℂ).im := by simp; linarith
  have hei_109 : δ ≤ ‖number_field_evaluation_estimate M σ‖ := by
    obtain ⟨B, hBs, h_subset_119⟩ := h_mem_2089 0 hlt_103
    obtain ⟨_, _, hn'⟩ := FiniteMinor.base_estimate_of_norm_transform lie_comparison_witness hB h7 hBs hT'
    rw [h0] at h_subset_119
    have hs0 := h_loc_7532 0 hlt_103
    rw [h0] at hs0
    rw [(hn' σ hs0).2]
    obtain ⟨i, hi⟩ := (h_mem_1416 _ h_subset_119).1
    exact hi.trans (norm_le_pi_norm _ i)
  have hf : witt_function_condition (fun τ => exists_bounded_eliminant_of_invariant_family M T τ ^ (k + 1) * u τ) :=
    MatrixDerivative.witt_function_mul (MatrixDerivative.witt_condition_pow (MatrixDerivative.witt_condition_eliminant hB T) (k + 1))
      hu.integral_of_derivation_valuation_bounds
  set Φ : ℂ → ℂ := fun z => (exists_bounded_eliminant_of_invariant_family M T (arithmeticAction_1 γ.1 (σ + z • S.map ofReal)) ^ (k + 1) *
      u (arithmeticAction_1 γ.1 (σ + z • S.map ofReal))) ^ 2 / (den γ.1 (σ + z • S.map ofReal)).det ^ n *
      exp (-2 * I * lam * z) with hΦ
  have hdiff : ∀ z : ℂ, -(η / 2) ≤ z.im → DifferentiableAt ℂ Φ z := by
    intro z hz
    have exi_115 : ∀ᶠ w in nhds z, σ + w • S.map ofReal ∈ exi_130 g :=
      Filter.eventually_of_mem
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show -η < z.im by linarith))
        fun w hw => h_loc_7532 w (le_of_lt hw)
    have h1 := MatrixDerivative.differentiable_at_action_affine_line nondegenerate_matrix_conditions_hold γ σ (S.map ofReal) hf exi_115
    have h2 := MatrixDerivative.differentiable_den_det γ.1 σ (S.map ofReal) z
    exact ((h1.pow 2).div (h2.pow n) (pow_ne_zero _ (has_matrix_derivative_at_ratio z (by linarith)))).mul (by fun_prop)
  have hnorm : ∀ z : ℂ, ‖Φ z‖ = ‖exists_bounded_eliminant_of_invariant_family M T (arithmeticAction_1 γ.1 (σ + z • S.map ofReal)) ^ (k + 1) *
      u (arithmeticAction_1 γ.1 (σ + z • S.map ofReal))‖ ^ 2 / ‖(den γ.1 (σ + z • S.map ofReal)).det‖ ^ n *
      Real.exp (2 * lam * z.im) := by
    intro z
    rw [hΦ, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re, Complex.mul_im]
  have hsplit : ∀ z : ℂ, -η ≤ z.im →
      ‖exists_bounded_eliminant_of_invariant_family M T (arithmeticAction_1 γ.1 (σ + z • S.map ofReal)) ^ (k + 1) * u (arithmeticAction_1 γ.1 (σ + z • S.map ofReal))‖ ^ 2 /
        ‖(den γ.1 (σ + z • S.map ofReal)).det‖ ^ n ≤
      (‖exists_bounded_eliminant_of_invariant_family M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) * max SeparatingPolynomialData 0 ^ 2 *
        (‖number_field_evaluation_estimate M (σ + z • S.map ofReal)‖ ^ 2) ^ k := by
    intro z hz
    have hD : 0 < ‖(den γ.1 (σ + z • S.map ofReal)).det‖ := norm_pos_iff.2 (has_matrix_derivative_at_ratio z hz)
    have hU : ‖u (arithmeticAction_1 γ.1 (σ + z • S.map ofReal))‖ ≤
        max SeparatingPolynomialData 0 * ‖number_field_evaluation_estimate M (arithmeticAction_1 γ.1 (σ + z • S.map ofReal))‖ ^ k :=
      (h_loc_20016 _ (hact _ (h_loc_7532 z hz))).trans
        (mul_le_mul_of_nonneg_right (le_max_left SeparatingPolynomialData 0) (pow_nonneg (norm_nonneg _) _))
    have := normalized_coordinate_power_bound (X := ‖exists_bounded_eliminant_of_invariant_family M T' (σ + z • S.map ofReal)‖) (4 ^ g) k hD (norm_nonneg _)
      (h7 γ _ (h_loc_7532 z hz)) hU
    rw [← h_loc_15538 _ (h_loc_7532 z hz)] at this
    rw [norm_mul, norm_pow, show ∀ a b : ℝ, (a ^ (k + 1) * b) ^ 2 = (a ^ 2) ^ (k + 1) * b ^ 2 from
      fun a b => by ring]
    exact this
  have hA : ∀ z : ℂ, -(η / 2) ≤ z.im → ‖Φ z‖ ≤
      (C₁ ^ 2) ^ (k + 1) * Real.exp (-(2 * δ * (k + 1) * witt_lift_scale σ)) * max SeparatingPolynomialData 0 ^ 2 * (C₁ ^ 2) ^ k := by
    intro z hz
    have hz' : -η ≤ z.im := by linarith
    have hE : (Real.exp (-(δ * (witt_lift_scale σ + z.im * S.trace))) ^ 2) ^ (k + 1) *
        Real.exp (2 * lam * z.im) = Real.exp (-(2 * δ * (k + 1) * witt_lift_scale σ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; rw [homogeneous_pred]; push_cast; ring
    rw [hnorm]
    calc _ ≤ (‖exists_bounded_eliminant_of_invariant_family M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) * max SeparatingPolynomialData 0 ^ 2 *
          (‖number_field_evaluation_estimate M (σ + z • S.map ofReal)‖ ^ 2) ^ k * Real.exp (2 * lam * z.im) :=
          mul_le_mul_of_nonneg_right (hsplit z hz') (Real.exp_pos _).le
      _ ≤ ((C₁ * Real.exp (-(δ * (witt_lift_scale σ + z.im * S.trace)))) ^ 2) ^ (k + 1) * max SeparatingPolynomialData 0 ^ 2 *
          (C₁ ^ 2) ^ k * Real.exp (2 * lam * z.im) := by
          have hX : (‖exists_bounded_eliminant_of_invariant_family M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) ≤
              ((C₁ * Real.exp (-(δ * (witt_lift_scale σ + z.im * S.trace)))) ^ 2) ^ (k + 1) :=
            pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (h_loc_11032 z hz') 2) _
          have hY : (‖number_field_evaluation_estimate M (σ + z • S.map ofReal)‖ ^ 2) ^ k ≤ (C₁ ^ 2) ^ k :=
            pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (h_loc_21932 z hz') 2) _
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hX (sq_nonneg _))
            hY (pow_nonneg (sq_nonneg _) _) (mul_nonneg (pow_nonneg (sq_nonneg _) _) (sq_nonneg _)))
            (Real.exp_pos _).le
      _ = (C₁ ^ 2) ^ (k + 1) * ((Real.exp (-(δ * (witt_lift_scale σ + z.im * S.trace))) ^ 2) ^ (k + 1) *
          Real.exp (2 * lam * z.im)) * max SeparatingPolynomialData 0 ^ 2 * (C₁ ^ 2) ^ k := by ring
      _ = (C₁ ^ 2) ^ (k + 1) * Real.exp (-(2 * δ * (k + 1) * witt_lift_scale σ)) * max SeparatingPolynomialData 0 ^ 2 *
          (C₁ ^ 2) ^ k := by rw [hE]
  have h_le_937 : ∀ x : ℝ, ‖Φ ((x : ℂ) - ((η / 2 : ℝ) : ℂ) * I)‖ ≤
      s ^ 2 * C₁ ^ (2 * n) * Real.exp (-(lam * η)) := by
    intro x
    set z : ℂ := (x : ℂ) - ((η / 2 : ℝ) : ℂ) * I
    have hzi : z.im = -(η / 2) := by simp [z]
    have hz' : -η ≤ z.im := by rw [hzi]; linarith
    have hD : 0 < ‖(den γ.1 (σ + z • S.map ofReal)).det‖ := norm_pos_iff.2 (has_matrix_derivative_at_ratio z hz')
    have he := normalized_analytic_weight_bound n hD (norm_nonneg _) (h7 γ _ (h_loc_7532 z hz')) (noe_100 z hz')
    rw [hnorm, hzi, show 2 * lam * -(η / 2) = -(lam * η) by ring]
    refine mul_le_mul_of_nonneg_right (he.trans ?_) (Real.exp_pos _).le
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (h_loc_21932 z hz') 2) n) (sq_nonneg s)
  have hPL := BoundaryDifferentiability.half_plane_maximum_bound (F := Φ) (by positivity) hdiff hA h_le_937
  rw [hnorm 0, h0] at hPL
  simp only [Complex.zero_im, mul_zero, Real.exp_zero, mul_one] at hPL
  have h_loc_4271 := exponential_decay_power_bound (4 ^ g) k hδ (le_max_right C δ) hη hR hS
  have hD0 : 0 < ‖(den γ.1 σ).det‖ := by
    have := has_matrix_derivative_at_ratio 0 hlt_103; rw [h0] at this; exact norm_pos_iff.2 this
  have hs0 := h_loc_7532 0 hlt_103
  rw [h0] at hs0
  refine analytic_weight_decay n hD0 (h7 γ σ hs0) hδ.le hei_109 hs (norm_nonneg _) (norm_nonneg _) (hPL.trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [homogeneous_pred]; exact h_loc_4271) (sq_nonneg s)

theorem elliptic_differential_independence_1 : differential_independence_3 := by
  intro g M 𝒯 hL 𝔩 τ₀ hN T hT
  obtain ⟨-, -, c, c', η, hc', hcc, hη, h_loc_10644, h_arg_5662, hB⟩ := id hL
  have hc : 0 < c := hc'.trans_le hcc
  obtain ⟨-, -, hfin, -, -, -, h7, -⟩ := binary_map_spec g M 𝒯 hL
  set W := analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ with hW
  have hWs : W ⊆ exi_130 g := fun τ hτ => hτ.1
  have h_finite_85 : (perturbed_intersection_bound W {τ | Med_100 c τ}).Finite := multivariate_polynomial_condition_holds_4 g c 𝔩 τ₀ hc hN
  have int_109 : ∀ Z ∈ perturbed_intersection_bound W {τ | Med_100 c τ}, ∃ (h_arg_6425 : Lie g) (τ' : WittCoordinateLift g), lie_subspace_compatible h_arg_6425 τ' ∧ Z = analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ' := by
    rintro Z ⟨⟨γ, rfl⟩, -⟩
    obtain ⟨h_le_2529, h_arg_9195, -, -⟩ := nondegenerate_matrix_conditions_hold g
    obtain ⟨h_arg_11004, -, h_arg_12840⟩ := continuous_polynomial_condition_holds_1 g (exists_derivation_over_algebraic_extension γ.1) (h_arg_9195 γ).1
    obtain ⟨h_arg_6425, h_arg_7765⟩ := h_arg_11004 𝔩
    obtain ⟨h_loc_12790, -, -, h_loc_2541, -⟩ := (h_arg_12840 𝔩 h_arg_6425 h_arg_7765).2.2 τ₀ hN.1
    refine ⟨h_arg_6425, _, h_loc_12790 hN, ?_⟩
    rw [show arithmeticAction_1 γ.1 = upper_half_plane_action (exists_derivation_over_algebraic_extension γ.1) from funext (h_le_2529 γ.1), h_loc_2541]
  choose! h_arg_4747 h_arg_46 h_loc_11407 h_loc_625 using int_109
  choose configuration_set h_loc_22674 using fun Z : Set (WittCoordinateLift g) => h_arg_5662 (derivation_residue_set (h_arg_4747 Z)) (complex_of_rooted_direction_system (h_arg_46 Z))
  obtain ⟨R₁, hR₁⟩ := (h_finite_85.image configuration_set).bddAbove
  obtain ⟨R₀, hR₀⟩ := period_evaluation_uniform_bound hB h7 hη hT
  set R := max R₀ R₁
  set is_admissible_complex_vector := {τ : WittCoordinateLift g | Med_100 c τ ∧ witt_lift_scale τ ≤ R}
  have hKc : IsCompact is_admissible_complex_vector := (lie_comparison_witness g).2.2.1 c R hc
  have h_loc_12289 : ∀ Z ∈ perturbed_intersection_bound W {τ | Med_100 c τ}, IsCompact (Z ∩ is_admissible_complex_vector) := by
    intro Z int_109
    refine hKc.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_) Set.inter_subset_right
    have hxK : x ∈ is_admissible_complex_vector := hKc.isClosed.closure_subset (closure_mono Set.inter_subset_right hx)
    refine ⟨?_, hxK⟩
    have hx' := closure_mono Set.inter_subset_left hx
    rw [h_loc_625 Z int_109] at hx' ⊢
    exact (polynomial_continuity_condition_holds_3 g _ _ (h_loc_11407 Z int_109)).2.2.1 x hxK.1.1 hx'
  have : Finite (GermExpressionBound g ⧸ trace_span_of_paired_scalars g M) := Subgroup.finite_quotient_of_finiteIndex
  have h_mem_2091 : ∀ (Z : Set (WittCoordinateLift g)) (q : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M), ∃ x : GermExpressionBound g,
      (∃ y : GermExpressionBound g, arithmeticAction_1 y.1 '' W = Z ∧ (y : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M) = q) →
        arithmeticAction_1 x.1 '' W = Z ∧ (x : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M) = q := by
    intro Z q
    by_cases h : ∃ y : GermExpressionBound g, arithmeticAction_1 y.1 '' W = Z ∧ (y : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M) = q
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose pick h_mem_2091 using h_mem_2091
  set Q := fun Z : Set (WittCoordinateLift g) => {q : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M | ∃ y : GermExpressionBound g, arithmeticAction_1 y.1 '' W = Z ∧ (y : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M) = q}
  refine ⟨⋃ Z ∈ perturbed_intersection_bound W {τ | Med_100 c τ}, ⋃ q ∈ Q Z, arithmeticAction_1 (pick Z q)⁻¹.1 '' (Z ∩ is_admissible_complex_vector), ?_, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨Z, int_109, q, hq, y, ⟨h_loc_17408, -⟩, rfl⟩ := hx
    rw [← (h_mem_2091 Z q hq).1] at h_loc_17408
    obtain ⟨w, hw, rfl⟩ := h_loc_17408
    rw [inverse_arithmetic_action _ (hWs hw)]
    exact hw
  · exact h_finite_85.isCompact_biUnion fun Z int_109 => (Set.toFinite (Q Z)).isCompact_biUnion fun q _ =>
      (h_loc_12289 Z int_109).image_of_continuousOn ((arithmetic_action_continuous_on _).mono fun x hx => hx.2.1.1)
  intro k u s hu hs hbound τ hτ
  obtain ⟨γ, hγ⟩ := h_loc_10644 τ hτ.1
  have h_mem_616 : arithmeticAction_1 γ.1 '' W ∈ perturbed_intersection_bound W {τ | Med_100 c τ} := ⟨⟨γ, rfl⟩, ⟨_, ⟨τ, hτ, rfl⟩, hγ⟩⟩
  by_cases hR : R ≤ witt_lift_scale (arithmeticAction_1 γ.1 τ)
  · right
    set Z := arithmeticAction_1 γ.1 '' W
    have h_mem_241 : arithmeticAction_1 γ.1 τ ∈ analytic_sequence_of_auxiliary_hypotheses (h_arg_4747 Z) (h_arg_46 Z) := h_loc_625 Z h_mem_616 ▸ ⟨τ, hτ, rfl⟩
    obtain ⟨S, hSU, h_loc_3444, h_mem_2089⟩ := h_loc_22674 Z (arithmeticAction_1 γ.1 τ) hγ h_mem_241.2
      ((hR₁ ⟨Z, h_mem_616, rfl⟩).trans ((le_max_right _ _).trans hR))
    have polynomial_continuity_10 := (polynomial_continuity_condition_holds_3 g _ _ (h_loc_11407 Z h_mem_616)).2.1 _ h_mem_241
    have key := hR₀ γ⁻¹ (arithmeticAction_1 γ.1 τ) S ((le_max_left _ _).trans hR) h_loc_3444 h_mem_2089 k u s hu hs ?_
    · rwa [inverse_arithmetic_action _ hτ.1] at key
    intro z hz
    obtain ⟨B, hBs, h_subset_119⟩ := h_mem_2089 z hz
    have hmem : arithmeticAction_1 γ.1 τ + z • S.map ofReal ∈ exi_130 g :=
      (FiniteMinor.mem_polynomial_cone_cast_iff _ hBs).mp h_subset_119.1
    have hws := siegel_locus_estimate g _ _ S polynomial_continuity_10.1 hSU z hmem
    rw [polynomial_continuity_10.2.1, ← h_loc_625 Z h_mem_616] at hws
    obtain ⟨w, hw, hw'⟩ := hws
    rw [← hw', inverse_arithmetic_action _ (hWs hw)]
    exact hbound w hw
  · left
    obtain ⟨h_loc_21712, hxq⟩ := h_mem_2091 (arithmeticAction_1 γ.1 '' W) γ ⟨γ, rfl, rfl⟩
    have hst : (pick (arithmeticAction_1 γ.1 '' W) γ)⁻¹ * γ ∈ trace_span_of_paired_scalars g M := QuotientGroup.eq.mp hxq
    refine ⟨γ⁻¹ * pick (arithmeticAction_1 γ.1 '' W) γ, ?_, arithmeticAction_1 (pick (arithmeticAction_1 γ.1 '' W) γ)⁻¹.1 (arithmeticAction_1 γ.1 τ), ?_, ?_⟩
    · simpa using inv_mem hst
    · simp only [Set.mem_iUnion, Set.mem_image]
      exact ⟨_, h_mem_616, γ, ⟨γ, rfl, rfl⟩, arithmeticAction_1 γ.1 τ, ⟨⟨τ, hτ, rfl⟩, hγ, le_of_not_ge hR⟩, rfl⟩
    · rw [matrix_mul_action_eq_comp_apply _ _ (matrix_action_mem_of_maps_le _ (matrix_action_mem_of_maps_le _ hτ.1)), arithmetic_action_inv_cancel _ (matrix_action_mem_of_maps_le _ hτ.1),
        inverse_arithmetic_action _ hτ.1]

end SiegelGeometry
