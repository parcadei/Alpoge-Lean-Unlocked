import P.RealSumConjugateTriple_M70155
import P.PrimrecPow_M38139
import P.PrimrecNatPow_M59894
import P.IntegralRelationOfRelativelyClosed_M15990
import P.FinitePolynomialPrinciple_M35734
import P.TendstoSumGeometricModes_M12567
import P.NormEvalLeCoeffSumMulPow_M96673
import P.SkolemPositivityPropertyHolds_M97048
import P.InvBoundPowLeEmbedding_M05402

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

section Bounded

variable {K : Type} [Field K]

theorem positivity_bound_mul {X Y : ℝ} {x y : K} (hx : positivity_bound X x)
    (hy : positivity_bound Y y) : positivity_bound (X * Y) (x * y) :=
  ⟨hx.1.mul hy.1, fun σ => by
    rw [map_mul, norm_mul]
    exact mul_le_mul (hx.2 σ) (hy.2 σ) (norm_nonneg _) ((norm_nonneg _).trans (hx.2 σ))⟩

theorem positivity_bound_add {X Y : ℝ} {x y : K} (hx : positivity_bound X x)
    (hy : positivity_bound Y y) : positivity_bound (X + Y) (x + y) :=
  ⟨hx.1.add hy.1, fun σ => by
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hx.2 σ) (hy.2 σ))⟩

theorem positivity_bound_sub {X Y : ℝ} {x y : K} (hx : positivity_bound X x)
    (hy : positivity_bound Y y) : positivity_bound (X + Y) (x - y) :=
  ⟨hx.1.sub hy.1, fun σ => by
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hx.2 σ) (hy.2 σ))⟩

theorem positivity_bound_pow {X : ℝ} {x : K} (hx : positivity_bound X x) (n : ℕ) :
    positivity_bound (X ^ n) (x ^ n) :=
  ⟨hx.1.pow n, fun σ => by
    rw [map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx.2 σ) n⟩

variable [NumberField K]

theorem inv_bound_le_embedding_ratio (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d) {X Y : ℝ}
    {x y : K} (hX : 1 ≤ X) (hx : positivity_bound X x) (hx0 : x ≠ 0)
    (hy : positivity_bound Y y) (hy0 : y ≠ 0) : (X ^ d * Y)⁻¹ ≤ ‖σ x / σ y‖ := by
  have h_loc_4598 : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have hY : 0 < Y := h_loc_4598.trans_le (hy.2 σ)
  have h_mem_1673 : (X ^ d)⁻¹ ≤ ‖σ x‖ :=
    (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hX hd)).trans
      (inv_bound_pow_le_embedding σ hX hx hx0)
  have h_loc_7960 : Y⁻¹ * ‖σ y‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ hY, mul_one]
    exact hy.2 σ
  rw [norm_div, le_div_iff₀ h_loc_4598, mul_inv, mul_assoc]
  calc (X ^ d)⁻¹ * (Y⁻¹ * ‖σ y‖) ≤ (X ^ d)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h_loc_7960 (inv_nonneg.mpr (pow_nonneg (by linarith) d))
    _ = (X ^ d)⁻¹ := mul_one _
    _ ≤ ‖σ x‖ := h_mem_1673

theorem embedding_div_norm_le (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d) {X Y : ℝ}
    {x y : K} (hY : 1 ≤ Y) (hx : positivity_bound X x) (hy : positivity_bound Y y)
    (hy0 : y ≠ 0) : ‖σ x / σ y‖ ≤ X * Y ^ d := by
  have h_loc_4598 : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have h_le_8416 : 0 < Y ^ d := pow_pos (by linarith) d
  have h_loc_24386 : 0 ≤ X := (norm_nonneg _).trans (hx.2 σ)
  have hy' : (Y ^ d)⁻¹ ≤ ‖σ y‖ :=
    (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hY hd)).trans
      (inv_bound_pow_le_embedding σ hY hy hy0)
  rw [norm_div, div_le_iff₀ h_loc_4598]
  calc ‖σ x‖ ≤ X := hx.2 σ
    _ = X * Y ^ d * (Y ^ d)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ h_le_8416.ne', mul_one]
    _ ≤ X * Y ^ d * ‖σ y‖ := mul_le_mul_of_nonneg_left hy' (mul_nonneg h_loc_24386 h_le_8416.le)

theorem pow_mul_le_pow_succ {X Y T : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h_loc_732 : X ≤ T) (h_loc_12477 : Y ≤ T)
    (d : ℕ) : X ^ d * Y ≤ T ^ (d + 1) := by
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ hX h_loc_732 d) h_loc_12477 hY (pow_nonneg (hX.trans h_loc_732) d)

theorem inv_pow_le_norm_ratio (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d)
    {X Y T : ℝ} {x y : K} (hX : 1 ≤ X) (h_loc_732 : X ≤ T) (h_loc_12477 : Y ≤ T)
    (hx : positivity_bound X x) (hx0 : x ≠ 0) (hy : positivity_bound Y y) (hy0 : y ≠ 0) :
    (T ^ (d + 1))⁻¹ ≤ ‖σ x / σ y‖ := by
  have h_loc_4598 : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have hY : 0 < Y := h_loc_4598.trans_le (hy.2 σ)
  exact (inv_anti₀ (mul_pos (pow_pos (by linarith) d) hY)
    (pow_mul_le_pow_succ (by linarith) hY.le h_loc_732 h_loc_12477 d)).trans
      (inv_bound_le_embedding_ratio σ hd hX hx hx0 hy hy0)

end Bounded

theorem one_div_succ_pow_le_inv_pow {X : ℝ} (hX : 0 < X) (n : ℕ) : 1 / (X + 1) ^ n ≤ (X ^ n)⁻¹ := by
  rw [one_div]
  exact inv_anti₀ (pow_pos hX n) (pow_le_pow_left₀ hX.le (by linarith) n)

theorem exists_skolem_number_field {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hrec : IsRecurrence_1 k H a u) {r : ℕ} (hr : r < skolemPeriod_1 k) {s : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} (complex_function_pairing : IsClassForm_1 u (skolemPeriod_1 k) r β Q) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (D : K),
      Module.finrank ℚ K ≤ k.factorial ∧ D ≠ 0 ∧
      positivity_bound ((extension_bound_1 k H : ℝ) + 1) D ∧
      ∀ i, ∃ t : K, σ t = β i ∧ positivity_bound ((extension_bound_1 k H : ℝ) + 1) t ∧
        ∀ n, ∃ y : K, positivity_bound ((extension_bound_1 k H : ℝ) + 1) y ∧
          (Q i).coeff n = σ y / σ D := by
  obtain ⟨K, h_loc_19442, iN, σ, -, exists_weighted_homogeneous_monic_relation, -, h_mem_1036⟩ :=
    extension_bound_spec k H a u hrec
  obtain ⟨s', β', Q', D, hD0, h_loc_20842, h_loc_12144, hQb, h_loc_6303⟩ := h_mem_1036 r hr
  have hle : ((extension_bound_1 k H : ℕ) : ℝ) ≤ (extension_bound_1 k H : ℝ) + 1 := by
    linarith
  refine ⟨K, h_loc_19442, iN, σ, D, exists_weighted_homogeneous_monic_relation, hD0, positivity_bound_mono hle h_loc_20842, fun i => ?_⟩
  obtain ⟨i', hβ', hQ'⟩ := class_form_terms_unique skolem_positivity_property_holds complex_function_pairing h_loc_6303 i
  have h_loc_7773 : σ (β' i') = β i := hβ'
  have h_ne_zero_353 : C (σ D)⁻¹ * (Q' i').map σ = Q i := hQ'
  refine ⟨β' i', h_loc_7773, positivity_bound_mono hle (h_loc_12144 i'), fun n =>
    ⟨(Q' i').coeff n, positivity_bound_mono hle (hQb i' n), ?_⟩⟩
  rw [← h_ne_zero_353, coeff_C_mul, coeff_map, inv_mul_eq_div]

theorem skolem_extension_bounds :
    polynomial_parameter_bounds_1 (fun k H => (extension_bound_1 k H + 1) ^ (k.factorial + 1))
      (fun k H => 2 * (extension_bound_1 k H + 1) ^ (k.factorial + 1))
      (fun k H => 2 * (extension_bound_1 k H + 1) ^ (k.factorial + 1))
      (fun k H => (5 * (extension_bound_1 k H + 1)) ^ (2 * (k.factorial + 1)))
      (fun k H => (3 * (extension_bound_1 k H + 1)) ^ (k.factorial + 1)) := by
  intro k H a' u hrec r hr s β Q complex_function_pairing hD automorphy_function_size hst h_diff_61
  have hcan := skolem_positivity_condition_holds skolem_positivity_property_holds finite_polynomial_principle
  obtain ⟨-, hq, nonvanishing_on_closed_ball_of_frequently⟩ := hcan k H a' u hrec r hr s β Q complex_function_pairing
  have hs : 0 < s := (dominant_modulus_pos_of_six_dominant complex_function_pairing.2.1 hD).1
  obtain ⟨i₀, hi₀, h_le_521⟩ := finite_sequence_condition k H a' u hrec r hr s β Q complex_function_pairing hs h_diff_61
  obtain ⟨he, j, hj, degree_budget, h_arg_14159⟩ :=
    finite_condition_of_cancellation hcan k H a' u hrec r hr s β Q complex_function_pairing hs hst h_diff_61
  obtain ⟨j', -, h_arg_13342, h_loc_17422, hb1, hA, level_ne_one, hlr, h_loc_20222⟩ :=
    dominant_term_estimate_1 complex_function_pairing.1 hq nonvanishing_on_closed_ball_of_frequently hi₀ h_le_521 hj degree_budget h_arg_14159 he hD automorphy_function_size hst h_diff_61
  obtain ⟨K, h_loc_19442, iN, σ, D, exists_weighted_homogeneous_monic_relation, hD0, h_loc_20842, hlo_122⟩ := exists_skolem_number_field hrec hr complex_function_pairing
  set M : ℝ := (extension_bound_1 k H : ℝ) + 1 with h_arg_5284
  have hM : 1 ≤ M := by
    rw [h_arg_5284]
    linarith [(Nat.cast_nonneg (extension_bound_1 k H) : (0 : ℝ) ≤ _)]
  have first_period_eq : 0 < M := by linarith
  obtain ⟨p, hp, hpb, hcp⟩ := hlo_122 i₀
  obtain ⟨t, ht, denominator_mul_height_le_prod, hct⟩ := hlo_122 j
  obtain ⟨-, -, -, h_loc_8932⟩ := hlo_122 j'
  obtain ⟨a1, h_arg_4886, harnack_imaginary_part⟩ := hcp 1
  obtain ⟨a0, h_arg_4977, ha0⟩ := hcp 0
  obtain ⟨x1, h_le_2555, hx1⟩ := hct 1
  obtain ⟨x0, h_arg_93, hx0⟩ := hct 0
  obtain ⟨mixed_anticommutator_eq_scaled_delta, h_arg_504, hy1⟩ := h_loc_8932 1
  obtain ⟨frame_residual, h_arg_14455, hy0⟩ := h_loc_8932 0
  have h_loc_10266 : σ D ≠ 0 := (map_ne_zero σ).mpr hD0
  have hp0 : p ≠ 0 := fun h => complex_function_pairing.2.1 i₀ (by rw [← hp, h, map_zero])
  have h_le_1770 : σ p ≠ 0 := (map_ne_zero σ).mpr hp0
  have h_loc_10882 : starRingEnd ℂ ((Q j).coeff 1) = σ mixed_anticommutator_eq_scaled_delta / σ D := by rw [← hy1, h_arg_13342, coeff_map]
  have h_loc_1726 : starRingEnd ℂ ((Q j).coeff 0) = σ frame_residual / σ D := by rw [← hy0, h_arg_13342, coeff_map]
  have has_fderiv_at_im_of_has_deriv_at : ∀ n, ((Q i₀).coeff n).im = 0 := fun n => by
    have h := congrArg (fun P => P.coeff n) h_loc_17422
    simp only [coeff_map] at h
    have h2 := congrArg Complex.im h
    rw [Complex.conj_im] at h2
    linarith
  set A := ((Q i₀).coeff 1).re with h_arg_14139
  set z : ℂ := -2 * starRingEnd ℂ ((Q j).coeff 1) / (A : ℂ) with h_arg_1171
  set c : ℂ := (Q j).coeff 0 * z with h_arg_12545
  obtain ⟨coordinate_height_bound_one, h_ne_zero_1198, h_loc_25190, h_loc_8965⟩ := h_loc_20222 A z c rfl rfl rfl
  have h_loc_13737 : (A : ℂ) = σ a1 / σ D := by
    rw [← harnack_imaginary_part]
    exact Complex.ext (by simp [h_arg_14139]) (by simp [has_fderiv_at_im_of_has_deriv_at 1])
  have h_ne_zero_925 : a1 ≠ 0 := fun h => by
    rw [h, map_zero, zero_div] at h_loc_13737
    exact h_ne_zero_1198.ne' (Complex.ofReal_eq_zero.mp h_loc_13737)
  have h_loc_15523 : σ a1 ≠ 0 := (map_ne_zero σ).mpr h_ne_zero_925
  have h_ne_zero_906 : x1 ≠ 0 := fun h => hb1 (by rw [hx1, h, map_zero, zero_div])
  have h_loc_19283 : ‖(Q j).coeff 1‖ ≤ M ^ (k.factorial + 1) := by
    rw [hx1, pow_succ']
    exact embedding_div_norm_le σ exists_weighted_homogeneous_monic_relation hM h_le_2555 h_loc_20842 hD0
  have h_le_7102 : ‖(Q j).coeff 0‖ ≤ M ^ (k.factorial + 1) := by
    rw [hx0, pow_succ']
    exact embedding_div_norm_le σ exists_weighted_homogeneous_monic_relation hM h_arg_93 h_loc_20842 hD0
  have uniform_point_valuation_bound : ‖c‖ = ‖(Q j).coeff 0‖ := by rw [h_arg_12545, norm_mul, coordinate_height_bound_one, mul_one]
  have hMp : 0 < M ^ (k.factorial + 1) := pow_pos first_period_eq _
  refine ⟨β j / (dominantModulus_1 β : ℂ), z, A, -2 * c.im, -2 * c.re,
    ((Q i₀).coeff 0).re + 2 * c.re, level_ne_one, coordinate_height_bound_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h_loc_8965⟩
  ·
    push_cast
    rw [← h_arg_5284]
    have hei_109 : (M ^ (k.factorial + 1))⁻¹ ≤ ‖(Q j).coeff 1‖ := by
      rw [hx1]
      exact inv_pow_le_norm_ratio σ exists_weighted_homogeneous_monic_relation hM le_rfl le_rfl h_le_2555 h_ne_zero_906 h_loc_20842 hD0
    calc 1 / (M ^ (k.factorial + 1) + 1) ≤ (M ^ (k.factorial + 1))⁻¹ := by
          rw [one_div]
          exact inv_anti₀ hMp (by linarith)
      _ ≤ ‖(Q j).coeff 1‖ := hei_109
      _ ≤ A := by rw [hA]; linarith [norm_nonneg ((Q j).coeff 1)]
  · push_cast
    rw [← h_arg_5284, hA]
    linarith
  · push_cast
    rw [← h_arg_5284]
    calc |-2 * c.im| = 2 * |c.im| := by rw [abs_mul]; norm_num
      _ ≤ 2 * ‖c‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm c) (by norm_num)
      _ ≤ 2 * M ^ (k.factorial + 1) := by rw [uniform_point_valuation_bound]; linarith
  · push_cast
    rw [← h_arg_5284]
    calc |-2 * c.re| = 2 * |c.re| := by rw [abs_mul]; norm_num
      _ ≤ 2 * ‖c‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm c) (by norm_num)
      _ ≤ 2 * M ^ (k.factorial + 1) := by rw [uniform_point_valuation_bound]; linarith
  ·
    intro q hq
    push_cast
    rw [← h_arg_5284]
    have hlq : (β j / (dominantModulus_1 β : ℂ)) ^ q - 1 = σ (t ^ q - p ^ q) / σ (p ^ q) := by
      rw [← hi₀, ← hp, ← ht, map_sub, map_pow, map_pow, div_pow,
        div_sub_one (pow_ne_zero _ h_le_1770)]
    have htp : t ^ q - p ^ q ≠ 0 := fun h => hlr q hq (by
      rw [← sub_eq_zero, hlq, h, map_zero, zero_div])
    have hMq : 1 ≤ M ^ q := one_le_pow₀ hM
    have h3 : (3 : ℝ) ≤ 3 ^ q := le_self_pow₀ (by norm_num) hq.ne'
    have h_loc_732 : M ^ q + M ^ q ≤ (3 * M) ^ q := by
      rw [mul_pow]
      nlinarith
    have h_loc_12477 : M ^ q ≤ (3 * M) ^ q := pow_le_pow_left₀ first_period_eq.le (by linarith) q
    have hb := inv_pow_le_norm_ratio σ exists_weighted_homogeneous_monic_relation (by linarith) h_loc_732 h_loc_12477
      (positivity_bound_sub (positivity_bound_pow denominator_mul_height_le_prod q) (positivity_bound_pow hpb q))
      htp (positivity_bound_pow hpb q) (pow_ne_zero q hp0)
    have e : ((3 * M) ^ q) ^ (k.factorial + 1) = ((3 * M) ^ (k.factorial + 1)) ^ q := by
      rw [← pow_mul, ← pow_mul, mul_comm q]
    rw [← hlq, e] at hb
    exact (one_div_succ_pow_le_inv_pow (pow_pos (by linarith) _) q).trans hb
  ·
    intro m eva_108
    push_cast
    rw [← h_arg_5284]
    have hlm : (β j / (dominantModulus_1 β : ℂ)) ^ m - z =
        σ (t ^ m * a1 + (mixed_anticommutator_eq_scaled_delta + mixed_anticommutator_eq_scaled_delta) * p ^ m) / σ (p ^ m * a1) := by
      rw [h_arg_1171, h_loc_10882, h_loc_13737, ← hi₀, ← hp, ← ht]
      simp only [map_add, map_mul, map_pow, div_pow]
      field_simp
      ring
    have hnum : t ^ m * a1 + (mixed_anticommutator_eq_scaled_delta + mixed_anticommutator_eq_scaled_delta) * p ^ m ≠ 0 := fun h => eva_108 (by
      rw [← sub_eq_zero, hlm, h, map_zero, zero_div])
    have h_monic_27 : 1 ≤ M ^ m := one_le_pow₀ hM
    have h3 : (3 : ℝ) ≤ 3 ^ (m + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero m)
    have h_loc_732 : M ^ m * M + (M + M) * M ^ m ≤ (3 * M) ^ (m + 1) := by
      rw [mul_pow, pow_succ M m]
      nlinarith [mul_le_mul_of_nonneg_right h3 (mul_pos (pow_pos first_period_eq m) first_period_eq).le]
    have h_loc_12477 : M ^ m * M ≤ (3 * M) ^ (m + 1) := by
      rw [← pow_succ]
      exact pow_le_pow_left₀ first_period_eq.le (by linarith) _
    have hb := inv_pow_le_norm_ratio σ exists_weighted_homogeneous_monic_relation (by nlinarith) h_loc_732 h_loc_12477
      (positivity_bound_add
        (positivity_bound_mul (positivity_bound_pow denominator_mul_height_le_prod m) h_arg_4886)
        (positivity_bound_mul (positivity_bound_add h_arg_504 h_arg_504)
          (positivity_bound_pow hpb m)))
      hnum (positivity_bound_mul (positivity_bound_pow hpb m) h_arg_4886)
      (mul_ne_zero (pow_ne_zero m hp0) h_ne_zero_925)
    have e : ((3 * M) ^ (m + 1)) ^ (k.factorial + 1) =
        ((3 * M) ^ (k.factorial + 1)) ^ (m + 1) := by
      rw [← pow_mul, ← pow_mul, mul_comm (m + 1)]
    rw [← hlm, e] at hb
    exact (one_div_succ_pow_le_inv_pow (pow_pos (by linarith) _) (m + 1)).trans hb
  ·
    rcases h_loc_25190 with hneg | house_zero_2
    · left
      push_cast
      rw [← h_arg_5284]
      have h_loc_4746 : ((((Q i₀).coeff 0).re : ℝ) : ℂ) = (Q i₀).coeff 0 :=
        Complex.ext (by simp) (by simp [has_fderiv_at_im_of_has_deriv_at 0])
      have h_loc_19542 : starRingEnd ℂ z = -2 * (Q j).coeff 1 / A := by
        rw [h_arg_1171]
        simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_conj, Complex.conj_ofReal]
      have hg0 : ((((Q i₀).coeff 0).re + 2 * c.re : ℝ) : ℂ) =
          σ (a0 * a1 - ((x0 * mixed_anticommutator_eq_scaled_delta + x0 * mixed_anticommutator_eq_scaled_delta) + (frame_residual * x1 + frame_residual * x1))) / σ (D * a1) := by
        calc ((((Q i₀).coeff 0).re + 2 * c.re : ℝ) : ℂ)
            = (Q i₀).coeff 0 + (c + starRingEnd ℂ c) := by
              rw [Complex.add_conj]
              push_cast
              rw [h_loc_4746]
          _ = (Q i₀).coeff 0 + ((Q j).coeff 0 * z +
                starRingEnd ℂ ((Q j).coeff 0) * starRingEnd ℂ z) := by
              rw [h_arg_12545, map_mul]
          _ = σ (a0 * a1 - ((x0 * mixed_anticommutator_eq_scaled_delta + x0 * mixed_anticommutator_eq_scaled_delta) + (frame_residual * x1 + frame_residual * x1))) / σ (D * a1) := by
              rw [h_loc_19542, h_arg_1171, h_loc_10882, h_loc_1726, ha0, hx0, hx1, h_loc_13737]
              simp only [map_sub, map_add, map_mul]
              field_simp
              ring
      have form_nonneg_of_mem : a0 * a1 - ((x0 * mixed_anticommutator_eq_scaled_delta + x0 * mixed_anticommutator_eq_scaled_delta) + (frame_residual * x1 + frame_residual * x1)) ≠ 0 := fun h => by
        rw [h, σ.map_zero, zero_div] at hg0
        exact hneg.ne (Complex.ofReal_eq_zero.mp hg0)
      have h_loc_732 : M * M + ((M * M + M * M) + (M * M + M * M)) ≤ (5 * M) ^ 2 := by nlinarith
      have h_loc_12477 : M * M ≤ (5 * M) ^ 2 := by nlinarith
      have hb := inv_pow_le_norm_ratio σ exists_weighted_homogeneous_monic_relation (by nlinarith) h_loc_732 h_loc_12477
        (positivity_bound_sub (positivity_bound_mul h_arg_4977 h_arg_4886)
          (positivity_bound_add
            (positivity_bound_add (positivity_bound_mul h_arg_93 h_arg_504)
              (positivity_bound_mul h_arg_93 h_arg_504))
            (positivity_bound_add (positivity_bound_mul h_arg_14455 h_le_2555)
              (positivity_bound_mul h_arg_14455 h_le_2555))))
        form_nonneg_of_mem (positivity_bound_mul h_loc_20842 h_arg_4886) (mul_ne_zero hD0 h_ne_zero_925)
      rw [← hg0, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg, ← pow_mul] at hb
      calc 1 / ((5 * M) ^ (2 * (k.factorial + 1)) + 1)
          ≤ ((5 * M) ^ (2 * (k.factorial + 1)))⁻¹ := by
            rw [one_div]
            exact inv_anti₀ (pow_pos (by linarith) _) (by linarith)
        _ ≤ -(((Q i₀).coeff 0).re + 2 * c.re) := hb
    · exact Or.inr house_zero_2

theorem effective_number_field_polynomial : uniform_polynomial_estimate_1 := by
  have add : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p + g p :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p * g p :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have pow : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p ^ g p :=
    fun hf hg => primrec_nat_pow.to_comp.comp hf hg
  have hM : Computable fun p : ℕ × ℕ => extension_bound_1 p.1 p.2 + 1 :=
    add extension_bound_computable (.const 1)
  have hF : Computable fun p : ℕ × ℕ => p.1.factorial + 1 :=
    add (factorial_primrec.to_comp.comp Computable.fst) (.const 1)
  have ha : Computable fun p : ℕ × ℕ =>
      (extension_bound_1 p.1 p.2 + 1) ^ (p.1.factorial + 1) := pow hM hF
  have hb : Computable fun p : ℕ × ℕ =>
      2 * (extension_bound_1 p.1 p.2 + 1) ^ (p.1.factorial + 1) := mul (.const 2) ha
  have hg : Computable fun p : ℕ × ℕ =>
      (5 * (extension_bound_1 p.1 p.2 + 1)) ^ (2 * (p.1.factorial + 1)) :=
    pow (mul (.const 5) hM) (mul (.const 2) hF)
  have hκ : Computable fun p : ℕ × ℕ =>
      (3 * (extension_bound_1 p.1 p.2 + 1)) ^ (p.1.factorial + 1) :=
    pow (mul (.const 3) hM) hF
  exact ⟨fun k H => (extension_bound_1 k H + 1) ^ (k.factorial + 1),
    fun k H => 2 * (extension_bound_1 k H + 1) ^ (k.factorial + 1),
    fun k H => 2 * (extension_bound_1 k H + 1) ^ (k.factorial + 1),
    fun k H => (5 * (extension_bound_1 k H + 1)) ^ (2 * (k.factorial + 1)),
    fun k H => (3 * (extension_bound_1 k H + 1)) ^ (k.factorial + 1), ha, hb, hb, hg, hκ,
    skolem_extension_bounds⟩

end w_arith.Roth_1.Positivity_1
