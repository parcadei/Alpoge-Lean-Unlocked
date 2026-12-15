import Mathlib
import P.PlaceParameterMemUnitBall_M84167
import P.ExistsQuarticDuplicationMatrix_M28201
import P.RootPairingCases_M26999

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.H.JacobianMatrix

open Metric

noncomputable section

def exists_bounded_eliminant_of_invariant_family {n : ℕ} (P : EllipticFunctionArithmetic.FinitePadicDifferentialData n) (i k : Fin n) (q : ℂ) : ℂ :=
  P.φ k q - (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q

def elliptic_differential_exceptional_set {n : ℕ} (P : EllipticFunctionArithmetic.FinitePadicDifferentialData n) (i k : Fin n) (C X : ℝ) : Set ℂ :=
  {u | u ∈ EllipticFunctionArithmetic.R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
    EllipticFunctionArithmetic.mobius_relation g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → is_congruence_matrix g)}

theorem scaled_square_le_bound (c x1 d mixed_anticommutator_eq_scaled_delta y2 N : ℝ) (hy1 : 0 < mixed_anticommutator_eq_scaled_delta) (hy2 : 0 ≤ y2)
    (key : y2 * ((c * x1 + d) ^ 2 + (c * mixed_anticommutator_eq_scaled_delta) ^ 2) = N * mixed_anticommutator_eq_scaled_delta) : c ^ 2 * mixed_anticommutator_eq_scaled_delta * y2 ≤ N := by
  have : y2 * (c * mixed_anticommutator_eq_scaled_delta) ^ 2 ≤ y2 * ((c * x1 + d) ^ 2 + (c * mixed_anticommutator_eq_scaled_delta) ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hy2
  have h : mixed_anticommutator_eq_scaled_delta * (c ^ 2 * mixed_anticommutator_eq_scaled_delta * y2) ≤ mixed_anticommutator_eq_scaled_delta * N := by
    calc mixed_anticommutator_eq_scaled_delta * (c ^ 2 * mixed_anticommutator_eq_scaled_delta * y2) = y2 * (c * mixed_anticommutator_eq_scaled_delta) ^ 2 := by ring
      _ ≤ y2 * ((c * x1 + d) ^ 2 + (c * mixed_anticommutator_eq_scaled_delta) ^ 2) := this
      _ = mixed_anticommutator_eq_scaled_delta * N := by rw [key]; ring
  exact le_of_mul_le_mul_left h hy1

theorem cusp_height_estimate {n : ℕ} (P : EllipticFunctionArithmetic.FinitePadicDifferentialData n) (i k : Fin n) (u : ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℤ) (X C0 : ℝ) (integral_finset : 1 ≤ P.frame_residual * C0) (finite_group_eq : 2 * |P.B| ≤ C0)
    (hX : 1 ≤ X) (hu : u ∈ EllipticFunctionArithmetic.R) (hIm : C0 * X < u.im)
    (hrel : EllipticFunctionArithmetic.mobius_relation g (P.β u i) (P.β u k)) (dif_105 : (g.det : ℝ) ≤ X)
    (hpos : 0 < P.e i ∨ 0 < P.e k) (hns : i = k → is_congruence_matrix g) :
    0 < P.e i ∧ 0 < P.e k ∧ i ≠ k ∧ g 1 1 ≠ 0 ∧ |(g 1 1 : ℝ)| ≤ X ∧
      exists_bounded_eliminant_of_invariant_family P i k (EllipticFunctionArithmetic.eval_product_coeff_relation u) = (((g 0 1 : ℝ) / (g 1 1 : ℝ) : ℝ) : ℂ) := by
  obtain ⟨twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at⟩ := mobius_relation_coordinates hrel
  obtain ⟨hx1, hy1⟩ := frame_imaginary_bounds P hu i
  obtain ⟨hx2, hy2⟩ := frame_imaginary_bounds P hu k
  have hy0 := P.frame_residual_pos
  have h_le_4191 : 1 ≤ u.im := hu.2.2
  have h_lt_89 : 0 < u.im := by linarith
  have h_loc_6040 : (0 : ℝ) ≤ (P.e i : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) h_lt_89.le
  have h_le_4733 : (0 : ℝ) ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) h_lt_89.le
  have h_lt_595 : 0 < (P.β u i).im := by linarith
  have h_lt_857 : 0 < (P.β u k).im := by linarith
  have hdet' : (g.det : ℝ) = (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  have hN : (0 : ℝ) < g.det := by exact_mod_cast hrel.1
  have key := imaginary_part_transform_identity _ _ _ _ _ _ _ _ twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
  rw [← hdet'] at key
  have h_loc_24386 : 0 < X := by linarith
  have hCX : X ≤ P.frame_residual * C0 * X := le_mul_of_one_le_left h_loc_24386.le integral_finset
  have hc : g 1 0 = 0 := by
    by_contra hc
    have hc1 : 1 ≤ |(g 1 0 : ℝ)| := (int_cast_zero_or_abs_ge_one _).resolve_left (by exact_mod_cast hc)
    have nor_101 : 1 ≤ (g 1 0 : ℝ) ^ 2 := by
      have := one_le_pow₀ (n := 2) hc1
      rwa [sq_abs] at this
    have h_loc_18689 := scaled_square_le_bound _ _ _ _ _ _ h_lt_595 h_lt_857.le key
    have h1 : (P.β u i).im * (P.β u k).im ≤ (g 1 0 : ℝ) ^ 2 * (P.β u i).im * (P.β u k).im := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) nor_101
    have h3 : X < (P.β u i).im * (P.β u k).im := by
      rcases hpos with he | he
      · have he1 : (1 : ℝ) ≤ P.e i := by exact_mod_cast he
        have h4 : u.im ≤ (P.β u i).im := by nlinarith
        have h5 : (P.β u i).im * P.frame_residual ≤ (P.β u i).im * (P.β u k).im :=
          mul_le_mul_of_nonneg_left (by linarith) h_lt_595.le
        have abv_100 : C0 * X * P.frame_residual < (P.β u i).im * P.frame_residual :=
          mul_lt_mul_of_pos_right (by linarith) hy0
        nlinarith
      · have he1 : (1 : ℝ) ≤ P.e k := by exact_mod_cast he
        have h4 : u.im ≤ (P.β u k).im := by nlinarith
        have h5 : P.frame_residual * (P.β u k).im ≤ (P.β u i).im * (P.β u k).im :=
          mul_le_mul_of_nonneg_right (by linarith) h_lt_857.le
        have abv_100 : P.frame_residual * (C0 * X) < P.frame_residual * (P.β u k).im :=
          mul_lt_mul_of_pos_left (by linarith) hy0
        nlinarith
    linarith
  have hcR : (g 1 0 : ℝ) = 0 := by exact_mod_cast hc
  rw [hcR] at twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at hdet'
  simp only [zero_mul, zero_add, mul_zero, sub_zero, add_zero] at twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at hdet'
  have eventually_det_norm_controls_sum : (0 : ℝ) < (g 0 0 : ℝ) * g 1 1 := by rw [← hdet']; exact hN
  have ha0 : g 0 0 ≠ 0 := by
    intro h; rw [show (g 0 0 : ℝ) = 0 by exact_mod_cast h] at eventually_det_norm_controls_sum; simp at eventually_det_norm_controls_sum
  have has_matrix_derivative_at_ratio : g 1 1 ≠ 0 := by
    intro h; rw [show (g 1 1 : ℝ) = 0 by exact_mod_cast h] at eventually_det_norm_controls_sum; simp at eventually_det_norm_controls_sum
  have harnack_imaginary_part : 1 ≤ |(g 0 0 : ℝ)| := (int_cast_zero_or_abs_ge_one _).resolve_left (by exact_mod_cast ha0)
  have exists_normalized_moment_derivative : 1 ≤ |(g 1 1 : ℝ)| := (int_cast_zero_or_abs_ge_one _).resolve_left (by exact_mod_cast has_matrix_derivative_at_ratio)
  have h_loc_18265 : |(g 0 0 : ℝ)| * |(g 1 1 : ℝ)| ≤ X := by
    rw [← abs_mul, abs_of_pos eventually_det_norm_controls_sum, ← hdet']; exact dif_105
  have h_loc_23074 : |(g 0 0 : ℝ)| ≤ X :=
    (le_mul_of_one_le_right (abs_nonneg _) exists_normalized_moment_derivative).trans h_loc_18265
  have h_mem_828 : |(g 1 1 : ℝ)| ≤ X :=
    (le_mul_of_one_le_left (abs_nonneg _) harnack_imaginary_part).trans h_loc_18265
  have hm : g 0 0 * (P.e i : ℤ) = g 1 1 * (P.e k : ℤ) := by
    by_contra hm
    have hm0 : g 0 0 * (P.e i : ℤ) - g 1 1 * (P.e k : ℤ) ≠ 0 := sub_ne_zero.2 hm
    have hm1 := (int_cast_zero_or_abs_ge_one (g 0 0 * (P.e i : ℤ) - g 1 1 * (P.e k : ℤ))).resolve_left
      (by exact_mod_cast hm0)
    push_cast at hm1
    rw [imaginary_part_period_formula, imaginary_part_period_formula] at has_fderiv_at_im_of_has_deriv_at
    have hsi : |(P.φ i (EllipticFunctionArithmetic.eval_product_coeff_relation u)).im| ≤ |P.B| :=
      (Complex.abs_im_le_norm _).trans (product_relation_embedding_bound P h_lt_89 i)
    have hsk : |(P.φ k (EllipticFunctionArithmetic.eval_product_coeff_relation u)).im| ≤ |P.B| :=
      (Complex.abs_im_le_norm _).trans (product_relation_embedding_bound P h_lt_89 k)
    have coefficient_linear_map_3 : ((g 0 0 : ℝ) * P.e i - g 1 1 * P.e k) * u.im =
        (g 1 1 : ℝ) * (P.φ k (EllipticFunctionArithmetic.eval_product_coeff_relation u)).im - g 0 0 * (P.φ i (EllipticFunctionArithmetic.eval_product_coeff_relation u)).im := by
      linear_combination has_fderiv_at_im_of_has_deriv_at
    have hB : |(g 1 1 : ℝ) * (P.φ k (EllipticFunctionArithmetic.eval_product_coeff_relation u)).im - g 0 0 * (P.φ i (EllipticFunctionArithmetic.eval_product_coeff_relation u)).im| ≤
        2 * |P.B| * X := by
      calc _ ≤ |(g 1 1 : ℝ) * (P.φ k (EllipticFunctionArithmetic.eval_product_coeff_relation u)).im| + |(g 0 0 : ℝ) * (P.φ i (EllipticFunctionArithmetic.eval_product_coeff_relation u)).im| :=
            abs_sub _ _
        _ = |(g 1 1 : ℝ)| * |(P.φ k (EllipticFunctionArithmetic.eval_product_coeff_relation u)).im| + |(g 0 0 : ℝ)| * |(P.φ i (EllipticFunctionArithmetic.eval_product_coeff_relation u)).im| := by
            rw [abs_mul, abs_mul]
        _ ≤ X * |P.B| + X * |P.B| := by
            apply add_le_add
            · exact mul_le_mul h_mem_828 hsk (abs_nonneg _) h_loc_24386.le
            · exact mul_le_mul h_loc_23074 hsi (abs_nonneg _) h_loc_24386.le
        _ = 2 * |P.B| * X := by ring
    have h7 : u.im ≤ |((g 0 0 : ℝ) * P.e i - g 1 1 * P.e k) * u.im| := by
      rw [abs_mul, abs_of_pos h_lt_89]
      exact le_mul_of_one_le_left h_lt_89.le hm1
    rw [coefficient_linear_map_3] at h7
    have h_loc_9582 : 2 * |P.B| * X ≤ C0 * X := mul_le_mul_of_nonneg_right finite_group_eq h_loc_24386.le
    linarith
  have h_le_7055 : 0 < P.e k := by
    by_contra h
    have h0 : P.e k = 0 := by omega
    rw [h0] at hm
    simp only [Nat.cast_zero, mul_zero, mul_eq_zero, Nat.cast_eq_zero] at hm
    rcases hm with h1 | h1
    · exact ha0 h1
    · rcases hpos with h2 | h2 <;> omega
  have five_dimensional_bracket : 0 < P.e i := by
    by_contra h
    have h0 : P.e i = 0 := by omega
    rw [h0] at hm
    simp only [Nat.cast_zero, mul_zero, zero_eq_mul, Nat.cast_eq_zero] at hm
    rcases hm with h1 | h1
    · exact has_matrix_derivative_at_ratio h1
    · omega
  have hik : i ≠ k := by
    intro hik
    subst hik
    have h_loc_10086 : g 0 0 = g 1 1 := by
      have hpe : (P.e i : ℤ) ≠ 0 := by exact_mod_cast five_dimensional_bracket.ne'
      exact mul_right_cancel₀ hpe hm
    have h_loc_17270 : (g 0 0 : ℝ) = g 1 1 := by exact_mod_cast h_loc_10086
    have hb : (g 0 1 : ℝ) = 0 := by rw [h_loc_17270] at twisted_real_part_cosine_bound; linarith
    have hb' : g 0 1 = 0 := by exact_mod_cast hb
    apply hns rfl
    refine ⟨g 0 0, ?_⟩
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply] <;> simp [hc, hb', h_loc_10086]
  refine ⟨five_dimensional_bracket, h_le_7055, hik, has_matrix_derivative_at_ratio, h_mem_828, ?_⟩
  have h2 := hrel.2
  have h_loc_19548 : (g 1 0 : ℂ) = 0 := by exact_mod_cast hc
  rw [h_loc_19548, zero_mul, zero_add] at h2
  simp only [EllipticFunctionArithmetic.FinitePadicDifferentialData.β] at h2
  have h_lt_825 : (g 0 0 : ℂ) * (P.e i : ℂ) = (g 1 1 : ℂ) * (P.e k : ℂ) := by exact_mod_cast hm
  have h_loc_14609 : (P.e i : ℂ) ≠ 0 := by exact_mod_cast five_dimensional_bracket.ne'
  have h_loc_9808 : (g 1 1 : ℂ) ≠ 0 := by exact_mod_cast has_matrix_derivative_at_ratio
  have hr : (P.e k : ℂ) / (P.e i : ℂ) * (g 1 1 : ℂ) = (g 0 0 : ℂ) := by
    rw [div_mul_eq_mul_div, div_eq_iff h_loc_14609]
    linear_combination (-1 : ℂ) * h_lt_825
  unfold exists_bounded_eliminant_of_invariant_family
  push_cast
  rw [eq_div_iff h_loc_9808]
  linear_combination (-1 : ℂ) * h2 + u * h_lt_825 - P.φ i (EllipticFunctionArithmetic.eval_product_coeff_relation u) * hr


theorem eq_of_cosine_and_real_parts {u u' : ℂ} (hu : u ∈ EllipticFunctionArithmetic.R) (hu' : u' ∈ EllipticFunctionArithmetic.R) (h : EllipticFunctionArithmetic.eval_product_coeff_relation u = EllipticFunctionArithmetic.eval_product_coeff_relation u')
    (twisted_real_part_cosine_bound : (u.re = 1 ∧ u'.re = 1) ∨ (u.re ≠ 1 ∧ u'.re ≠ 1)) : u = u' := by
  unfold EllipticFunctionArithmetic.eval_product_coeff_relation at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h_loc_10413 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm' : u = u' + m := by
    apply mul_left_cancel₀ h_loc_10413
    rw [hm]; ring
  have h_cont_6 : u.re = u'.re + m := by rw [hm']; simp
  obtain ⟨a0, a1, _⟩ := hu
  obtain ⟨exi_122, evr_100, _⟩ := hu'
  have hm0 : m = 0 := by
    rcases twisted_real_part_cosine_bound with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : (m : ℝ) = 0 := by linarith
      exact_mod_cast this
    · have h_loc_21736 : u.re < 1 := lt_of_le_of_ne a1 h1
      have h2' : u'.re < 1 := lt_of_le_of_ne evr_100 h2
      have hlt : (m : ℝ) < 1 := by linarith
      have hgt : (-1 : ℝ) < m := by linarith
      have hlt' : m < 1 := by exact_mod_cast hlt
      have h_lt_797 : -1 < m := by exact_mod_cast hgt
      omega
  rw [hm', hm0]; simp

theorem elliptic_preimage_encard_le (Z : Set ℂ) : (EllipticFunctionArithmetic.R ∩ EllipticFunctionArithmetic.eval_product_coeff_relation ⁻¹' Z).encard ≤ 2 * Z.encard := by
  set T := EllipticFunctionArithmetic.R ∩ EllipticFunctionArithmetic.eval_product_coeff_relation ⁻¹' Z
  have hsplit : T = (T ∩ {u | u.re = 1}) ∪ (T ∩ {u | u.re ≠ 1}) := by
    ext u; by_cases h : u.re = 1 <;> simp [h]
  have h1 : (T ∩ {u | u.re = 1}).encard ≤ Z.encard := by
    have hinj : Set.InjOn EllipticFunctionArithmetic.eval_product_coeff_relation (T ∩ {u | u.re = 1}) := by
      intro u hu u' hu' h
      exact eq_of_cosine_and_real_parts hu.1.1 hu'.1.1 h (Or.inl ⟨hu.2, hu'.2⟩)
    rw [← hinj.encard_image]
    apply Set.encard_le_encard
    rintro _ ⟨u, hu, rfl⟩
    exact hu.1.2
  have h2 : (T ∩ {u | u.re ≠ 1}).encard ≤ Z.encard := by
    have hinj : Set.InjOn EllipticFunctionArithmetic.eval_product_coeff_relation (T ∩ {u | u.re ≠ 1}) := by
      intro u hu u' hu' h
      exact eq_of_cosine_and_real_parts hu.1.1 hu'.1.1 h (Or.inr ⟨hu.2, hu'.2⟩)
    rw [← hinj.encard_image]
    apply Set.encard_le_encard
    rintro _ ⟨u, hu, rfl⟩
    exact hu.1.2
  rw [hsplit, two_mul]
  exact (Set.encard_union_le _ _).trans (add_le_add h1 h2)

theorem div_eq_of_sub_lt_inv_sq (b d exi_122 d0 : ℤ) (hd : d ≠ 0) (has_matrix_derivative_at_ratio : d0 ≠ 0) (X : ℝ) (h_mem_828 : |(d : ℝ)| ≤ X)
    (h_arg_2658 : |(d0 : ℝ)| ≤ X) (h : |(b : ℝ) / d - exi_122 / d0| < 1 / X ^ 2) :
    (b : ℝ) / d = exi_122 / d0 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have h_loc_17171 : (d0 : ℝ) ≠ 0 := by exact_mod_cast has_matrix_derivative_at_ratio
  by_contra eva_108
  have heq : (b : ℝ) / d - exi_122 / d0 = ((b * d0 - exi_122 * d : ℤ) : ℝ) / ((d : ℝ) * d0) := by
    push_cast; field_simp
  have hm : b * d0 - exi_122 * d ≠ 0 := by
    intro hm
    apply eva_108
    rw [div_eq_div_iff hdR h_loc_17171]
    have : ((b * d0 - exi_122 * d : ℤ) : ℝ) = 0 := by exact_mod_cast hm
    push_cast at this
    linarith
  have hm1 := (int_cast_zero_or_abs_ge_one (b * d0 - exi_122 * d)).resolve_left (by exact_mod_cast hm)
  rw [heq, abs_div, abs_mul] at h
  have hpos : 0 < |(d : ℝ)| * |(d0 : ℝ)| := mul_pos (abs_pos.2 hdR) (abs_pos.2 h_loc_17171)
  have h_loc_24386 : 0 ≤ X := (abs_nonneg _).trans h_mem_828
  have hle : |(d : ℝ)| * |(d0 : ℝ)| ≤ X ^ 2 := by
    rw [sq]; exact mul_le_mul h_mem_828 h_arg_2658 (abs_nonneg _) h_loc_24386
  have h3 : 1 / X ^ 2 ≤ 1 / (|(d : ℝ)| * |(d0 : ℝ)|) := one_div_le_one_div_of_le hpos hle
  have h4 : 1 / (|(d : ℝ)| * |(d0 : ℝ)|) ≤ |((b * d0 - exi_122 * d : ℤ) : ℝ)| / (|(d : ℝ)| * |(d0 : ℝ)|) :=
    div_le_div_of_nonneg_right hm1 hpos.le
  linarith

theorem exponential_decay_estimate (C X t : ℝ) (hC : 1 ≤ C) (hX : 1 ≤ X) (ht : C * X < t) :
    Real.exp (-2 * Real.pi * t) < 1 / C ∧ 2 * C * X ^ 2 * Real.exp (-2 * Real.pi * t) < 1 := by
  have hE : Real.exp (2 * Real.pi * t) * Real.exp (-2 * Real.pi * t) = 1 := by
    rw [← Real.exp_add, show 2 * Real.pi * t + -2 * Real.pi * t = 0 by ring, Real.exp_zero]
  have hpi := Real.pi_gt_three
  have hCX : C ≤ C * X := le_mul_of_one_le_right (by linarith) hX
  have exc_101 : 0 < t := by linarith
  have hep := Real.exp_pos (-2 * Real.pi * t)
  have hq := Real.quadratic_le_exp_of_nonneg (x := 2 * Real.pi * t) (by positivity)
  constructor
  · have h1 : C < Real.exp (2 * Real.pi * t) := by nlinarith
    rw [lt_div_iff₀ (by linarith)]
    calc Real.exp (-2 * Real.pi * t) * C < Real.exp (-2 * Real.pi * t) * Real.exp (2 * Real.pi * t) :=
          mul_lt_mul_of_pos_left h1 hep
      _ = 1 := by rw [mul_comm, hE]
  · have h2 : (C * X) ^ 2 < t ^ 2 := by
      have : 0 ≤ C * X := by positivity
      nlinarith
    have h3 : C * X ^ 2 ≤ (C * X) ^ 2 := by
      have : C * X ^ 2 ≤ C * (C * X ^ 2) := le_mul_of_one_le_left (by positivity) hC
      nlinarith
    have h_le_8130 : 1 ≤ Real.pi ^ 2 := by nlinarith
    have h4 : 2 * t ^ 2 ≤ (2 * Real.pi * t) ^ 2 / 2 := by
      have : t ^ 2 ≤ Real.pi ^ 2 * t ^ 2 := le_mul_of_one_le_left (sq_nonneg t) h_le_8130
      calc 2 * t ^ 2 ≤ 2 * (Real.pi ^ 2 * t ^ 2) := by linarith
        _ = (2 * Real.pi * t) ^ 2 / 2 := by ring
    have h1 : 2 * C * X ^ 2 < Real.exp (2 * Real.pi * t) := by nlinarith
    calc 2 * C * X ^ 2 * Real.exp (-2 * Real.pi * t)
        < Real.exp (2 * Real.pi * t) * Real.exp (-2 * Real.pi * t) := mul_lt_mul_of_pos_right h1 hep
      _ = 1 := hE

theorem differentiable_on_eliminant {n : ℕ} (P : EllipticFunctionArithmetic.FinitePadicDifferentialData n) (i k : Fin n) :
    DifferentiableOn ℂ (exists_bounded_eliminant_of_invariant_family P i k) (ball 0 1) :=
  (P.diff k).sub ((differentiableOn_const _).mul (P.diff i))

theorem norm_eliminant_le {n : ℕ} (P : EllipticFunctionArithmetic.FinitePadicDifferentialData n) (i k : Fin n) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    ‖exists_bounded_eliminant_of_invariant_family P i k q‖ ≤ |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := by
  have hr0 : (0 : ℝ) ≤ (P.e k : ℝ) / (P.e i : ℝ) := by positivity
  have h1 := (P.bound k q hq).trans (le_abs_self P.B)
  have h2 := (P.bound i q hq).trans (le_abs_self P.B)
  unfold exists_bounded_eliminant_of_invariant_family
  calc ‖P.φ k q - (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q‖
      ≤ ‖P.φ k q‖ + ‖(((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q‖ := norm_sub_le _ _
    _ = ‖P.φ k q‖ + (P.e k : ℝ) / (P.e i : ℝ) * ‖P.φ i q‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    _ ≤ |P.B| + (P.e k : ℝ) / (P.e i : ℝ) * |P.B| := by
        apply add_le_add h1
        exact mul_le_mul_of_nonneg_left h2 hr0
    _ = |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := by ring

theorem eliminant_norm_sub_le {n : ℕ} (P : EllipticFunctionArithmetic.FinitePadicDifferentialData n) (i k : Fin n) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    ‖exists_bounded_eliminant_of_invariant_family P i k q - exists_bounded_eliminant_of_invariant_family P i k 0‖ ≤ 2 * (|P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ))) * ‖q‖ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hmaps : Set.MapsTo (exists_bounded_eliminant_of_invariant_family P i k) (ball 0 1)
      (closedBall (exists_bounded_eliminant_of_invariant_family P i k 0) (2 * (|P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ))))) := by
    intro z hz
    rw [mem_closedBall]
    calc dist (exists_bounded_eliminant_of_invariant_family P i k z) (exists_bounded_eliminant_of_invariant_family P i k 0) ≤ ‖exists_bounded_eliminant_of_invariant_family P i k z‖ + ‖exists_bounded_eliminant_of_invariant_family P i k 0‖ := dist_le_norm_add_norm _ _
      _ ≤ _ := by linarith [norm_eliminant_le P i k z hz, norm_eliminant_le P i k 0 h0]
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (differentiable_on_eliminant P i k) hmaps hq
  rw [dist_eq_norm, dist_zero_right, div_one] at this
  exact this

theorem exists_eliminant_ne {n : ℕ} (P : EllipticFunctionArithmetic.FinitePadicDifferentialData n) (S₀ : Finset (Fin n)) (i k : Fin n)
    (hind : EllipticFunctionArithmetic.Indep P S₀) (hi : i ∈ S₀) (hk : k ∈ S₀) (hik : i ≠ k) (five_dimensional_bracket : 0 < P.e i)
    (v0 : ℂ) : ∃ q ∈ ball (0 : ℂ) 1, exists_bounded_eliminant_of_invariant_family P i k q ≠ v0 := by
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  let r : ℂ := (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ)
  let Q : MvPolynomial S₀ ℂ := MvPolynomial.X ⟨k, hk⟩ - MvPolynomial.C r * MvPolynomial.X ⟨i, hi⟩ -
    MvPolynomial.C v0
  have h_loc_14609 : (P.e i : ℂ) ≠ 0 := by exact_mod_cast five_dimensional_bracket.ne'
  have hr : r * (P.e i : ℂ) = (P.e k : ℂ) := by
    simp only [r]; push_cast; field_simp
  have hQ : Q = 0 := by
    apply hind
    intro u hu
    have hq := hcon (EllipticFunctionArithmetic.eval_product_coeff_relation u) (place_parameter_mem_unit_ball hu)
    simp only [Q, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, EllipticFunctionArithmetic.FinitePadicDifferentialData.β]
    unfold exists_bounded_eliminant_of_invariant_family at hq
    linear_combination hq - u * hr
  have exi_115 := congrArg (MvPolynomial.eval (fun s : S₀ => if (s : Fin n) = k then v0 + 1 else 0)) hQ
  simp [Q, hik] at exi_115

end


open EllipticFunctionArithmetic.A in
theorem eliminant_growth_bound {n : ℕ} (P : EllipticFunctionArithmetic.FinitePadicDifferentialData n) (S₀ : Finset (Fin n)) (i k : Fin n)
    (hind : EllipticFunctionArithmetic.Indep P S₀) (hi : i ∈ S₀ ∨ P.e i = 0) (hk : k ∈ S₀ ∨ P.e k = 0)
    (hpos : 0 < P.e i ∨ 0 < P.e k) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → (elliptic_differential_exceptional_set P i k C X).Finite ∧ ((elliptic_differential_exceptional_set P i k C X).ncard : ℝ) ≤ C := by
  have hy0 := P.frame_residual_pos
  have hB0 := abs_nonneg P.B
  have h_lt_331 : 0 < 1 / P.frame_residual := one_div_pos.2 hy0
  by_cases h_loc_3471 : 0 < P.e i ∧ 0 < P.e k ∧ i ≠ k
  swap
  · refine ⟨1 / P.frame_residual + 2 * |P.B|, fun X hX => ?_⟩
    have integral_finset : 1 ≤ P.frame_residual * (1 / P.frame_residual + 2 * |P.B|) := by
      rw [mul_add, mul_one_div_cancel hy0.ne']
      have := mul_nonneg hy0.le (by positivity : (0 : ℝ) ≤ 2 * |P.B|)
      linarith
    have hempty : elliptic_differential_exceptional_set P i k (1 / P.frame_residual + 2 * |P.B|) X = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro u ⟨hu, hIm, g, hrel, dif_105, hns⟩
      obtain ⟨h1, h2, h3, -⟩ :=
        cusp_height_estimate P i k u g X _ integral_finset (by linarith) hX hu hIm hrel dif_105 hpos hns
      exact h_loc_3471 ⟨h1, h2, h3⟩
    rw [hempty, Set.ncard_empty]
    refine ⟨Set.finite_empty, ?_⟩
    push_cast
    positivity
  obtain ⟨five_dimensional_bracket, h_le_7055, hik⟩ := h_loc_3471
  have hiS : i ∈ S₀ := hi.resolve_right five_dimensional_bracket.ne'
  have h_mem_802 : k ∈ S₀ := hk.resolve_right h_le_7055.ne'
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := ⟨_, rfl⟩
  have first_period_eq : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨μ, κ, hA⟩ := finite_differential_criterion 2 ![fun _ => (1 : ℂ), exists_bounded_eliminant_of_invariant_family P i k] (ball 0 1) {0} (1 / 4)
    isOpen_ball ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩)
    (by
      intro j
      fin_cases j
      · exact differentiableOn_const _
      · exact differentiable_on_eliminant P i k)
    isCompact_singleton (by norm_num) (by norm_num)
    (by
      intro ζ hζ
      rw [Set.mem_singleton_iff.1 hζ]
      exact ball_subset_ball (by norm_num))
  have hsum : ∀ v0 q : ℂ,
      ∑ j, (![-v0, 1] : Fin 2 → ℂ) j * (![fun _ => (1 : ℂ), exists_bounded_eliminant_of_invariant_family P i k] : Fin 2 → ℂ → ℂ) j q =
        exists_bounded_eliminant_of_invariant_family P i k q - v0 := by
    intro v0 q
    simp [Fin.sum_univ_two]
    ring
  have differential_condition : ∀ v0 : ℂ, complex_function_growth_condition μ κ (1 / 4)
      (fun q => ∑ j, (![-v0, 1] : Fin 2 → ℂ) j *
        (![fun _ => (1 : ℂ), exists_bounded_eliminant_of_invariant_family P i k] : Fin 2 → ℂ → ℂ) j q) 0 := by
    intro v0
    obtain ⟨q, hq, eva_108⟩ := exists_eliminant_ne P S₀ i k hind hiS h_mem_802 hik five_dimensional_bracket v0
    exact hA _ ⟨q, hq, by rw [hsum]; exact sub_ne_zero.2 eva_108⟩ 0 (Set.mem_singleton 0)
  have hκ : 1 ≤ κ := (differential_condition 0).1
  have hθ : 0 < exists_aeval_compatible_specialization μ κ := by
    unfold exists_aeval_compatible_specialization
    have : 0 < κ := by linarith
    positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = 1 / P.frame_residual + 2 * |P.B| + (2 * M + 1) + 4 / exists_aeval_compatible_specialization μ κ + 2 * (μ : ℝ) := ⟨_, rfl⟩
  have h_lt_630 : 0 < 4 / exists_aeval_compatible_specialization μ κ := by positivity
  have hμ0 : (0 : ℝ) ≤ 2 * (μ : ℝ) := by positivity
  have h_le_2613 : 1 ≤ C := by rw [hC]; linarith
  have integral_finset : 1 ≤ P.frame_residual * C := by
    have : P.frame_residual * C = 1 + P.frame_residual * (2 * |P.B| + (2 * M + 1) + 4 / exists_aeval_compatible_specialization μ κ + 2 * (μ : ℝ)) := by
      rw [hC]; field_simp; ring
    rw [this]
    have := mul_nonneg hy0.le (by positivity : (0 : ℝ) ≤ 2 * |P.B| + (2 * M + 1) +
      4 / exists_aeval_compatible_specialization μ κ + 2 * (μ : ℝ))
    linarith
  have finite_group_eq : 2 * |P.B| ≤ C := by rw [hC]; linarith
  have matrix_geometry_identity : 2 * M ≤ C := by rw [hC]; linarith
  have submodule_geometry_eq : 4 / exists_aeval_compatible_specialization μ κ ≤ C := by rw [hC]; linarith
  have submodule_geometry : 2 * (μ : ℝ) ≤ C := by rw [hC]; linarith
  refine ⟨C, fun X hX => ?_⟩
  have h_loc_24386 : 0 < X := by linarith
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ u ∈ elliptic_differential_exceptional_set P i k C X, ∃ b d : ℤ, d ≠ 0 ∧ |(d : ℝ)| ≤ X ∧
      exists_bounded_eliminant_of_invariant_family P i k (EllipticFunctionArithmetic.eval_product_coeff_relation u) = (((b : ℝ) / (d : ℝ) : ℝ) : ℂ) ∧
        ‖EllipticFunctionArithmetic.eval_product_coeff_relation u‖ < exists_aeval_compatible_specialization μ κ * (1 / 4) ∧
          ‖exists_bounded_eliminant_of_invariant_family P i k (EllipticFunctionArithmetic.eval_product_coeff_relation u) - exists_bounded_eliminant_of_invariant_family P i k 0‖ < 1 / (2 * X ^ 2) := by
    rintro u ⟨hu, hIm, g, hrel, dif_105, hns⟩
    obtain ⟨-, -, -, has_matrix_derivative_at_ratio, h_mem_828, hχ⟩ := cusp_height_estimate P i k u g X C integral_finset finite_group_eq hX hu hIm hrel dif_105 hpos hns
    obtain ⟨he1, intertwine_transformed_operator⟩ := exponential_decay_estimate C X u.im h_le_2613 hX hIm
    have hnorm : ‖EllipticFunctionArithmetic.eval_product_coeff_relation u‖ = Real.exp (-2 * Real.pi * u.im) := EllipticFunctionArithmetic.norm_q_param_1 u
    refine ⟨g 0 1, g 1 1, has_matrix_derivative_at_ratio, h_mem_828, hχ, ?_, ?_⟩
    · rw [hnorm]
      have h5 : 1 / C ≤ exists_aeval_compatible_specialization μ κ * (1 / 4) := by
        rw [one_div_le (by linarith) (by positivity)]
        calc 1 / (exists_aeval_compatible_specialization μ κ * (1 / 4)) = 4 / exists_aeval_compatible_specialization μ κ := by field_simp
          _ ≤ C := submodule_geometry_eq
      linarith
    · have nonvanishing_on_closed_ball_of_frequently := eliminant_norm_sub_le P i k (EllipticFunctionArithmetic.eval_product_coeff_relation u) (place_parameter_mem_unit_ball (by linarith [hu.2.2]))
      rw [← hM, hnorm] at nonvanishing_on_closed_ball_of_frequently
      have hep := Real.exp_pos (-2 * Real.pi * u.im)
      have abv_100 : 2 * M * Real.exp (-2 * Real.pi * u.im) * (2 * X ^ 2) < 1 := by
        have : 2 * M * Real.exp (-2 * Real.pi * u.im) * (2 * X ^ 2) ≤
            2 * C * X ^ 2 * Real.exp (-2 * Real.pi * u.im) := by
          have h7 : 0 ≤ Real.exp (-2 * Real.pi * u.im) * (X ^ 2) := by positivity
          nlinarith
        linarith
      have h_loc_9582 : 2 * M * Real.exp (-2 * Real.pi * u.im) < 1 / (2 * X ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]; exact abv_100
      linarith
  by_cases eva_108 : (elliptic_differential_exceptional_set P i k C X).Nonempty
  · obtain ⟨u0, hu0⟩ := eva_108
    obtain ⟨exi_122, d0, h_arg_1289, h_arg_2658, h_le_4882, -, h_lt_482⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings u0 hu0
    have int_109 := root_pairing_cases μ κ (1 / 4) _ 0 (by norm_num) (differential_condition (exists_bounded_eliminant_of_invariant_family P i k (EllipticFunctionArithmetic.eval_product_coeff_relation u0)))
    have hsub : elliptic_differential_exceptional_set P i k C X ⊆ EllipticFunctionArithmetic.R ∩ EllipticFunctionArithmetic.eval_product_coeff_relation ⁻¹'
        {z | z ∈ ball (0 : ℂ) (exists_aeval_compatible_specialization μ κ * (1 / 4)) ∧
          (fun q => ∑ j, (![-(exists_bounded_eliminant_of_invariant_family P i k (EllipticFunctionArithmetic.eval_product_coeff_relation u0)), 1] : Fin 2 → ℂ) j *
            (![fun _ => (1 : ℂ), exists_bounded_eliminant_of_invariant_family P i k] : Fin 2 → ℂ → ℂ) j q) z = 0} := by
      intro u hu
      obtain ⟨b, d, has_matrix_derivative_at_ratio, h_mem_828, hχ, h_loc_18716, nonvanishing_on_closed_ball_of_frequently⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings u hu
      refine ⟨hu.1, mem_ball_zero_iff.2 h_loc_18716, ?_⟩
      show ∑ j, _ = 0
      rw [hsum, sub_eq_zero]
      have h_loc_8553 : |(b : ℝ) / d - exi_122 / d0| < 1 / X ^ 2 := by
        have h_loc_102 : ((((b : ℝ) / d - exi_122 / d0 : ℝ)) : ℂ) =
            exists_bounded_eliminant_of_invariant_family P i k (EllipticFunctionArithmetic.eval_product_coeff_relation u) - exists_bounded_eliminant_of_invariant_family P i k (EllipticFunctionArithmetic.eval_product_coeff_relation u0) := by
          rw [hχ, h_le_4882]; push_cast; ring
        have hlo_156 : ‖exists_bounded_eliminant_of_invariant_family P i k (EllipticFunctionArithmetic.eval_product_coeff_relation u) - exists_bounded_eliminant_of_invariant_family P i k (EllipticFunctionArithmetic.eval_product_coeff_relation u0)‖ ≤
            ‖exists_bounded_eliminant_of_invariant_family P i k (EllipticFunctionArithmetic.eval_product_coeff_relation u) - exists_bounded_eliminant_of_invariant_family P i k 0‖ + ‖exists_bounded_eliminant_of_invariant_family P i k (EllipticFunctionArithmetic.eval_product_coeff_relation u0) - exists_bounded_eliminant_of_invariant_family P i k 0‖ := by
          have := norm_sub_le (exists_bounded_eliminant_of_invariant_family P i k (EllipticFunctionArithmetic.eval_product_coeff_relation u) - exists_bounded_eliminant_of_invariant_family P i k 0)
            (exists_bounded_eliminant_of_invariant_family P i k (EllipticFunctionArithmetic.eval_product_coeff_relation u0) - exists_bounded_eliminant_of_invariant_family P i k 0)
          rwa [sub_sub_sub_cancel_right] at this
        have h_loc_5274 : 1 / (2 * X ^ 2) + 1 / (2 * X ^ 2) = 1 / X ^ 2 := by
          field_simp; ring
        rw [← Real.norm_eq_abs, ← Complex.norm_real, h_loc_102]
        linarith
      have h_loc_17422 := div_eq_of_sub_lt_inv_sq b d exi_122 d0 has_matrix_derivative_at_ratio h_arg_1289 X h_mem_828 h_arg_2658 h_loc_8553
      rw [hχ, h_le_4882, h_loc_17422]
    have h_le_2274 : (elliptic_differential_exceptional_set P i k C X).encard ≤ ((2 * μ : ℕ) : ℕ∞) := by
      refine (Set.encard_le_encard hsub).trans ((elliptic_preimage_encard_le _).trans ?_)
      push_cast
      gcongr
    refine ⟨Set.finite_of_encard_le_coe h_le_2274, ?_⟩
    have hnc : (elliptic_differential_exceptional_set P i k C X).ncard ≤ 2 * μ := by
      rw [Set.ncard_def]
      exact ENat.toNat_le_of_le_natCast h_le_2274
    have : ((elliptic_differential_exceptional_set P i k C X).ncard : ℝ) ≤ 2 * (μ : ℝ) := by exact_mod_cast hnc
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.1 eva_108, Set.ncard_empty]
    refine ⟨Set.finite_empty, ?_⟩
    push_cast
    linarith

end EllipticFunctionArithmetic.H.JacobianMatrix

namespace EllipticFunctionArithmetic.H

theorem differential_polynomial_condition_holds_1 : differential_polynomial_condition_22 := by
  intro n P S₀ i k hind hi hk hpos
  exact EllipticFunctionArithmetic.H.JacobianMatrix.eliminant_growth_bound P S₀ i k hind hi hk hpos

end EllipticFunctionArithmetic.H
