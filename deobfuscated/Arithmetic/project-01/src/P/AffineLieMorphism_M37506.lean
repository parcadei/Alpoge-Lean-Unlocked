import Mathlib
import P.NumberFieldCoordinateConditions_M83901
import P.ExistsSumVariablesMul_M90909
import P.BetaMemCompatiblePoints_M51130
import P.DerivEqSubBaseValue_M40863

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.I.MatrixDifferential_1

open Metric Filter Topology
open scoped MatrixGroups

noncomputable section

def transformed_component {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) (α : ℂ → Fin n → ℂ) : ℂ → ℂ :=
  fun u => projective_residue_value θ (α u i) (α u k)

def AffineLieMorphism (g : SL(2, ℤ)) : ℝ :=
  |((g 0 0 : ℤ) : ℝ)| + |((g 0 1 : ℤ) : ℝ)| + |((g 1 0 : ℤ) : ℝ)| + |((g 1 1 : ℤ) : ℝ)|

theorem mobius_constant_nonneg (g : SL(2, ℤ)) : 0 ≤ AffineLieMorphism g := by unfold AffineLieMorphism; positivity

theorem norm_subspace_weight_le (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z w : ℂ, ‖subspace_weight θ z w‖ ≤ K * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2 := by
  set T : ℝ := ∑ m : Fin 3, ∑ j : Fin 3, ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ with hT
  have adj_101 : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨6 * T, by positivity, fun z w => ?_⟩
  have h_loc_8439 := norm_nonneg z
  have hw0 := norm_nonneg w
  have wed_100 : ∀ m : Fin 3, ‖(![z ^ 2, -2 * z, 1] : Fin 3 → ℂ) m‖ ≤ 2 * (1 + ‖z‖) ^ 2 := by
    intro m
    fin_cases m
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, norm_pow]; nlinarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, norm_mul, norm_neg,
        Complex.norm_ofNat]; nlinarith
    · simp only [Fin.reduceFinMk, Matrix.cons_val, norm_one]; nlinarith
  have h_loc_3150 : ∀ j : Fin 3, ‖complex_coordinate_transform_2 θ ![z ^ 2, -2 * z, 1] j‖ ≤ 2 * (1 + ‖z‖) ^ 2 * T := by
    intro j
    calc ‖complex_coordinate_transform_2 θ ![z ^ 2, -2 * z, 1] j‖
        ≤ ∑ m : Fin 3, ‖(![z ^ 2, -2 * z, 1] : Fin 3 → ℂ) m * ((θ (Pi.single m 1) j : ℚ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m : Fin 3, 2 * (1 + ‖z‖) ^ 2 * ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ := by
          gcongr with m
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (wed_100 m) (norm_nonneg _)
      _ = 2 * (1 + ‖z‖) ^ 2 * ∑ m : Fin 3, ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (1 + ‖z‖) ^ 2 * T := by
          gcongr
          exact Finset.sum_le_sum fun m _ =>
            Finset.single_le_sum (f := fun j => ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  set p := complex_coordinate_transform_2 θ ![z ^ 2, -2 * z, 1] with hp
  have e : subspace_weight θ z w = p 0 + p 1 * w + p 2 * w ^ 2 := rfl
  rw [e]
  have h0 := h_loc_3150 0
  have h1 := h_loc_3150 1
  have h2 := h_loc_3150 2
  have hA : 0 ≤ 2 * (1 + ‖z‖) ^ 2 * T := by positivity
  calc ‖p 0 + p 1 * w + p 2 * w ^ 2‖ ≤ ‖p 0‖ + ‖p 1‖ * ‖w‖ + ‖p 2‖ * ‖w‖ ^ 2 := by
        calc _ ≤ ‖p 0 + p 1 * w‖ + ‖p 2 * w ^ 2‖ := norm_add_le _ _
          _ ≤ ‖p 0‖ + ‖p 1 * w‖ + ‖p 2 * w ^ 2‖ := by gcongr; exact norm_add_le _ _
          _ = _ := by rw [norm_mul, norm_mul, norm_pow]
    _ ≤ 2 * (1 + ‖z‖) ^ 2 * T + 2 * (1 + ‖z‖) ^ 2 * T * ‖w‖ +
          2 * (1 + ‖z‖) ^ 2 * T * ‖w‖ ^ 2 := by gcongr
    _ ≤ 6 * T * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2 := by
        have hx : 1 + ‖w‖ + ‖w‖ ^ 2 ≤ 3 * (1 + ‖w‖) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hx hA]

theorem mobius_transform_norm_bound (g : SL(2, ℤ)) (z : ℂ) :
    (1 + ‖exists_polynomial_mobius_transform g z‖) * ‖(g 1 0 : ℂ) * z + (g 1 1 : ℂ)‖ ≤ AffineLieMorphism g * (1 + ‖z‖) := by
  set D := (g 1 0 : ℂ) * z + (g 1 1 : ℂ) with hD
  set N := (g 0 0 : ℂ) * z + (g 0 1 : ℂ) with hN
  have hm : exists_polynomial_mobius_transform g z = N / D := rfl
  have h1 : ‖exists_polynomial_mobius_transform g z‖ * ‖D‖ ≤ ‖N‖ := by
    rw [hm, norm_div]
    rcases eq_or_ne ‖D‖ 0 with h | h
    · rw [h]; simp
    · rw [div_mul_cancel₀ _ h]
  have h_le_2509 : ‖N‖ ≤ |((g 0 0 : ℤ) : ℝ)| * ‖z‖ + |((g 0 1 : ℤ) : ℝ)| := by
    calc ‖N‖ ≤ ‖(g 0 0 : ℂ) * z‖ + ‖((g 0 1 : ℤ) : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  have h_loc_20842 : ‖D‖ ≤ |((g 1 0 : ℤ) : ℝ)| * ‖z‖ + |((g 1 1 : ℤ) : ℝ)| := by
    calc ‖D‖ ≤ ‖(g 1 0 : ℂ) * z‖ + ‖((g 1 1 : ℤ) : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  have a1 := abs_nonneg ((g 0 0 : ℤ) : ℝ)
  have a2 := abs_nonneg ((g 0 1 : ℤ) : ℝ)
  have a3 := abs_nonneg ((g 1 0 : ℤ) : ℝ)
  have le_one_sub_inv_mul := abs_nonneg ((g 1 1 : ℤ) : ℝ)
  have hz := norm_nonneg z
  unfold AffineLieMorphism
  nlinarith

theorem norm_projective_residue_le (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) {K : ℝ} (h_arg_3373 : 0 ≤ K)
    (hK : ∀ z w : ℂ, ‖subspace_weight θ z w‖ ≤ K * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2) (g h : SL(2, ℤ))
    {z w : ℂ} (hz : z ∈ matrix_point_compatibility) (hw : w ∈ matrix_point_compatibility) :
    ‖projective_residue_value θ (exists_polynomial_mobius_transform g z) (exists_polynomial_mobius_transform h w)‖ ≤
      K ^ 6 * (AffineLieMorphism g * (1 + ‖z‖)) ^ 12 * (AffineLieMorphism h * (1 + ‖w‖)) ^ 12 * ‖complex_factor z‖ * ‖complex_factor w‖ := by
  set Dg := (g 1 0 : ℂ) * z + (g 1 1 : ℂ)
  set evaluation_hom_condition := (h 1 0 : ℂ) * w + (h 1 1 : ℂ)
  have e : ‖projective_residue_value θ (exists_polynomial_mobius_transform g z) (exists_polynomial_mobius_transform h w)‖ =
      (‖subspace_weight θ (exists_polynomial_mobius_transform g z) (exists_polynomial_mobius_transform h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖evaluation_hom_condition‖ ^ 12) * ‖complex_factor z‖ * ‖complex_factor w‖ := by
    simp only [projective_residue_value, MatrixAction_1.discriminant_mobius g hz, MatrixAction_1.discriminant_mobius h hw, norm_mul,
      norm_pow]
    ring
  have e2 : ‖subspace_weight θ (exists_polynomial_mobius_transform g z) (exists_polynomial_mobius_transform h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖evaluation_hom_condition‖ ^ 12 ≤
      K ^ 6 * (AffineLieMorphism g * (1 + ‖z‖)) ^ 12 * (AffineLieMorphism h * (1 + ‖w‖)) ^ 12 := by
    have h1 := hK (exists_polynomial_mobius_transform g z) (exists_polynomial_mobius_transform h w)
    have h2 := mobius_transform_norm_bound g z
    have h3 := mobius_transform_norm_bound h w
    calc ‖subspace_weight θ (exists_polynomial_mobius_transform g z) (exists_polynomial_mobius_transform h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖evaluation_hom_condition‖ ^ 12
        ≤ (K * (1 + ‖exists_polynomial_mobius_transform g z‖) ^ 2 * (1 + ‖exists_polynomial_mobius_transform h w‖) ^ 2) ^ 6 * ‖Dg‖ ^ 12 * ‖evaluation_hom_condition‖ ^ 12 := by
          gcongr
      _ = K ^ 6 * ((1 + ‖exists_polynomial_mobius_transform g z‖) * ‖Dg‖) ^ 12 * ((1 + ‖exists_polynomial_mobius_transform h w‖) * ‖evaluation_hom_condition‖) ^ 12 := by ring
      _ ≤ _ := by gcongr
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e2 (norm_nonneg _)) (norm_nonneg _)

theorem discriminant_exp_decay {n : ℕ} (P : FinitePadicDifferentialData n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ matrix_point_compatibility, ∀ j : Fin n,
      ‖complex_factor (P.β u j)‖ ≤ C * Real.exp (-2 * Real.pi * ((P.e j : ℝ) * u.im)) := by
  obtain ⟨C, hC⟩ := EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate.2.2.1 P.frame_residual P.frame_residual_pos
  refine ⟨max C 0, le_max_right _ _, fun u hu j => ?_⟩
  have hb := EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points P hu j
  have has_fderiv_at_im_of_has_deriv_at := EllipticFunctionArithmetic.P.PolynomialDifferentials_1.imaginary_part_period_formula P hu j
  have hφ := P.residual_le_im j (eval_product_coeff_relation u) (EllipticFunctionArithmetic.P.PolynomialDifferentials_1.place_parameter_mem_unit_ball hu)
  let τ : UpperHalfPlane := ⟨P.β u j, hb⟩
  have hΔ : complex_factor (P.β u j) = ModularForm.discriminant τ := by
    simp only [complex_factor]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hb]
  have h1 := hC τ has_fderiv_at_im_of_has_deriv_at
  have hIm : (P.e j : ℝ) * u.im ≤ (P.β u j).im := by
    simp only [FinitePadicDifferentialData.β, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, add_zero]
    linarith [P.frame_residual_pos]
  rw [hΔ]
  calc ‖ModularForm.discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im) := h1
    _ ≤ max C 0 * Real.exp (-2 * Real.pi * τ.im) := by gcongr; exact le_max_left _ _
    _ ≤ max C 0 * Real.exp (-2 * Real.pi * ((P.e j : ℝ) * u.im)) := by
        apply mul_le_mul_of_nonneg_left _ (le_max_right C 0)
        apply Real.exp_le_exp.mpr
        have hτ : τ.im = (P.β u j).im := rfl
        rw [hτ]
        nlinarith [Real.pi_pos]

theorem norm_beta_le {n : ℕ} (P : FinitePadicDifferentialData n) {u : ℂ} (hu : u ∈ matrix_point_compatibility) (j : Fin n) :
    ‖P.β u j‖ ≤ (P.e j : ℝ) * ‖u‖ + |P.B| := by
  have h := P.bound j (eval_product_coeff_relation u) (EllipticFunctionArithmetic.P.PolynomialDifferentials_1.place_parameter_mem_unit_ball hu)
  calc ‖P.β u j‖ ≤ ‖(P.e j : ℂ) * u‖ + ‖P.φ j (eval_product_coeff_relation u)‖ := norm_add_le _ _
    _ ≤ (P.e j : ℝ) * ‖u‖ + |P.B| := by
        rw [norm_mul, Complex.norm_natCast]
        gcongr
        exact h.trans (le_abs_self _)


theorem transformed_component_bound {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) (γ : Fin n → SL(2, ℤ))
    (P : FinitePadicDifferentialData n) :
    ∃ K : ℝ, (∀ u ∈ matrix_point_compatibility, |u.re| ≤ 1 → ‖transformed_component θ i k (modular_coordinate_family γ P) u‖ ≤ K) ∧
      (1 ≤ P.e i → ∀ u ∈ matrix_point_compatibility, |u.re| ≤ 1 →
        ‖transformed_component θ i k (modular_coordinate_family γ P) u‖ ≤ K * Real.exp (-u.im)) := by
  obtain ⟨K1, h_arg_11863, hK1⟩ := norm_subspace_weight_le θ
  obtain ⟨C, analytic_geometry, hC⟩ := discriminant_exp_decay P
  have h_loc_11844 := mobius_constant_nonneg (γ i)
  have h_loc_21788 := mobius_constant_nonneg (γ k)
  set Q : ℝ := K1 ^ 6 * AffineLieMorphism (γ i) ^ 12 * AffineLieMorphism (γ k) ^ 12 * C ^ 2 with hQ
  have h_ne_zero_368 : 0 ≤ Q := by positivity
  set B' : ℝ := |P.B| with hB'
  have hB0 : 0 ≤ B' := abs_nonneg _
  set E : ℝ := (P.e i : ℝ) + (P.e k : ℝ) with hE
  set A : ℝ := 1 + B' + E with hA
  have five_dimensional_bracket : (0 : ℝ) ≤ P.e i := Nat.cast_nonneg _
  have h_le_7055 : (0 : ℝ) ≤ P.e k := Nat.cast_nonneg _
  have h_ne_zero_861 : 0 ≤ A := by positivity
  set K' : ℝ := Q * A ^ 24 * (Nat.factorial 24 : ℝ) * Real.exp 1 with hK'
  have h_le_3405 : 0 ≤ K' := by positivity
  set K0 : ℝ := Q * (1 + B') ^ 24 with hK0
  clear_value Q B' E A K' K0
  have base : ∀ u ∈ matrix_point_compatibility, ‖transformed_component θ i k (modular_coordinate_family γ P) u‖ ≤
      Q * ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 * Real.exp (-2 * Real.pi * (E * u.im)) := by
    intro u hu
    have hb := norm_projective_residue_le θ h_arg_11863 hK1 (γ i) (γ k) (EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points P hu i)
      (EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points P hu k)
    have hdi := hC u hu i
    have hdk := hC u hu k
    have e1 : transformed_component θ i k (modular_coordinate_family γ P) u = projective_residue_value θ (exists_polynomial_mobius_transform (γ i) (P.β u i)) (exists_polynomial_mobius_transform (γ k) (P.β u k)) := rfl
    rw [e1]
    refine hb.trans ?_
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-2 * Real.pi * (E * u.im)) =
        Real.exp (-2 * Real.pi * ((P.e i : ℝ) * u.im)) *
          Real.exp (-2 * Real.pi * ((P.e k : ℝ) * u.im)) := by
      rw [← Real.exp_add]; congr 1; rw [hE]; ring
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
    have hX : 0 ≤ K1 ^ 6 * (AffineLieMorphism (γ i) * (1 + ‖P.β u i‖)) ^ 12 *
        (AffineLieMorphism (γ k) * (1 + ‖P.β u k‖)) ^ 12 := by positivity
    calc K1 ^ 6 * (AffineLieMorphism (γ i) * (1 + ‖P.β u i‖)) ^ 12 * (AffineLieMorphism (γ k) * (1 + ‖P.β u k‖)) ^ 12 *
          ‖complex_factor (P.β u i)‖ * ‖complex_factor (P.β u k)‖
        ≤ K1 ^ 6 * (AffineLieMorphism (γ i) * (1 + ‖P.β u i‖)) ^ 12 * (AffineLieMorphism (γ k) * (1 + ‖P.β u k‖)) ^ 12 *
          (C * Real.exp (-2 * Real.pi * ((P.e i : ℝ) * u.im))) *
          (C * Real.exp (-2 * Real.pi * ((P.e k : ℝ) * u.im))) := by
          rw [mul_assoc _ ‖complex_factor (P.β u i)‖, mul_assoc _ (C * _)]
          apply mul_le_mul_of_nonneg_left _ hX
          exact mul_le_mul hdi hdk (norm_nonneg _) (by positivity)
      _ = _ := by rw [hQ]; ring
  have key : ∀ u ∈ matrix_point_compatibility, |u.re| ≤ 1 →
      (P.e i + P.e k = 0 → ‖transformed_component θ i k (modular_coordinate_family γ P) u‖ ≤ K0) ∧
        (1 ≤ P.e i + P.e k → ‖transformed_component θ i k (modular_coordinate_family γ P) u‖ ≤ K' * Real.exp (-u.im)) := by
    intro u hu twisted_real_part_cosine_bound
    have hy : 0 < u.im := hu
    have h_loc_6260 : ‖u‖ ≤ 1 + u.im := by
      have h1 := Complex.norm_le_abs_re_add_abs_im u
      rw [abs_of_pos hy] at h1
      exact h1.trans (by linarith only [twisted_real_part_cosine_bound])
    have pri_105 := norm_beta_le P hu i
    have h_loc_1268 := norm_beta_le P hu k
    rw [← hB'] at pri_105 h_loc_1268
    have hu0 := norm_nonneg u
    have hb := base u hu
    constructor
    · intro h0
      have h1 : P.e i = 0 := by omega
      have h2 : P.e k = 0 := by omega
      have h_loc_1940 : E = 0 := by rw [hE, h1, h2]; simp
      rw [h1] at pri_105
      rw [h2] at h_loc_1268
      simp only [Nat.cast_zero, zero_mul, zero_add] at pri_105 h_loc_1268
      rw [h_loc_1940, zero_mul, mul_zero, Real.exp_zero, mul_one] at hb
      refine hb.trans ?_
      rw [hK0]
      apply mul_le_mul_of_nonneg_left _ h_ne_zero_368
      calc ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤ ((1 + B') * (1 + B')) ^ 12 := by
            apply pow_le_pow_left₀ (by positivity)
            exact mul_le_mul (by linarith only [pri_105]) (by linarith only [h_loc_1268]) (by positivity)
              (by positivity)
        _ = (1 + B') ^ 24 := by ring
    · intro h1
      have number_field_polynomial_4 : 1 ≤ E := by
        rw [hE]; exact_mod_cast h1
      have hpi := Real.pi_gt_three
      have hfi : 1 + ‖P.β u i‖ ≤ A * (1 + u.im) := by
        rw [hA, hE]
        nlinarith only [pri_105, h_loc_6260, five_dimensional_bracket, h_le_7055, hB0, hy, mul_nonneg hB0 hy.le, mul_nonneg h_le_7055 hy.le,
          mul_nonneg five_dimensional_bracket hy.le]
      have h_inj_122 : 1 + ‖P.β u k‖ ≤ A * (1 + u.im) := by
        rw [hA, hE]
        nlinarith only [h_loc_1268, h_loc_6260, five_dimensional_bracket, h_le_7055, hB0, hy, mul_nonneg hB0 hy.le, mul_nonneg h_le_7055 hy.le,
          mul_nonneg five_dimensional_bracket hy.le]
      have ten_101 : ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤ A ^ 24 * (1 + u.im) ^ 24 := by
        calc ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤
              ((A * (1 + u.im)) * (A * (1 + u.im))) ^ 12 := by
              apply pow_le_pow_left₀ (by positivity)
              exact mul_le_mul hfi h_inj_122 (by positivity) (by positivity)
          _ = A ^ 24 * (1 + u.im) ^ 24 := by ring
      have h_le_370 : Real.exp (-2 * Real.pi * (E * u.im)) ≤ Real.exp (-2 * Real.pi * u.im) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [number_field_polynomial_4, mul_pos Real.pi_pos hy]
      have hfac : (1 + u.im) ^ 24 ≤ (Nat.factorial 24 : ℝ) * Real.exp (1 + u.im) := by
        have := Real.pow_div_factorial_le_exp (x := 1 + u.im) (by linarith only [hy]) 24
        rw [div_le_iff₀ (by positivity)] at this
        rw [mul_comm]; exact this
      have hlast : Real.exp (1 + u.im) * Real.exp (-2 * Real.pi * u.im) ≤
          Real.exp 1 * Real.exp (-u.im) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [hpi, hy]
      refine hb.trans ?_
      calc Q * ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 * Real.exp (-2 * Real.pi * (E * u.im))
          ≤ Q * (A ^ 24 * ((Nat.factorial 24 : ℝ) * Real.exp (1 + u.im))) *
              Real.exp (-2 * Real.pi * u.im) := by
            apply mul_le_mul _ h_le_370 (by positivity) (by positivity)
            apply mul_le_mul_of_nonneg_left _ h_ne_zero_368
            exact ten_101.trans (mul_le_mul_of_nonneg_left hfac (by positivity))
        _ = Q * A ^ 24 * (Nat.factorial 24 : ℝ) *
              (Real.exp (1 + u.im) * Real.exp (-2 * Real.pi * u.im)) := by ring
        _ ≤ Q * A ^ 24 * (Nat.factorial 24 : ℝ) * (Real.exp 1 * Real.exp (-u.im)) :=
            mul_le_mul_of_nonneg_left hlast (by positivity)
        _ = K' * Real.exp (-u.im) := by rw [hK']; ring
  refine ⟨max K0 K', fun u hu twisted_real_part_cosine_bound => ?_, fun h1 u hu twisted_real_part_cosine_bound => ?_⟩
  · rcases Nat.eq_zero_or_pos (P.e i + P.e k) with h | h
    · exact ((key u hu twisted_real_part_cosine_bound).1 h).trans (le_max_left _ _)
    · have := (key u hu twisted_real_part_cosine_bound).2 h
      have hex : Real.exp (-u.im) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have : 0 < u.im := hu; linarith only [this]
      calc _ ≤ K' * Real.exp (-u.im) := this
        _ ≤ K' * 1 := mul_le_mul_of_nonneg_left hex h_le_3405
        _ ≤ max K0 K' := by rw [mul_one]; exact le_max_right _ _
  · have := (key u hu twisted_real_part_cosine_bound).2 (by omega)
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end

end EllipticFunctionArithmetic.I.MatrixDifferential_1
