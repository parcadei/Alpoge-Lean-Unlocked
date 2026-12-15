module

public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.MatrixBoundsOfEntrywiseApprox_M44548
public import P.SubmoduleLeOfPrimeScale_M54925
public import P.InterpolantZero_M45267
public import P.ArithmeticFunctionFamilyOfIntertwining_M16723
public import P.DerivationComplementOfBracket_M78807
public import P.FgAdjoinAndIsTranscendenceBasis_M41338

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeMeasures_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} {N : Sig_100 M}

theorem padic_unit_power_estimate (measure_singleton_zero : ∀ a, N.up.exists_computable_theta_level {a} = 0) {y : M.F}
    (h : ∀ j i : ℕ, MatrixNormScaling (N.fif_100 fun a => integer_indexed_coefficients (padic_matrix_set_transform p) (-1) (-1) i (dis_103 p j a)) y y (i / (p : ℝ) ^ j))
    (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) (ht : (t : padic_matrix_set_transform p) ^ p ^ D ≠ 1) :
    Ari_102.Pri_101.SquareCornerBounds (level_point_action N y ((t : padic_matrix_set_transform p) ^ p ^ D : padic_matrix_set_transform p)) (unit_action_hom (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set Λ : ℝ≥0 := (p : ℝ≥0) ^ D with hΛ
  have h_le_3902 : Λ ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp)
  have h_le_7458 : (Λ : ℝ) = (p : ℝ) ^ D := by rw [hΛ]; push_cast; rfl
  have h_lt_1291 : (0 : ℝ) < Λ := by rw [h_le_7458]; exact pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hp) D
  obtain ⟨G, -, pairing_neg_left, has_independent_restrictions, hlt⟩ := N.exi_147 hp D
  set b : M.F := PolynomialIntegration_1.scale_element 0 (Λ • y) with h_arg_12842
  have hb : ∀ a, b.step a = (Λ • y).step (⌈a⌉ : ℤ) := fun a => by
    rw [h_arg_12842, PolynomialIntegration_1.shifted_step_apply, sub_zero]
  have hint : ∀ a, b.step a = b.step (⌈a⌉ : ℤ) := fun a => by rw [hb, hb, Int.ceil_intCast]
  have hsy : ∀ a, (Λ • y).step a = y.step (a / Λ) := fun a => Mri_100.smul_step_bounds h_le_3902 y a
  have low : ∀ n, MatrixSubmodules_1.compatible_subobject_action (fun l : ℤ => b.step l) n (G.fif_100 (integer_indexed_coefficients (padic_matrix_set_transform p) (-1) (-1) n)) := by
    intro n l
    show (b.step (l : ℝ)).transform_submodule (G.fif_100 (integer_indexed_coefficients (padic_matrix_set_transform p) (-1) (-1) n)) ≤ b.step ((l - n : ℤ) : ℝ)
    rw [pairing_neg_left, hb, hb, Int.ceil_intCast, Int.ceil_intCast, hsy, hsy]
    have e : (((l - n : ℤ) : ℝ) / Λ) = (l : ℝ) / Λ - n / (p : ℝ) ^ D := by
      rw [← h_le_7458]; push_cast; field_simp
    rw [e]
    exact h D n ((l : ℝ) / Λ)
  have exc_101 : (t : padic_matrix_set_transform p) ≠ 0 := t.ne_zero
  have mem_base_of_mem_dvr_localizations : (t : padic_matrix_set_transform p) ≠ 1 := fun h1 => ht (by rw [h1, one_pow])
  have hu : ((N.tor p D t)⁻¹).1 = G.fif_100 fun H => (t : padic_matrix_set_transform p)⁻¹ ^ H := by
    rw [pairing_neg_left, ← map_inv, Sig_100.tor_fst]
    simp only [Units.val_inv_eq_inv_val]
  have hlo_133 := PolynomialCongruences.finite_modification_of_step_bounds G hint low exc_101 mem_base_of_mem_dvr_localizations hu
  have eval2_smul_of_is_homogeneous := PolynomialCongruences.theta_profile_prime_power_scaling N.up y N.exi_145 D (t : padic_matrix_set_transform p)
  have exists_exp_decay : ∀ r, (Λ • N.up).step r ≤ (PolynomialCongruences.arithmetic_function_family_of_intertwining G).step (r - 1) := fun r => by
    rw [PolynomialCongruences.transport_step_eq_ceil, has_independent_restrictions, Mri_100.smul_step_bounds h_le_3902, ← h_le_7458]
    refine N.up.anti (div_le_div_of_nonneg_right ?_ h_lt_1291.le)
    have := Int.ceil_lt_add_one (r - 1)
    linarith
  have exists_alg_hom_of_relations : ∀ r, (PolynomialCongruences.arithmetic_function_family_of_intertwining G).step r ≤ (Λ • N.up).step (r - 0) := fun r => by
    rw [PolynomialCongruences.transport_step_eq_ceil, has_independent_restrictions, Mri_100.smul_step_bounds h_le_3902, ← h_le_7458, sub_zero]
    exact N.up.anti (div_le_div_of_nonneg_right (Int.le_ceil r) h_lt_1291.le)
  have matrix_ext_of_eval_eq_1 : ∀ r, (Λ • N.exi_145).step r ≤ (PolynomialCongruences.polynomial_model_element G).step (r - 0) := fun r => by
    rw [PolynomialCongruences.model_step_eq_reflected_ceil, hlt, Mri_100.smul_step_bounds h_le_3902, sub_zero]
    refine le_iSup₂_of_le (f := fun b (_ : b > -((((1 - ⌈r⌉ : ℤ)) : ℝ) / (p : ℝ) ^ D)) => N.exi_145.step b) (r / Λ) ?_ le_rfl
    rw [← h_le_7458, gt_iff_lt, ← neg_div, div_lt_div_iff_of_pos_right h_lt_1291]
    have := Int.ceil_lt_add_one r
    push_cast
    linarith
  have dynamical_setting_of_local_bounds : ∀ r, (PolynomialCongruences.polynomial_model_element G).step r ≤ (Λ • N.exi_145).step (r - 1) := fun r => by
    rw [PolynomialCongruences.model_step_eq_reflected_ceil, hlt, Mri_100.smul_step_bounds h_le_3902]
    refine iSup₂_le fun c hc => N.exi_145.anti ?_
    rw [← h_le_7458, gt_iff_lt, ← neg_div] at hc
    have h2 : (r - 1) / Λ ≤ -(((1 - ⌈r⌉ : ℤ)) : ℝ) / Λ := by
      refine div_le_div_of_nonneg_right ?_ h_lt_1291.le
      have := Int.le_ceil r
      push_cast
      linarith
    linarith
  have mixed_anticommutator_eq_scaled_delta : ∀ r, (Λ • y).step r ≤ b.step (r - 1) := fun r => by
    rw [hb]
    refine (Λ • y).anti ?_
    have := Int.ceil_lt_add_one (r - 1)
    linarith
  have frame_residual : ∀ r, b.step r ≤ (Λ • y).step (r - 0) := fun r => by
    rw [hb, sub_zero]
    exact (Λ • y).anti (Int.le_ceil r)
  have constraint_indicator_product := PolynomialCongruences.projective_residue_modification exists_exp_decay mixed_anticommutator_eq_scaled_delta matrix_ext_of_eval_eq_1 ((t : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))
  have joint_observable_filtration := PolynomialCongruences.projective_residue_modification exists_alg_hom_of_relations frame_residual dynamical_setting_of_local_bounds ((t : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))
  rw [eval2_smul_of_is_homogeneous, hlo_133] at constraint_indicator_product joint_observable_filtration
  have hW : ∀ a, (level_point_action N y ((t : padic_matrix_set_transform p) ^ p ^ D : padic_matrix_set_transform p)).step a =
      ((Λ : ℝ≥0) • finite_point_modification p (projective_residue_finset p) (theta_triple_profile N.up y N.exi_145) ((t : padic_matrix_set_transform p) ^ p ^ D : padic_matrix_set_transform p)).step (Λ * a) := by
    intro a
    rw [Mri_100.smul_step_bounds h_le_3902, mul_div_cancel_left₀ _ h_lt_1291.ne']
    rfl
  have hV : ∀ a, (unit_action_hom (N.tor p D t)⁻¹ • y).step a = ((Λ • y).step (Λ * a)).transform_submodule ((N.tor p D t)⁻¹).1 := by
    intro a
    rw [scalar_action_transforms_filtration_steps, hsy, mul_div_cancel_left₀ _ h_lt_1291.ne']
  have h3 : (3 : ℝ) / (p : ℝ) ^ D = 3 / Λ := by rw [h_le_7458]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [hW, hV, h3]
    refine (constraint_indicator_product (Λ * a)).trans ?_
    rw [step_transform]
    refine (int_102.Sub.transform_submodule_mono _ (frame_residual _)).trans (int_102.Sub.transform_submodule_mono _ ((Λ • y).anti ?_))
    have : (Λ : ℝ) * (a - 3 / Λ) = Λ * a - 3 := by field_simp
    rw [this]
    linarith
  · rw [hW, hV, h3]
    refine (int_102.Sub.transform_submodule_mono _ (mixed_anticommutator_eq_scaled_delta _)).trans ?_
    rw [← step_transform]
    refine (joint_observable_filtration (Λ * a - 1)).trans (Mri_100.anti _ ?_)
    have : (Λ : ℝ) * (a - 3 / Λ) = Λ * a - 3 := by field_simp
    rw [this]
    linarith

