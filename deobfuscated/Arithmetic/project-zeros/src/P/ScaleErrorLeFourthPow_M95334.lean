module
public import P.HypersurfacePresentationInr_M57269
public import P.PolarConeDistanceBound_M74018
public import P.ExistsRatOfHeightBound_M88502
public import P.ProjectionActionEqZeroOfLoc_M30268

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace LocalFieldMeasures

namespace GlobalMeasures

theorem log_one_add_exp_le_self_add_one {t : ℝ} (ht : 0 ≤ t) : Real.log (1 + Real.exp t) ≤ t + 1 := by
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h2 : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  nlinarith

theorem log_le_mul_of_le_pow {y Z : ℝ} {k : ℕ} (hy : 0 < y) (int_109 : 1 ≤ Z) (h : y ≤ Z ^ k) :
    Real.log y ≤ k * Z := by
  calc Real.log y ≤ Real.log (Z ^ k) := Real.log_le_log hy h
    _ = k * Real.log Z := Real.log_pow Z k
    _ ≤ k * Z := by
        have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < Z)
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith

theorem wei_123 {Z ρ extension_set_of_finset : ℝ} {k : ℕ} (int_109 : 100 ≤ Z) (h_loc_1613 : ρ ≤ Z) (h_loc_15926 : 0 ≤ extension_set_of_finset) (h_le_1796 : extension_set_of_finset ≤ Z) :
    Z / ((24 * (extension_set_of_finset + 1) * Z ^ k)⁻¹ / ρ) ≤ Z ^ (k + 4) := by
  rw [div_div_eq_mul_div, div_inv_eq_mul]
  have h_diff : 0 ≤ Z := by linarith
  have a1 : Z * ρ ≤ Z * Z := mul_le_mul_of_nonneg_left h_loc_1613 h_diff
  have a2 : Z * ρ * (24 * (extension_set_of_finset + 1)) ≤ Z * Z * (24 * (Z + 1)) :=
    mul_le_mul a1 (by linarith) (by linarith) (by positivity)
  have a3 : Z * Z * (24 * (Z + 1)) ≤ Z ^ 4 := by
    have : (0 : ℝ) ≤ Z * Z - 24 * Z - 24 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg h_diff h_diff) this]
  have hZc : 0 ≤ Z ^ k := by positivity
  calc Z * ρ * (24 * (extension_set_of_finset + 1) * Z ^ k) = Z * ρ * (24 * (extension_set_of_finset + 1)) * Z ^ k := by ring
    _ ≤ Z ^ 4 * Z ^ k := mul_le_mul_of_nonneg_right (a2.trans a3) hZc
    _ = Z ^ (k + 4) := by ring

theorem scale_error_le_fourth_pow {Z ρ L₁ : ℝ} {k : ℕ} (int_109 : 100 ≤ Z) (hk : 21 * ((k : ℝ) + 9) ≤ Z) (h_lt_505 : 0 ≤ ρ)
    (h_loc_1613 : ρ ≤ Z) (hL₁ : L₁ ≤ ((k : ℝ) + 4) * Z) (h_lt_812 : 0 ≤ L₁) :
    ρ * (20 * Z * (1 + L₁)) + 1 + 1 ≤ Z ^ 4 := by
  have h_diff : 0 ≤ Z := by linarith
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have a1 : 1 + L₁ ≤ ((k : ℝ) + 5) * Z := by nlinarith
  have a2 : 20 * Z * (1 + L₁) ≤ 20 * Z * (((k : ℝ) + 5) * Z) := mul_le_mul_of_nonneg_left a1 (by linarith)
  have a3 : ρ * (20 * Z * (1 + L₁)) ≤ Z * (20 * Z * (((k : ℝ) + 5) * Z)) :=
    mul_le_mul h_loc_1613 a2 (by positivity) h_diff
  have h_loc_23581 : 1 ≤ Z ^ 3 := one_le_pow₀ (by linarith)
  have evr_100 : Z * (20 * Z * (((k : ℝ) + 5) * Z)) = 20 * ((k : ℝ) + 5) * Z ^ 3 := by ring
  have blm_100 : 21 * ((k : ℝ) + 5) * Z ^ 3 ≤ Z * Z ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have def_100 : (2 : ℝ) ≤ ((k : ℝ) + 5) * Z ^ 3 := by nlinarith
  have par_102 : Z ^ 4 = Z * Z ^ 3 := by ring
  linarith

theorem auxiliary_scale_power_estimate {N Z x extension_set_of_finset δ e : ℝ} {k j : ℕ} (lie_103 : 0 < N) (hN : N ≤ Z ^ 4) (int_109 : 100 ≤ Z)
    (hx1 : 1 ≤ x) (h_loc_21712 : x ≤ Z) (h_loc_15926 : 0 ≤ extension_set_of_finset) (h_le_1796 : extension_set_of_finset ≤ Z) (he : e = (24 * (extension_set_of_finset + 1) * Z ^ k)⁻¹)
    (h_arg_5131 : (x * (1 + Real.exp (Z ^ j)))⁻¹ ≤ δ) (hδ1 : δ ≤ 1) :
    Real.log (2 * N / min δ e) ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1 := by
  have h_diff : 0 ≤ Z := by linarith
  have map_zeta_ratio : 1 ≤ Z := by linarith
  have hE : 0 ≤ Z ^ j := by positivity
  have hW : 0 < 24 * (extension_set_of_finset + 1) * Z ^ k := by positivity
  have h_lt_18 : 0 < e := by rw [he]; positivity
  have h_le_6149 : e ≤ 1 := by
    rw [he]
    apply inv_le_one_of_one_le₀
    have : 1 ≤ Z ^ k := one_le_pow₀ map_zeta_ratio
    nlinarith
  have h_lt_109 : 0 < δ := lt_of_lt_of_le (by positivity) h_arg_5131
  have h_loc_21446 : δ * e ≤ min δ e :=
    le_min (mul_le_of_le_one_right h_lt_109.le h_le_6149) (mul_le_of_le_one_left h_lt_18.le hδ1)
  have h_loc_2696 : δ⁻¹ ≤ x * (1 + Real.exp (Z ^ j)) := inv_le_of_inv_le₀ (by positivity) h_arg_5131
  have c1 : 2 * N / min δ e ≤ 2 * N / (δ * e) :=
    div_le_div_of_nonneg_left (by linarith) (mul_pos h_lt_109 h_lt_18) h_loc_21446
  have c2 : 2 * N / (δ * e) = 2 * N * (24 * (extension_set_of_finset + 1) * Z ^ k) * δ⁻¹ := by
    rw [he]
    field_simp
  have curve_point_vanishing_of_fiber_hypotheses : 2 * N * (24 * (extension_set_of_finset + 1) * Z ^ k) ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) := by
    have : 0 ≤ Z ^ k := by positivity
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) this
  have integer_ring_criterion_of_saturation : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x ≤ Z ^ (k + 7) := by
    have d1 : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * Z :=
      mul_le_mul_of_nonneg_left h_loc_21712 (by positivity)
    have d2 : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * Z = 48 * (Z + 1) * (Z ^ 5 * Z ^ k) := by ring
    have d3 : Z ^ (k + 7) = Z ^ 2 * (Z ^ 5 * Z ^ k) := by ring
    have analytic_complexity_bound : 48 * (Z + 1) ≤ Z ^ 2 := by nlinarith
    have valuation_bound_of_zero_free_polydisc : 0 ≤ Z ^ 5 * Z ^ k := by positivity
    have derivation_six_eq_zero := mul_le_mul_of_nonneg_right analytic_complexity_bound valuation_bound_of_zero_free_polydisc
    rw [d2] at d1
    rw [d3]
    linarith
  have curve_point_bound_of_auxiliary_bounds : 2 * N / min δ e ≤ Z ^ (k + 7) * (1 + Real.exp (Z ^ j)) := by
    refine c1.trans (c2.le.trans ?_)
    have p1 : 0 ≤ 2 * N * (24 * (extension_set_of_finset + 1) * Z ^ k) := by positivity
    calc 2 * N * (24 * (extension_set_of_finset + 1) * Z ^ k) * δ⁻¹
        ≤ 2 * N * (24 * (extension_set_of_finset + 1) * Z ^ k) * (x * (1 + Real.exp (Z ^ j))) := mul_le_mul_of_nonneg_left h_loc_2696 p1
      _ ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * (x * (1 + Real.exp (Z ^ j))) :=
          mul_le_mul_of_nonneg_right curve_point_vanishing_of_fiber_hypotheses (by positivity)
      _ = 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x * (1 + Real.exp (Z ^ j)) := by ring
      _ ≤ Z ^ (k + 7) * (1 + Real.exp (Z ^ j)) := mul_le_mul_of_nonneg_right integer_ring_criterion_of_saturation (by positivity)
  have hpos : 0 < 2 * N / min δ e := div_pos (by linarith) (lt_min h_lt_109 h_lt_18)
  calc Real.log (2 * N / min δ e) ≤ Real.log (Z ^ (k + 7) * (1 + Real.exp (Z ^ j))) := Real.log_le_log hpos curve_point_bound_of_auxiliary_bounds
    _ = Real.log (Z ^ (k + 7)) + Real.log (1 + Real.exp (Z ^ j)) := Real.log_mul (by positivity) (by positivity)
    _ ≤ ((k + 7 : ℕ) : ℝ) * Z + (Z ^ j + 1) := by
        have f1 := log_le_mul_of_le_pow (k := k + 7) (by positivity) map_zeta_ratio le_rfl
        have f2 := log_one_add_exp_le_self_add_one hE
        linarith
    _ = ((k : ℝ) + 7) * Z + Z ^ j + 1 := by push_cast; ring

theorem prime_parameter_growth_bound {Z x extension_set_of_finset ρ N ℓ h : ℝ} {k j : ℕ} (int_109 : 100 ≤ Z) (hx1 : 1 ≤ x) (h_loc_21712 : x ≤ Z) (h_loc_15926 : 0 ≤ extension_set_of_finset)
    (h_le_1796 : extension_set_of_finset ≤ Z) (h_lt_505 : 0 ≤ ρ) (h_loc_1613 : ρ ≤ Z) (lie_103 : 0 ≤ N) (hN : N ≤ Z ^ 4)
    (hℓ : ℓ ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1) (hk : 21 * ((k : ℝ) + 9) ≤ Z)
    (hh : Z ^ (10 * (k + j) + 100) ≤ h) :
    ρ * (extension_set_of_finset * (Z + 1)) + 0 + 2 * extension_set_of_finset * N * ℓ ≤ h / x := by
  have h_diff : 0 ≤ Z := by linarith
  have map_zeta_ratio : 1 ≤ Z := by linarith
  have hxpos : 0 < x := by linarith
  rw [le_div_iff₀ hxpos]
  have hP1 : 1 ≤ Z ^ j := one_le_pow₀ map_zeta_ratio
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have g1 : ρ * (extension_set_of_finset * (Z + 1)) ≤ Z * (Z * (2 * Z)) :=
    mul_le_mul h_loc_1613 (mul_le_mul h_le_1796 (by linarith) (by linarith) h_diff) (by positivity) h_diff
  have g2 : 2 * extension_set_of_finset * N ≤ 2 * Z * Z ^ 4 := by
    have := mul_le_mul h_le_1796 hN lie_103 h_diff
    linarith
  have hU : 0 ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1 := by positivity
  have lift_compatibility_of_intertwining : 2 * extension_set_of_finset * N * ℓ ≤ 2 * Z * Z ^ 4 * (((k : ℝ) + 7) * Z + Z ^ j + 1) :=
    (mul_le_mul_of_nonneg_left hℓ (by positivity)).trans (mul_le_mul_of_nonneg_right g2 hU)
  have hW : 1 ≤ Z * Z ^ j := one_le_mul_of_one_le_of_one_le map_zeta_ratio hP1
  have level_subgroup_of_matrix_and_polynomial : ((k : ℝ) + 7) * Z + Z ^ j + 1 ≤ ((k : ℝ) + 9) * (Z * Z ^ j) := by
    have u1 : Z ≤ Z * Z ^ j := le_mul_of_one_le_right h_diff hP1
    have mem_subfield_of_algebraic_sequence : Z ^ j ≤ Z * Z ^ j := le_mul_of_one_le_left (by positivity) map_zeta_ratio
    have triple_sub_one_mul_eq_zero : ((k : ℝ) + 7) * Z ≤ ((k : ℝ) + 7) * (Z * Z ^ j) := mul_le_mul_of_nonneg_left u1 (by positivity)
    nlinarith
  have polynomial_bound_of_joint_filtration : Z * (Z * (2 * Z)) ≤ 2 * Z ^ 5 * (Z * Z ^ j) := by
    have v1 : Z * (Z * (2 * Z)) = 2 * Z ^ 3 := by ring
    have v2 : Z ^ 3 ≤ Z ^ 5 := pow_le_pow_right₀ map_zeta_ratio (by norm_num)
    have v3 : Z ^ 5 ≤ Z ^ 5 * (Z * Z ^ j) := le_mul_of_one_le_right (by positivity) hW
    rw [v1]
    linarith
  have determinant_bounds_of_local_subgroups : 2 * Z * Z ^ 4 * (((k : ℝ) + 7) * Z + Z ^ j + 1) ≤ 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) := by
    have tez_100 : 2 * Z * Z ^ 4 = 2 * Z ^ 5 := by ring
    rw [tez_100]
    exact mul_le_mul_of_nonneg_left level_subgroup_of_matrix_and_polynomial (by positivity)
  have continuous_polynomial_of_lie_reduction : 2 * Z ^ 5 * (Z * Z ^ j) + 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) ≤ Z ^ 7 * Z ^ j := by
    have h_loc_14860 : Z ^ 7 * Z ^ j = Z * (Z ^ 5 * (Z * Z ^ j)) := by ring
    have differential_control_of_integrality : 2 * Z ^ 5 * (Z * Z ^ j) + 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) =
        (2 * ((k : ℝ) + 10)) * (Z ^ 5 * (Z * Z ^ j)) := by ring
    rw [h_loc_14860, differential_control_of_integrality]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have matrix_bound_of_auxiliary_estimates : Z ^ 7 * Z ^ j * x ≤ h := by
    have shifted_commutator_sandwich_eq_zero : Z ^ 7 * Z ^ j * x ≤ Z ^ 7 * Z ^ j * Z := mul_le_mul_of_nonneg_left h_loc_21712 (by positivity)
    have mul_106 : Z ^ 7 * Z ^ j * Z = Z ^ (j + 8) := by ring
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : Z ^ (j + 8) ≤ Z ^ (10 * (k + j) + 100) := pow_le_pow_right₀ map_zeta_ratio (by omega)
    linarith
  have hsum : ρ * (extension_set_of_finset * (Z + 1)) + 0 + 2 * extension_set_of_finset * N * ℓ ≤ Z ^ 7 * Z ^ j := by linarith
  exact (mul_le_mul_of_nonneg_right hsum hxpos.le).trans matrix_bound_of_auxiliary_estimates

theorem dist_le_of_approx_minimizers {extension_set_of_finset T e δ' : ℝ} (h_loc_15926 : 0 ≤ extension_set_of_finset) (hT : 0 < T) (he : e = (24 * (extension_set_of_finset + 1) * T)⁻¹) (h_arg_11039 : δ' ≤ e) :
    4 * (extension_set_of_finset + 1) * (e + 0 + 5 * δ') ≤ T⁻¹ := by
  have h1 : 24 * (extension_set_of_finset + 1) * e = T⁻¹ := by
    rw [he]
    field_simp
  have h2 : 0 ≤ 4 * (extension_set_of_finset + 1) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (by linarith : e + 0 + 5 * δ' ≤ 6 * e) h2
  linarith

end GlobalMeasures

theorem exists_auxiliary_threshold :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ {Γ : Type} [Fintype Γ] (V : characteristic_locus → Γ), siegel_uniformization_1 V → Real.log (Fintype.card Γ) ≤ R.Z →
    ∀ ρ : ℝ≥0, 1 ≤ ρ → (ρ : ℝ) ≤ R.Z → ∀ δ : ℝ, (GeneratedFunctionAlgebra.x * (1 + Real.exp (R.Z ^ primitiveElementConstant_1)))⁻¹ ≤ δ → δ ≤ 1 →
    ∃ y : GeneratedFunctionAlgebra.w.W.M.F, GeneratedFunctionAlgebra.w.IsRat y (R.Z ^ 20) (GeneratedFunctionAlgebra.h / GeneratedFunctionAlgebra.x) ∧ isi_100 (exi_148 y) ≤ δ ∧
      dist y (ρ • witt_lift_matrix_condition GeneratedFunctionAlgebra.w.W V) ≤ (R.sc'.T)⁻¹ := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_arg_5990 _ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ⟨max 1 (21 * ((eq_zero_of_forall_lie_eq_zero : ℝ) + 9)), ?_⟩⟩
  intro GeneratedFunctionAlgebra R hx Γ _ V hV hVc ρ h_le_5827 h_loc_1613 δ h_arg_5131 hδ1
  have hx1 : 1 ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_left _ _) hx
  have hxc : 21 * ((eq_zero_of_forall_lie_eq_zero : ℝ) + 9) ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hx
  have h_le_5451 : 100 ≤ R.Z := R.number_field_measure_eq
  have map_zeta_ratio : 1 ≤ R.Z := by linarith
  have h_loc_21712 : GeneratedFunctionAlgebra.x ≤ R.Z := by
    have h1 := R.power_product_le_z
    have hq : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.base_prime.one_lt.le)
    have hxa : GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := by
      calc GeneratedFunctionAlgebra.x = GeneratedFunctionAlgebra.x ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.parameter_nonneg])
    have hpos : 0 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := by positivity
    have h2 := mul_le_mul_of_nonneg_right hq hpos
    linarith
  have h_loc_6340 : 21 * ((eq_zero_of_forall_lie_eq_zero : ℝ) + 9) ≤ R.Z := hxc.trans h_loc_21712
  have h_loc_9836 : 100 ≤ GeneratedFunctionAlgebra.w.extension_set_of_finset := GeneratedFunctionAlgebra.w.radial_contraction.hundred
  have h_loc_15926 : 0 ≤ GeneratedFunctionAlgebra.w.extension_set_of_finset := by linarith
  have h_le_1796 : GeneratedFunctionAlgebra.w.extension_set_of_finset ≤ R.Z := by
    have : GeneratedFunctionAlgebra.w.extension_set_of_finset ≤ GeneratedFunctionAlgebra.w.extension_set_of_finset ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    exact this.trans R.extension_set_le
  have hT : R.sc'.T = R.Z ^ eq_zero_of_forall_lie_eq_zero := R.scale_eq_pow
  have h_loc_18580 : 0 < R.sc'.T := by rw [hT]; positivity
  have h_loc_4250 : (1 : ℝ) ≤ ρ := by exact_mod_cast h_le_5827
  have h_lt_112 : (0 : ℝ) < ρ := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (24 * (GeneratedFunctionAlgebra.w.extension_set_of_finset + 1) * R.sc'.T)⁻¹ := ⟨_, rfl⟩
  have h_le_967 : e = (24 * (GeneratedFunctionAlgebra.w.extension_set_of_finset + 1) * R.Z ^ eq_zero_of_forall_lie_eq_zero)⁻¹ := by rw [he, hT]
  have h_lt_18 : 0 < e := by rw [he]; positivity
  have h_le_6149 : e ≤ 1 := by
    rw [he]
    apply inv_le_one_of_one_le₀
    have h_loc_19667 : 1 ≤ 24 * (GeneratedFunctionAlgebra.w.extension_set_of_finset + 1) := by linarith
    have pol_110 : 1 ≤ R.sc'.T := by rw [hT]; exact one_le_pow₀ map_zeta_ratio
    exact one_le_mul_of_one_le_of_one_le h_loc_19667 pol_110
  obtain ⟨δ₁, hδ₁⟩ : ∃ d : ℝ, d = e / ρ := ⟨_, rfl⟩
  have h_lt_1349 : 0 < δ₁ := by rw [hδ₁]; exact div_pos h_lt_18 h_lt_112
  have h_le_3043 : δ₁ ≤ 1 := by
    rw [hδ₁]
    exact (div_le_self h_lt_18.le h_loc_4250).trans h_le_6149
  have hH : Ari_102.PrimeLocalAnalysis.H V ≤ R.Z ^ 2 := by
    rw [com_125.entropy_uniform hV]
    have : R.Z ≤ R.Z ^ 2 := by
      calc R.Z = R.Z ^ 1 := (pow_one _).symm
        _ ≤ R.Z ^ 2 := pow_le_pow_right₀ map_zeta_ratio (by norm_num)
    linarith
  obtain ⟨y₁, hy₁, hd₁, -⟩ := com_125.Field.Quantitative_1.exists_rat_of_height_bound GeneratedFunctionAlgebra.w hV.1 map_zeta_ratio h_lt_1349 h_le_3043 hH
  have h_le_7209 : R.Z / δ₁ ≤ R.Z ^ (eq_zero_of_forall_lie_eq_zero + 4) := by
    rw [hδ₁, h_le_967]
    exact GlobalMeasures.wei_123 h_le_5451 h_loc_1613 h_loc_15926 h_le_1796
  have hL₁ : Real.log (R.Z / δ₁) ≤ ((eq_zero_of_forall_lie_eq_zero : ℝ) + 4) * R.Z := by
    have := GlobalMeasures.log_le_mul_of_le_pow (div_pos (by linarith) h_lt_1349) map_zeta_ratio h_le_7209
    push_cast at this
    linarith
  have h_lt_812 : 0 ≤ Real.log (R.Z / δ₁) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_lt_1349]
    linarith
  generalize Real.log (R.Z / δ₁) = L₁ at hy₁ hL₁ h_lt_812
  have hy₂ := hy₁.smul ρ
  have hd₂ : dist (ρ • y₁) (ρ • witt_lift_matrix_condition GeneratedFunctionAlgebra.w.W V) ≤ e := by
    rw [MetricCone.dist_smul_smul]
    calc (ρ : ℝ) * dist y₁ (witt_lift_matrix_condition GeneratedFunctionAlgebra.w.W V) ≤ ρ * δ₁ := mul_le_mul_of_nonneg_left hd₁ ρ.2
      _ = e := by rw [hδ₁]; field_simp
  have hR1 : 1 ≤ (ρ : ℝ) * (20 * R.Z * (1 + L₁)) := by
    have h_le_6587 : 20 * R.Z ≤ 20 * R.Z * (1 + L₁) := le_mul_of_one_le_right (by linarith) (by linarith)
    exact one_le_mul_of_one_le_of_one_le h_loc_4250 (by linarith)
  have h_lt_109 : 0 < δ := lt_of_lt_of_le (by positivity) h_arg_5131
  have h_lt_214 : 0 < min δ e := lt_min h_lt_109 h_lt_18
  have h_le_6382 : min δ e ≤ 1 / 4 := by
    have : e ≤ 1 / 4 := by
      rw [he]
      have pol_110 : 1 ≤ R.sc'.T := by rw [hT]; exact one_le_pow₀ map_zeta_ratio
      have h4 : 4 ≤ 24 * (GeneratedFunctionAlgebra.w.extension_set_of_finset + 1) * R.sc'.T := by
        have : 4 ≤ 24 * (GeneratedFunctionAlgebra.w.extension_set_of_finset + 1) := by linarith
        calc (4 : ℝ) ≤ 24 * (GeneratedFunctionAlgebra.w.extension_set_of_finset + 1) := this
          _ ≤ 24 * (GeneratedFunctionAlgebra.w.extension_set_of_finset + 1) * R.sc'.T := le_mul_of_one_le_right (by linarith) pol_110
      rw [one_div]
      exact inv_anti₀ (by norm_num) h4
    exact (min_le_right _ _).trans this
  have hN : mem_polar_cone_1 ((ρ • witt_lift_matrix_condition GeneratedFunctionAlgebra.w.W V) ⊞₂ (0 : GeneratedFunctionAlgebra.w.W.M.F)) := by
    rw [MetricCone.box_zero_eq_top]
    exact (mem_polar_cone_of_local hV.1).smul ρ
  have hz : GeneratedFunctionAlgebra.w.IsRat (0 : GeneratedFunctionAlgebra.w.W.M.F) 1 0 := (Ext.IsRat.exists_bounded_local_ideal_expansion : GeneratedFunctionAlgebra.w.IsRat 0 0 0).mono zero_le_one le_rfl
  obtain ⟨u, hu, hu0, hud⟩ :=
    polar_cone_distance_bound_1 GeneratedFunctionAlgebra.w hy₂ hz hR1 le_rfl hN hd₂ (dist_self _).le h_lt_214 h_le_6382
  rw [MetricCone.box_zero_eq_top] at hud
  have polynomial_relations := GlobalMeasures.scale_error_le_fourth_pow h_le_5451 h_loc_6340 h_lt_112.le h_loc_1613 hL₁ h_lt_812
  have lie_103 : 0 < (ρ : ℝ) * (20 * R.Z * (1 + L₁)) + 1 + 1 := by linarith
  have hL₂ := GlobalMeasures.auxiliary_scale_power_estimate lie_103 polynomial_relations h_le_5451 hx1 h_loc_21712 h_loc_15926 h_le_1796 h_le_967 h_arg_5131 hδ1
  refine ⟨u, hu.mono ?_ ?_, hu0.trans (min_le_left _ _), hud.trans ?_⟩
  · have g1 := mul_le_mul h_le_1796 polynomial_relations lie_103.le (by linarith : (0 : ℝ) ≤ R.Z)
    have g2 : R.Z * R.Z ^ 4 ≤ R.Z ^ 20 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ map_zeta_ratio (by norm_num)
    linarith
  · exact GlobalMeasures.prime_parameter_growth_bound h_le_5451 hx1 h_loc_21712 h_loc_15926 h_le_1796 h_lt_112.le h_loc_1613 lie_103.le polynomial_relations hL₂ h_loc_6340 R.scale_pow_le_height
  · exact GlobalMeasures.dist_le_of_approx_minimizers h_loc_15926 h_loc_18580 he (min_le_right _ _)

end LocalFieldMeasures

end ExtendedRiemannHypothesis_1
