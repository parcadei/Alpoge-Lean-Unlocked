module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import P.BallEndpointSuccLe_M16961
public import P.EllipticRelationDescent_M62477

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.LogarithmicAsymptotics

structure RankLevelSizeBounds (A a aQ c₀ : ℝ) (c differential_coefficient_eval relation_idempotent_presentation : ℕ) (B C SubspaceDivisorData : ℝ) (d D g : ℕ) (x : ℝ) : Prop where
  two : 2 ≤ x
  hundred_le_scale : 100 ≤ x ^ c₀
  card : ∀ n K : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → 1 ≤ K → (K : ℝ) ≤ x ^ aQ →
    ((K * (50 * n + 1) * 2 ^ g * d : ℕ) : ℝ) * 2 ^ (g + 1) ≤ x ^ c₀
  image_mem_span : (2 : ℝ) ^ g ≤ (x ^ c₀) ^ ((1 : ℝ) / 4)
  extension_eq : x ^ (-(2 * A + 8)) ≤ 1 / (2 : ℝ) ^ g
  rpow_neg_le_fiftieth : x ^ (-(2 * A + 8)) ≤ 1 / 50
  rpow_le_seventh_pow : x ^ aQ ≤ (x ^ c₀) ^ 7
  sqrt_rpow_le_rpow : Real.sqrt (x ^ aQ) ≤ x ^ (100 * c₀)
  lie_representation_subquotient : (D : ℝ) * x ^ 3 ≤ x ^ c₀
  log_le_rpow : Real.log x ≤ x ^ c₀
  BoundedCoefficientFamily : C ≤ x
  sublinear_term_add_one_le : 50 * x ^ (0.9 : ℝ) + 1 ≤ x
  tendsto_centered_value_log : x ^ a + 1 ≤ x ^ c
  cubic_parameter_bound : x ^ 3 ≤ x ^ c
  mod : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ lq : ℝ, lq ≤ 2 * x ^ 2 →
    lq + (2 * (g : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
        2 * Real.log (⌈max SubspaceDivisorData 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ)) ≤ x ^ 3 ∧
      2 * (g : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
          2 * Real.log (⌈max SubspaceDivisorData 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
        (100 * Real.log (max SubspaceDivisorData 4) + 1) * n + Real.log x ^ 3
  exi_138 : ∀ h_loc_8211 : ℝ, h_loc_8211 ≤ B * Real.log x → ∀ k : ℕ, (k : ℝ) ≤ x + 1 →
    k * h_loc_8211 + 80 * c₀ * Real.log x ≤ x ^ 2
  add_log_le_rpow : ∀ lie_hom_of_commutator : ℝ, lie_hom_of_commutator ≤ B * Real.log x → 2 * lie_hom_of_commutator + 100 * c₀ * Real.log x ≤ x ^ c₀
  exists_nonsingular_derivative_matrix : ∀ h_loc_8211 lie_hom_of_commutator h_le_7708 : ℝ, h_loc_8211 ≤ B * Real.log x → lie_hom_of_commutator ≤ B * Real.log x → h_le_7708 ≤ B * Real.log x →
    ∀ k : ℕ, (k : ℝ) ≤ x + 1 → k * h_loc_8211 + relation_idempotent_presentation * (lie_hom_of_commutator + (differential_coefficient_eval + 1) * h_le_7708) ≤ x ^ 2

theorem deg_101 (A a aQ h_arg_6506 C SubspaceDivisorData : ℝ) (d D : ℕ) (hA : 0 ≤ A) (h_le_1259 : 0 ≤ SubspaceDivisorData) :
    ∃ c₀ : ℝ, h_arg_6506 ≤ c₀ ∧ 0 < c₀ ∧ ∀ differential_coefficient_eval relation_idempotent_presentation : ℕ, ∃ c : ℕ, differential_coefficient_eval ≤ c ∧ (differential_coefficient_eval + 1) * relation_idempotent_presentation ≤ c ∧
      20 * (differential_coefficient_eval + 2) ≤ c ∧ 50 * c₀ ≤ c ∧ 1000 * (⌈100 * c₀⌉₊ + 2) ≤ c ∧
      ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
        RankLevelSizeBounds A a aQ c₀ c differential_coefficient_eval relation_idempotent_presentation B C SubspaceDivisorData d D (⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10) x := by
  open Filter Real ExtendedRiemannHypothesis_1.DiscreteScaleBounds.LogarithmicAsymptotics.NaturalScaleBounds ExtendedRiemannHypothesis_1.DiscreteScaleBounds.LogarithmicAsymptotics.RealLimitBounds
    ExtendedRiemannHypothesis_1.DiscreteScaleBounds.LogarithmicAsymptotics.LogInequality in
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = max h_arg_6506 0 + 8 * A + 40 + |aQ| := ⟨_, rfl⟩
  have hm := le_max_right h_arg_6506 0
  have hm' := le_max_left h_arg_6506 0
  have h_loc_11852 := abs_nonneg aQ
  have h_loc_12880 := le_abs_self aQ
  have h_le_1215 : 8 * A + 40 ≤ c₀ := by linarith
  have h_loc_16318 : |aQ| + 40 ≤ c₀ := by linarith
  have hc0 : 0 < c₀ := by linarith
  refine ⟨c₀, by linarith, hc0, fun differential_coefficient_eval relation_idempotent_presentation => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = differential_coefficient_eval + (differential_coefficient_eval + 1) * relation_idempotent_presentation + 20 * (differential_coefficient_eval + 2) + ⌈50 * c₀⌉₊ +
      1000 * (⌈100 * c₀⌉₊ + 2) + ⌈|a|⌉₊ + 3 := ⟨_, rfl⟩
  have h_le_4474 : 50 * c₀ ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil (50 * c₀)
    have h2 : ((⌈50 * c₀⌉₊ : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : ⌈50 * c₀⌉₊ ≤ c)
    linarith
  have analytic_germ_condition_holds : |a| + 3 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil |a|
    have h2 : ((⌈|a|⌉₊ + 3 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : ⌈|a|⌉₊ + 3 ≤ c)
    push_cast at h2
    linarith
  refine ⟨c, by omega, by omega, by omega, h_le_4474, by omega, fun B => ?_⟩
  have exi_115 : ∀ᶠ x : ℝ in atTop,
      RankLevelSizeBounds A a aQ c₀ c differential_coefficient_eval relation_idempotent_presentation B C SubspaceDivisorData d D (⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10) x := by
    filter_upwards [eventually_ge_atTop (2 ^ 11 : ℝ), eventually_ge_atTop C,
      eventually_ge_atTop (100 * Real.log (max SubspaceDivisorData 4) + 4),
      eventually_le_rpow 100 c₀ hc0, eventually_le_rpow (D : ℝ) (c₀ - 3) (by linarith),
      eventually_le_rpow (2 ^ 23 * 51 * d : ℝ) (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)))
        (by norm_num; linarith),
      eventually_le_rpow 51 0.1 (by norm_num),
      eventually_mul_log_le_rpow_1 1 c₀ hc0,
      eventually_mul_log_le_rpow_1 (2 * |B| + 100 * c₀) c₀ hc0,
      eventually_mul_log_le_rpow_1 (4 * |B|) 1 one_pos,
      eventually_mul_log_le_rpow_1 (160 * c₀) 1 one_pos,
      eventually_mul_log_le_rpow_1 (2 * ((relation_idempotent_presentation : ℝ) * ((differential_coefficient_eval : ℝ) + 2)) * |B|) 1 one_pos,
      eventually_quadratic_log_le_cube (40 * ((2 * A + 7) / Real.log 2) * c₀)
        (2 * ((2 * A + 7) / Real.log 2) * Real.log 2 + 500 * c₀) (24 * Real.log 2),
      eventually_mul_log_pow_le_self 1 3] with x hx hxC h_loc_19113 h_loc_18083 hD hcard h_le_8005 exh_100 h_le_7296 finsupp_identity h_arg_13075 blo_104 h_loc_13741 period_coordinates_2
    have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
    have hx2 : (2 : ℝ) ≤ x := le_trans (by norm_num) hx
    rw [rpow_one] at finsupp_identity h_arg_13075 blo_104
    exact {
      two := hx2
      hundred_le_scale := h_loc_18083
      card := fun n K hn1 hn _ hK => elliptic_relation_descent A aQ c₀ x d n K hA hx1 hn1 hn hK hcard
      image_mem_span := dyadic_scale_le_fourth_root A c₀ x hA h_le_1215 hx
      extension_eq := neg_rpow_le_inv_dyadic A x hA hx
      rpow_neg_le_fiftieth := neg_rpow_le_one_div_fifty A x hA hx
      rpow_le_seventh_pow := rpow_le_seventh_pow_1 aQ c₀ x h_loc_16318 hx1
      sqrt_rpow_le_rpow := sqrt_rpow_le_rpow_1 aQ c₀ x h_loc_16318 hx1
      lie_representation_subquotient := mul_cube_le_rpow c₀ x D hx1 hD
      log_le_rpow := by linarith
      BoundedCoefficientFamily := hxC
      sublinear_term_add_one_le := sublinear_power_add_one_le x hx1 h_le_8005
      tendsto_centered_value_log := ball_endpoint_succ_le a x c hx2 analytic_germ_condition_holds
      cubic_parameter_bound := pow_le_pow_right₀ hx1 (by omega)
      mod := fun n hn1 hn lq hlq => quadratic_log_growth_bound A c₀ SubspaceDivisorData x lq n hA hc0.le hx1 hn1 hn hlq h_loc_13741 period_coordinates_2 h_loc_19113
      exi_138 := fun h_loc_8211 h_loc_10063 k hk => scale_estimate_of_bounds B c₀ x h_loc_8211 k hx2 h_loc_10063 hk finsupp_identity h_arg_13075
      add_log_le_rpow := fun lie_hom_of_commutator hlh => log_error_le_rpow B c₀ x lie_hom_of_commutator hx1 hlh h_le_7296
      exists_nonsingular_derivative_matrix := fun h_loc_8211 lie_hom_of_commutator h_le_7708 h_loc_10063 hlh h_loc_4601 k hk =>
        log_index_estimate B x h_loc_8211 lie_hom_of_commutator h_le_7708 differential_coefficient_eval relation_idempotent_presentation k hx2 h_loc_10063 hlh h_loc_4601 hk finsupp_identity blo_104 }
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp exi_115
  exact ⟨x₁, hx₁⟩

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.LogarithmicAsymptotics
