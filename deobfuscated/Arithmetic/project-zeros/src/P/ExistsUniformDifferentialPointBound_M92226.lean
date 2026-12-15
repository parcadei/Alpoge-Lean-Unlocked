module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ScaledCoordinateMeasure_M95856

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisAction_2

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_mul_log_cube_le (C : ℝ) (hC : 0 < C) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → C * Real.log x ^ 3 ≤ x := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (inv_pos.2 hC)
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨max x₀ 0, fun x hx => ?_⟩
  have h1 := hx₀ x (le_trans (le_max_left _ _) hx)
  have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
  simp only [Real.norm_eq_abs, id] at h1
  rw [abs_of_nonneg hx0] at h1
  have h3 : Real.log x ^ 3 ≤ C⁻¹ * x := le_trans (le_abs_self _) h1
  calc C * Real.log x ^ 3 ≤ C * (C⁻¹ * x) := mul_le_mul_of_nonneg_left h3 hC.le
    _ = x := by field_simp

theorem lower_scale_le_y (sc : RationalUltrascale) : sc.lo ≤ sc.Y := by
  have eva_108 : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := sc.ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := eva_108
  exact le_trans (sc.exists_computable_growth_exponent P hP).1 (sc.exists_computable_growth_exponent P hP).2

theorem pow_eq_exp_mul_log {r : ℝ} (hr : 0 < r) (k : ℕ) : r ^ k = Real.exp (k * Real.log r) := by
  rw [Real.exp_nat_mul, Real.exp_log hr]

theorem sum_scaled_terms_le_sq {x ℓ D m n : ℝ} (hℓ : 1 ≤ ℓ) (hx : 1 ≤ x) (hD : 0 ≤ D)
    (hm : m ≤ x * ℓ ^ 2 + 1) (hn : n ≤ x + 1) (h_loc_15676 : 100 * D * ℓ ^ 3 ≤ x) :
    20 * (m * (D * ℓ)) + 20 * (n * (D * ℓ)) + 20 * (D * ℓ) ≤ x ^ 2 := by
  have hxl : x ≤ x * ℓ ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hℓ)
  have h1 : m + n + 1 ≤ 5 * (x * ℓ ^ 2) := by linarith
  have h2 : 0 ≤ D * ℓ := mul_nonneg hD (by linarith)
  calc 20 * (m * (D * ℓ)) + 20 * (n * (D * ℓ)) + 20 * (D * ℓ) = 20 * ((m + n + 1) * (D * ℓ)) := by ring
    _ ≤ 20 * (5 * (x * ℓ ^ 2) * (D * ℓ)) := by
      have := mul_le_mul_of_nonneg_right h1 h2
      linarith
    _ = x * (100 * D * ℓ ^ 3) := by ring
    _ ≤ x * x := mul_le_mul_of_nonneg_left h_loc_15676 (by linarith)
    _ = x ^ 2 := by ring

theorem exists_uniform_differential_point_bound :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
      (∀ p : R.supp, (R.L' p).arithmetic_parameter_condition_1 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.q ∧ (R.L' p).RelativeDifferentialPointData GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2) R.q' ∧
        R.q' * (R.L' p).Υ ≤ (R.L' p).top ∧ ((GeneratedFunctionAlgebra.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2))) ∧
      (∀ p ∈ R.selected_support, (R.L' p).arithmetic_parameter_condition_1 GeneratedFunctionAlgebra.sc.n R.r' GeneratedFunctionAlgebra.q) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → (R.L' p).RelativeDifferentialPointData GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.sc.n R.q') := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_arg_5990 _ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |B| + 2 + 2 * |E| := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨x₁, hx₁⟩ := exists_mul_log_cube_le (100 * D + 1) (by positivity)
  refine ⟨max (max x₁ (Real.exp 1)) (5 + 5 * D), fun GeneratedFunctionAlgebra R hx => ?_⟩
  have hx1 : x₁ ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_loc_6051 : 5 + 5 * D ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < GeneratedFunctionAlgebra.x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have level_ne_one : 1 ≤ Real.log GeneratedFunctionAlgebra.x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  have hlo_200 : 0 ≤ Real.log GeneratedFunctionAlgebra.x := by linarith
  have h_loc_15676 : 100 * D * Real.log GeneratedFunctionAlgebra.x ^ 3 ≤ GeneratedFunctionAlgebra.x := by
    have h := hx₁ GeneratedFunctionAlgebra.x hx1
    have : 0 ≤ Real.log GeneratedFunctionAlgebra.x ^ 3 := by positivity
    linarith
  have ha : 0 ≤ a := R.parameter_nonneg
  have h_mem_1800 : (1 : ℝ) ≤ cH := by exact_mod_cast R.one_le_height_constant
  have number_field_polynomial_4 : 1 ≤ E := by
    have : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
    rw [hE]; linarith
  have h_loc_25130 : |E| = E := abs_of_nonneg (by linarith)
  have h_loc_14375 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.base_prime.pos
  have hxE : 0 < GeneratedFunctionAlgebra.x ^ E := Real.rpow_pos_of_pos hx0 E
  have h_le_161 : Real.log R.q₀ ≤ Real.log 2 + E * Real.log GeneratedFunctionAlgebra.x := by
    have h := Real.log_le_log h_loc_14375 (show (R.q₀ : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x ^ E by rw [hE]; exact R.modulus_le_two_mul_pow)
    rwa [Real.log_mul (by norm_num) hxE.ne', Real.log_rpow hx0] at h
  have h_le_3368 : E * Real.log GeneratedFunctionAlgebra.x ≤ Real.log R.q₀ := by
    have h := Real.log_le_log hxE (show GeneratedFunctionAlgebra.x ^ E ≤ (R.q₀ : ℝ) by rw [hE]; exact R.generator_pow_le_threshold)
    rwa [Real.log_rpow hx0] at h
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h_loc_5694 : 0 ≤ |B| * Real.log GeneratedFunctionAlgebra.x := mul_nonneg (abs_nonneg B) hlo_200
  have h_loc_18451 : 2 * Real.log R.q₀ ≤ D * Real.log GeneratedFunctionAlgebra.x := by
    rw [hD, h_loc_25130]; linarith
  have h_loc_1938 : Real.log GeneratedFunctionAlgebra.x ≤ E * Real.log GeneratedFunctionAlgebra.x := le_mul_of_one_le_left hlo_200 number_field_polynomial_4
  have hlg : Real.log GeneratedFunctionAlgebra.x ≤ Real.log R.q₀ := le_trans h_loc_1938 h_le_3368
  have hg0 : 0 ≤ Real.log R.q₀ := by linarith
  have h_loc_4613 := GeneratedFunctionAlgebra.exists_normal_closure_valuations
  have map_zeta_ratio : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.number_field_measure_eq
  have h_le_3732 : 1 ≤ GeneratedFunctionAlgebra.h := le_trans (one_le_pow₀ map_zeta_ratio) R.scale_pow_le_height
  have hT : (100 : ℝ) ≤ GeneratedFunctionAlgebra.sc.T := GeneratedFunctionAlgebra.sc.hundred_le_thirtieth_power
  have h_le_1780 : 1 ≤ GeneratedFunctionAlgebra.sc.lo := by
    have h1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 (by linarith)
    exact le_trans (one_le_pow₀ h1) h_loc_4613.lower_scale_ge
  have h_le_6472 := lower_scale_le_y GeneratedFunctionAlgebra.sc
  have h_mem_1528 : 0 < GeneratedFunctionAlgebra.sc.Y := by linarith
  have hle_130 : 0 < GeneratedFunctionAlgebra.sc.lo := by linarith
  have h_le_1700 : 0 ≤ Real.log GeneratedFunctionAlgebra.sc.lo := Real.log_nonneg h_le_1780
  have h_loc_8379 : Real.log GeneratedFunctionAlgebra.sc.lo ≤ Real.log GeneratedFunctionAlgebra.sc.Y := Real.log_le_log hle_130 h_le_6472
  have hyw : Real.log GeneratedFunctionAlgebra.sc.Y ≤ D * Real.log GeneratedFunctionAlgebra.x := by
    have h := h_loc_4613.log_scale_le_3
    have : B * Real.log GeneratedFunctionAlgebra.x ≤ |B| * Real.log GeneratedFunctionAlgebra.x := mul_le_mul_of_nonneg_right (le_abs_self B) hlo_200
    have : 0 ≤ |E| * Real.log GeneratedFunctionAlgebra.x := mul_nonneg (abs_nonneg E) hlo_200
    rw [hD]; linarith
  have h_loc_20566 : Real.log GeneratedFunctionAlgebra.sc.lo ≤ D * Real.log GeneratedFunctionAlgebra.x := le_trans h_loc_8379 hyw
  have hw0 : 0 ≤ D * Real.log GeneratedFunctionAlgebra.x := mul_nonneg hD0 hlo_200
  have tan_101 : (0 : ℝ) < GeneratedFunctionAlgebra.q := by
    have := GeneratedFunctionAlgebra.modulus_ne_zero.out
    exact_mod_cast Nat.pos_of_ne_zero this
  have h_loc_10040 := GeneratedFunctionAlgebra.sq_le_log
  have h_le_5399 := GeneratedFunctionAlgebra.log_modulus_le
  have h_loc_23508 : GeneratedFunctionAlgebra.x ^ 3 ≤ R.Z := by
    have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.base_prime.one_lt.le)
    have h2 : GeneratedFunctionAlgebra.x ^ (3 : ℕ) ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have h3 : 0 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    exact le_trans h2 (le_trans (le_mul_of_one_le_left h3 h1) R.power_product_le_z)
  have hx3 : 3 * GeneratedFunctionAlgebra.x ^ 2 + 1 ≤ GeneratedFunctionAlgebra.x ^ 3 := by
    have h1 : 5 * GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2 : 1 ≤ GeneratedFunctionAlgebra.x ^ 2 := one_le_pow₀ (by linarith)
    calc 3 * GeneratedFunctionAlgebra.x ^ 2 + 1 ≤ 5 * GeneratedFunctionAlgebra.x ^ 2 := by linarith
      _ ≤ GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ 2 := h1
      _ = GeneratedFunctionAlgebra.x ^ 3 := by ring
  have h_le_6563 : R.Z ≤ R.Z ^ 5 := le_self_pow₀ map_zeta_ratio (by norm_num)
  have hZ2 : R.Z ≤ R.Z ^ 2 := le_self_pow₀ map_zeta_ratio (by norm_num)
  have extremal_growth_unique : GeneratedFunctionAlgebra.sc.n = ⌈GeneratedFunctionAlgebra.x⌉₊ := h_loc_4613.n_eq
  have projection_app_unit : (GeneratedFunctionAlgebra.sc.n : ℝ) ≤ GeneratedFunctionAlgebra.x + 1 := by rw [extremal_growth_unique]; exact (Nat.ceil_lt_add_one hx0.le).le
  have hn_ge : GeneratedFunctionAlgebra.x ≤ (GeneratedFunctionAlgebra.sc.n : ℝ) := by rw [extremal_growth_unique]; exact Nat.le_ceil _
  have h_loc_21605 : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) ≤ GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2)).le
  have h_loc_9143 := sum_scaled_terms_le_sq level_ne_one (by linarith : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x) hD0 h_loc_21605 projection_app_unit h_loc_15676
  have hmw : 0 ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) * (D * Real.log GeneratedFunctionAlgebra.x) := mul_nonneg (Nat.cast_nonneg _) hw0
  have h_loc_16518 : 0 ≤ (GeneratedFunctionAlgebra.sc.n : ℝ) * (D * Real.log GeneratedFunctionAlgebra.x) := mul_nonneg (Nat.cast_nonneg _) hw0
  have h_loc_12911 : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) * Real.log GeneratedFunctionAlgebra.sc.Y ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * (D * Real.log GeneratedFunctionAlgebra.x) :=
    mul_le_mul_of_nonneg_left hyw (Nat.cast_nonneg _)
  have hny : (GeneratedFunctionAlgebra.sc.n : ℝ) * Real.log GeneratedFunctionAlgebra.sc.Y ≤ GeneratedFunctionAlgebra.sc.n * (D * Real.log GeneratedFunctionAlgebra.x) :=
    mul_le_mul_of_nonneg_left hyw (Nat.cast_nonneg _)
  have hng : (GeneratedFunctionAlgebra.sc.n : ℝ) * Real.log R.q₀ ≤ GeneratedFunctionAlgebra.sc.n * (D * Real.log GeneratedFunctionAlgebra.x) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h_loc_21065 : Q < R.q₀ := lt_of_le_of_lt R.q_le_initial_bound R.threshold_lt_initial_q
  have h_lt_421 : (0 : ℝ) < Q := by exact_mod_cast R.q_prime.pos
  have h_le_4437 : Real.log Q ≤ Real.log R.q₀ := Real.log_le_log h_lt_421 (by exact_mod_cast h_loc_21065.le)
  have h_loc_17606 : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n := by
    simp only [AuxiliaryParameterBounds.q']; push_cast; ring
  have h_le_5184 : (R.q' : ℝ) ≤ GeneratedFunctionAlgebra.q := by
    rw [h_loc_17606]
    have h := R.scale_product_le
    have h1 : 1 ≤ GeneratedFunctionAlgebra.sc.lo ^ 3 := one_le_pow₀ h_le_1780
    have h2 : 0 ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n := by positivity
    calc (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n * 1 := by ring
      _ ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n * GeneratedFunctionAlgebra.sc.lo ^ 3 := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ GeneratedFunctionAlgebra.q := h
  have h_le_2292 : R.q' ≤ GeneratedFunctionAlgebra.q := by exact_mod_cast h_le_5184
  have h_loc_8283 : 0 < (Q : ℝ) * GeneratedFunctionAlgebra.sc.lo ^ 3 := mul_pos h_lt_421 (pow_pos hle_130 3)
  have h_loc_948 : ∀ X : ℝ, X * ((Q : ℝ) * GeneratedFunctionAlgebra.sc.lo ^ 3) ≤ GeneratedFunctionAlgebra.q → X < R.q' := by
    intro X hX
    have h := R.q_lt_scale_product
    have e : (Q : ℝ) ^ (R.r' + 1) * (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n * GeneratedFunctionAlgebra.sc.lo ^ 3 =
        ((Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n) * ((Q : ℝ) * GeneratedFunctionAlgebra.sc.lo ^ 3) := by ring
    rw [e] at h
    rw [h_loc_17606]
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hX h) h_loc_8283.le
  have h_loc_6387 : (Q : ℝ) * GeneratedFunctionAlgebra.sc.lo ^ 3 = Real.exp (Real.log Q + 3 * Real.log GeneratedFunctionAlgebra.sc.lo) := by
    rw [Real.exp_add, Real.exp_log h_lt_421, pow_eq_exp_mul_log hle_130]
    norm_num
  have eq : (GeneratedFunctionAlgebra.q : ℝ) = Real.exp (Real.log GeneratedFunctionAlgebra.q) := (Real.exp_log tan_101).symm
  have pf : ∀ p : R.supp, (5 : ℝ) ≤ ((R.L' p).P : ℝ) ∧ ((R.L' p).P : ℝ) ≤ (R.q₀ : ℝ) ^ 2 ∧
      ((R.L' p).Υ : ℝ) ≤ ((R.L' p).P : ℝ) * GeneratedFunctionAlgebra.sc.lo ^ 2 ∧ (R.L' p).sc.Y = GeneratedFunctionAlgebra.sc.Y ∧
      ((R.L' p).top : ℝ) = ((R.L' p).P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
    intro p
    have h5 : 5 ≤ (R.L' p).P := (R.pl p.1 p.2).five_le_of_matrix_bound
    have hmem := (R.mem_supp p.1).1 p.2
    have hle_118 : (R.L' p).P ≤ R.q₀ ^ 2 := by
      show (p.1.1.P : ℕ) ≤ R.q₀ ^ 2
      rcases hmem with h | h
      · exact h.2
      · rw [h]; exact le_trans h_loc_21065.le (Nat.le_self_pow two_ne_zero _)
    refine ⟨by exact_mod_cast h5, by exact_mod_cast hle_118, ?_, R.Y'_eq, Nat.cast_pow _ _⟩
    calc ((R.L' p).Υ : ℝ) = (((p.1.1.P : ℕ) : ℝ)) ^ (R.pl p.1 p.2).υ := Nat.cast_pow _ _
      _ ≤ _ := by rw [← R.lower_scale_eq]; exact (R.pl p.1 p.2).prime_pow_le
  have affine_lie_morphism_of_torsion_fixed : ∀ p : R.supp, 0 < ((R.L' p).P : ℝ) ∧ 1 ≤ Real.log ((R.L' p).P : ℝ) ∧
      Real.log ((R.L' p).P : ℝ) ≤ D * Real.log GeneratedFunctionAlgebra.x ∧
      (∀ k : ℕ, ((R.L' p).Υ : ℝ) ^ k ≤
        Real.exp (k * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log GeneratedFunctionAlgebra.sc.lo))) := by
    intro p
    obtain ⟨h_loc_11658, h_loc_3991, h_le_468, -, -⟩ := pf p
    have h_lt_117 : (0 : ℝ) < (R.L' p).P := by linarith
    refine ⟨h_lt_117, ?_, ?_, ?_⟩
    · have he : Real.exp 1 ≤ 5 := by
        have := Real.exp_one_lt_d9
        norm_num at this
        linarith
      have := Real.log_le_log (Real.exp_pos 1) (le_trans he h_loc_11658)
      rwa [Real.log_exp] at this
    · have h := Real.log_le_log h_lt_117 h_loc_3991
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    · intro k
      rw [Real.exp_nat_mul]
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      calc ((R.L' p).Υ : ℝ) ≤ ((R.L' p).P : ℝ) * GeneratedFunctionAlgebra.sc.lo ^ 2 := h_le_468
        _ = Real.exp (Real.log ((R.L' p).P : ℝ) + 2 * Real.log GeneratedFunctionAlgebra.sc.lo) := by
          rw [Real.exp_add, Real.exp_log h_lt_117, pow_eq_exp_mul_log hle_130 2]; norm_num
  have h_loc_9286 : ∀ p : R.supp, (GeneratedFunctionAlgebra.q : ℝ) * (R.L' p).Υ ≤
      Real.exp (Real.log GeneratedFunctionAlgebra.q + (Real.log ((R.L' p).P : ℝ) + 2 * Real.log GeneratedFunctionAlgebra.sc.lo)) := by
    intro p
    obtain ⟨-, -, -, h_arg_14090⟩ := affine_lie_morphism_of_torsion_fixed p
    have h := h_arg_14090 1
    rw [pow_one, Nat.cast_one, one_mul] at h
    rw [Real.exp_add, Real.exp_log tan_101]
    exact mul_le_mul_of_nonneg_left h tan_101.le
  have h_le_3273 : ∀ p : R.supp, GeneratedFunctionAlgebra.q * (R.L' p).Υ ≤ (R.L' p).top := by
    intro p
    obtain ⟨h_lt_117, h_lt_901, h_arg_4358, -⟩ := affine_lie_morphism_of_torsion_fixed p
    obtain ⟨-, -, -, -, htop⟩ := pf p
    have hc : R.Z ^ 5 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) := Nat.le_ceil _
    have h1 : (R.Z ^ 5 - 1) * 1 ≤ (R.Z ^ 5 - 1) * Real.log ((R.L' p).P : ℝ) :=
      mul_le_mul_of_nonneg_left h_lt_901 (by linarith)
    have h2 : R.Z ^ 5 * Real.log ((R.L' p).P : ℝ) ≤ (⌈R.Z ^ 5⌉₊ : ℝ) * Real.log ((R.L' p).P : ℝ) :=
      mul_le_mul_of_nonneg_right hc (by linarith)
    have : (GeneratedFunctionAlgebra.q : ℝ) * (R.L' p).Υ ≤ (R.L' p).top := by
      rw [htop, pow_eq_exp_mul_log h_lt_117]
      refine le_trans (h_loc_9286 p) (Real.exp_le_exp.2 ?_)
      linarith
    exact_mod_cast this
  have h_loc_17042 : ∀ p : R.supp, (GeneratedFunctionAlgebra.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2) := by
    intro p
    obtain ⟨-, -, h_arg_4358, -⟩ := affine_lie_morphism_of_torsion_fixed p
    refine le_trans (h_loc_9286 p) (Real.exp_le_exp.2 ?_)
    linarith
  have h_le_4702 : ∀ p : R.supp, R.q' * (R.L' p).Υ ≤ (R.L' p).top :=
    fun p => le_trans (Nat.mul_le_mul_right _ h_le_2292) (h_le_3273 p)
  have h_loc_8319 : ∀ p : R.supp, (R.L' p).sc.Y ^ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
    intro p
    obtain ⟨-, -, h_arg_4358, h_arg_14090⟩ := affine_lie_morphism_of_torsion_fixed p
    obtain ⟨-, -, -, hY, -⟩ := pf p
    rw [hY]
    apply h_loc_948
    rw [h_loc_6387, pow_eq_exp_mul_log h_mem_1528]
    calc Real.exp (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log GeneratedFunctionAlgebra.sc.Y) * ((R.L' p).Υ : ℝ) ^ 2 *
          Real.exp (Real.log Q + 3 * Real.log GeneratedFunctionAlgebra.sc.lo)
        ≤ Real.exp (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log GeneratedFunctionAlgebra.sc.Y) *
          Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log GeneratedFunctionAlgebra.sc.lo)) *
          Real.exp (Real.log Q + 3 * Real.log GeneratedFunctionAlgebra.sc.lo) := by
          gcongr; exact_mod_cast h_arg_14090 2
      _ ≤ Real.exp (Real.log GeneratedFunctionAlgebra.q) := by
          rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
      _ = GeneratedFunctionAlgebra.q := Real.exp_log tan_101
  have h_loc_20901 : ∀ p : R.supp, (R.L' p).P ^ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2) * (R.L' p).Υ ^ 2 ≤ R.q' := by
    intro p
    obtain ⟨h_lt_117, h_lt_901, h_arg_4358, h_arg_14090⟩ := affine_lie_morphism_of_torsion_fixed p
    have hd : ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by exact_mod_cast Nat.div_le_self _ _
    have factorial_smul_divided_power : ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * (D * Real.log GeneratedFunctionAlgebra.x) :=
      le_trans (mul_le_mul_of_nonneg_right hd (by linarith))
        (mul_le_mul_of_nonneg_left h_arg_4358 (Nat.cast_nonneg _))
    have : ((R.L' p).P : ℝ) ^ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2) * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
      apply h_loc_948
      rw [h_loc_6387, pow_eq_exp_mul_log h_lt_117]
      calc Real.exp (((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)) * ((R.L' p).Υ : ℝ) ^ 2 *
            Real.exp (Real.log Q + 3 * Real.log GeneratedFunctionAlgebra.sc.lo)
          ≤ Real.exp (((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)) *
            Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log GeneratedFunctionAlgebra.sc.lo)) *
            Real.exp (Real.log Q + 3 * Real.log GeneratedFunctionAlgebra.sc.lo) := by
            gcongr; exact_mod_cast h_arg_14090 2
        _ ≤ Real.exp (Real.log GeneratedFunctionAlgebra.q) := by
            rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = GeneratedFunctionAlgebra.q := Real.exp_log tan_101
    exact_mod_cast this.le
  refine ⟨fun p => ⟨?_, ?_, h_le_4702 p, h_loc_17042 p⟩, fun p hp => ?_, fun p hp => ?_⟩
  ·
    obtain ⟨h_lt_117, h_lt_901, h_arg_4358, h_arg_14090⟩ := affine_lie_morphism_of_torsion_fixed p
    obtain ⟨-, -, -, hY, -⟩ := pf p
    unfold BlowupSequenceOpenCover.arithmetic_parameter_condition_1
    refine ⟨?_, ?_, Or.inl (h_le_3273 p)⟩
    · rw [hY, pow_eq_exp_mul_log h_mem_1528]
      calc Real.exp (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log GeneratedFunctionAlgebra.sc.Y) * ((R.L' p).Υ : ℝ) ^ 4
          ≤ Real.exp (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log GeneratedFunctionAlgebra.sc.Y) *
            Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log GeneratedFunctionAlgebra.sc.lo)) := by
            gcongr; exact_mod_cast h_arg_14090 4
        _ ≤ Real.exp (Real.log GeneratedFunctionAlgebra.q) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = GeneratedFunctionAlgebra.q := Real.exp_log tan_101
    · have hmp : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) * Real.log ((R.L' p).P : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * (D * Real.log GeneratedFunctionAlgebra.x) :=
        mul_le_mul_of_nonneg_left h_arg_4358 (Nat.cast_nonneg _)
      have : ((R.L' p).P : ℝ) ^ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * ((R.L' p).Υ : ℝ) ^ 4 ≤ GeneratedFunctionAlgebra.q := by
        rw [pow_eq_exp_mul_log h_lt_117]
        calc Real.exp (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log ((R.L' p).P : ℝ)) * ((R.L' p).Υ : ℝ) ^ 4
            ≤ Real.exp (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log ((R.L' p).P : ℝ)) *
              Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log GeneratedFunctionAlgebra.sc.lo)) := by
              gcongr; exact_mod_cast h_arg_14090 4
          _ ≤ Real.exp (Real.log GeneratedFunctionAlgebra.q) := by
              rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
          _ = GeneratedFunctionAlgebra.q := Real.exp_log tan_101
      exact_mod_cast this
  ·
    unfold BlowupSequenceOpenCover.RelativeDifferentialPointData
    exact ⟨(h_loc_8319 p).le, h_loc_20901 p, Or.inl (h_le_4702 p)⟩
  ·
    have hPQ : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2
    obtain ⟨h_lt_117, h_lt_901, h_arg_4358, h_arg_14090⟩ := affine_lie_morphism_of_torsion_fixed p
    obtain ⟨-, -, h_le_468, hY, -⟩ := pf p
    have hQP : ((R.L' p).P : ℝ) = Q := by
      show ((p.1.1.P : ℕ) : ℝ) = Q
      exact_mod_cast hPQ
    unfold BlowupSequenceOpenCover.arithmetic_parameter_condition_1
    refine ⟨?_, ?_, Or.inl (h_le_3273 p)⟩
    · rw [hY, pow_eq_exp_mul_log h_mem_1528]
      calc Real.exp (GeneratedFunctionAlgebra.sc.n * Real.log GeneratedFunctionAlgebra.sc.Y) * ((R.L' p).Υ : ℝ) ^ 4
          ≤ Real.exp (GeneratedFunctionAlgebra.sc.n * Real.log GeneratedFunctionAlgebra.sc.Y) *
            Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log GeneratedFunctionAlgebra.sc.lo)) := by
            gcongr; exact_mod_cast h_arg_14090 4
        _ ≤ Real.exp (Real.log GeneratedFunctionAlgebra.q) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = GeneratedFunctionAlgebra.q := Real.exp_log tan_101
    · have h_loc_18716 : (Q : ℝ) ^ 4 * GeneratedFunctionAlgebra.sc.lo ^ 5 ≤ (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n := by
        rw [pow_eq_exp_mul_log h_lt_421, pow_eq_exp_mul_log hle_130, pow_eq_exp_mul_log h_loc_14375, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have h1 : GeneratedFunctionAlgebra.x * Real.log R.q₀ ≤ GeneratedFunctionAlgebra.sc.n * Real.log R.q₀ := mul_le_mul_of_nonneg_right hn_ge hg0
        have h2 : (GeneratedFunctionAlgebra.x - 4) * Real.log GeneratedFunctionAlgebra.x ≤ (GeneratedFunctionAlgebra.x - 4) * Real.log R.q₀ :=
          mul_le_mul_of_nonneg_left hlg (by linarith)
        have h3 : 5 * D * Real.log GeneratedFunctionAlgebra.x ≤ (GeneratedFunctionAlgebra.x - 4) * Real.log GeneratedFunctionAlgebra.x :=
          mul_le_mul_of_nonneg_right (by linarith) hlo_200
        push_cast
        linarith
      have h_loc_17296 : ((R.L' p).Υ : ℝ) ≤ Q * GeneratedFunctionAlgebra.sc.lo ^ 2 := by rw [← hQP]; exact h_le_468
      have hn3 : 0 ≤ (Q : ℝ) ^ R.r' * GeneratedFunctionAlgebra.sc.lo ^ 3 := mul_nonneg (by positivity) (pow_nonneg hle_130.le 3)
      have : ((R.L' p).P : ℝ) ^ R.r' * ((R.L' p).Υ : ℝ) ^ 4 ≤ GeneratedFunctionAlgebra.q := by
        rw [hQP]
        calc (Q : ℝ) ^ R.r' * ((R.L' p).Υ : ℝ) ^ 4 ≤ (Q : ℝ) ^ R.r' * ((Q : ℝ) * GeneratedFunctionAlgebra.sc.lo ^ 2) ^ 4 := by
              gcongr
          _ = ((Q : ℝ) ^ R.r' * GeneratedFunctionAlgebra.sc.lo ^ 3) * ((Q : ℝ) ^ 4 * GeneratedFunctionAlgebra.sc.lo ^ 5) := by ring
          _ ≤ ((Q : ℝ) ^ R.r' * GeneratedFunctionAlgebra.sc.lo ^ 3) * (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n := mul_le_mul_of_nonneg_left h_loc_18716 hn3
          _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n * GeneratedFunctionAlgebra.sc.lo ^ 3 := by ring
          _ ≤ GeneratedFunctionAlgebra.q := R.scale_product_le
      exact_mod_cast this
  ·
    obtain ⟨h_lt_117, h_lt_901, h_arg_4358, h_arg_14090⟩ := affine_lie_morphism_of_torsion_fixed p
    have h_loc_13047 : ((R.L' p).P : ℝ) = R.q₀ := by
      show ((p.1.1.P : ℕ) : ℝ) = R.q₀
      exact_mod_cast hp
    unfold BlowupSequenceOpenCover.RelativeDifferentialPointData
    refine ⟨(h_loc_8319 p).le, ?_, Or.inl (h_le_4702 p)⟩
    have : ((R.L' p).P : ℝ) ^ GeneratedFunctionAlgebra.sc.n * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
      apply h_loc_948
      rw [h_loc_13047, h_loc_6387, pow_eq_exp_mul_log h_loc_14375]
      calc Real.exp (GeneratedFunctionAlgebra.sc.n * Real.log R.q₀) * ((R.L' p).Υ : ℝ) ^ 2 *
            Real.exp (Real.log Q + 3 * Real.log GeneratedFunctionAlgebra.sc.lo)
          ≤ Real.exp (GeneratedFunctionAlgebra.sc.n * Real.log R.q₀) *
            Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log GeneratedFunctionAlgebra.sc.lo)) *
            Real.exp (Real.log Q + 3 * Real.log GeneratedFunctionAlgebra.sc.lo) := by
            gcongr; exact_mod_cast h_arg_14090 2
        _ ≤ Real.exp (Real.log GeneratedFunctionAlgebra.q) := by
            rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = GeneratedFunctionAlgebra.q := Real.exp_log tan_101
    exact_mod_cast this.le

end ExtendedRiemannHypothesis_1.GaloisAction_2
