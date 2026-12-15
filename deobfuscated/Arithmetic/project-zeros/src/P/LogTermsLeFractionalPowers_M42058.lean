module
public import P.WittGaloisParameters_M21911
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.ExistsIndependentSubsetRankBound_M97575
public import P.NonnegOfInvariantApproximation_M68529
public import P.BoundOfGaloisAction_M48304

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.GaloisDistribution.GaloisOrbits_5
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.GaloisAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_same_power_classes_generated (E : BlowupSequenceOpenCover L) :
    (100 : ℝ) ≤ E.Z ∧ (5 : ℝ) ≤ (E.P : ℝ) ∧ (E.P : ℝ) ≤ E.Z ∧ 1 ≤ Fintype.card E.w.D ∧
      (Fintype.card E.w.D : ℝ) ≤ E.Z ∧ E.w.extension_set_of_finset ^ 4 ≤ E.Z := by
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_loc_11658 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.five_le_of_matrix_bound
  have exists_normalized_moment_derivative : 1 ≤ Fintype.card E.w.D := com_125.Field.Quantitative_1.FlatUltrafilterModel.one_le_card_domain E.w
  have h_loc_24026 : (Fintype.card E.w.D : ℝ) ≤ E.w.extension_set_of_finset := com_125.Field.Quantitative_1.FlatUltrafilterModel.card_domain_le_bound E.w
  have h_ne_85 : (1 : ℝ) ≤ E.w.extension_set_of_finset := le_trans (by exact_mod_cast exists_normalized_moment_derivative) h_loc_24026
  have h_le_7833 := E.extension_set_le
  refine ⟨int_109, h_loc_11658, ?_, exists_normalized_moment_derivative, ?_, ?_⟩
  · exact le_trans (le_self_pow₀ (by linarith) (by omega)) E.pow_le
  · exact h_loc_24026.trans (le_trans (le_self_pow₀ h_ne_85 (by norm_num)) h_le_7833)
  · exact le_trans (pow_le_pow_right₀ h_ne_85 (by norm_num)) h_le_7833

theorem log_terms_le_fractional_powers (E : BlowupSequenceOpenCover L) (hcR : 1 ≤ E.nat_matrix_to_real) :
    1 ≤ E.g.β ∧ E.sc.T ≤ E.g.β * E.sc.T ∧ E.g.β ≤ E.g.β * E.sc.T ∧ E.g.β * E.sc.T ≤ E.sc.lo ∧
      (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ E.sc.lo ∧ E.g.β⁻¹ ≤ E.sc.τ ∧ E.sc.Y ≤ 2 * E.sc.lo := by
  obtain ⟨⟨⟨-, h_mem_1684⟩, -, -, h_loc_22088, h_le_5813, -, -, -, h_loc_24559⟩, -⟩ := E.log_terms_le_fractional_powers
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_le_1699 : 1 ≤ E.g.β := le_trans (one_le_pow₀ pol_110) h_loc_22088
  have h_loc_8098 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  refine ⟨h_le_1699, le_mul_of_one_le_left (by linarith) h_le_1699, le_mul_of_one_le_right (by linarith) pol_110,
    le_trans (le_self_pow₀ h_loc_8098 (by omega)) h_le_5813, h_le_5813, h_mem_1684, h_loc_24559⟩

theorem prime_exponent_bounds (E : BlowupSequenceOpenCover L) (hcR : 1 ≤ E.nat_matrix_to_real) :
    1 ≤ E.υ ∧ (E.υ : ℝ) ≤ E.Z / 5 + 1 ∧ E.sc.lo ≤ (E.P : ℝ) ^ E.υ ∧ 100 ≤ E.sc.lo := by
  obtain ⟨int_109, h_loc_11658, -, -, -, -⟩ := exists_same_power_classes_generated E
  obtain ⟨-, h_le_2001, -, h_arg_4420, -, -, -⟩ := log_terms_le_fractional_powers E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have h_loc_22210 : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have h_loc_6038 : 100 ≤ E.sc.lo := by linarith
  have h_le_4215 : E.sc.lo ≤ E.sc.lo ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have h_le_7858 : E.sc.lo ^ 2 ≤ ((E.P : ℕ) : ℝ) ^ E.υ := E.lower_scale_sq_le_prime_pow
  have h_mem_1873 : ((E.P : ℕ) : ℝ) ^ E.υ ≤ (E.P : ℕ) * E.sc.lo ^ 2 := E.prime_pow_le
  have h_le_5297 : 1 ≤ E.υ := by
    rcases Nat.eq_zero_or_pos E.υ with h | h
    · exfalso
      rw [h, pow_zero] at h_le_7858
      nlinarith
    · exact h
  have h_le_7534 : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have := Real.exp_one_lt_d9
    linarith
  have h_loc_5751 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ Real.log (E.P : ℝ) + 2 * Real.sqrt E.Z := by
    have h1 : Real.log ((E.P : ℝ) ^ E.υ) ≤ Real.log ((E.P : ℝ) * E.sc.lo ^ 2) :=
      Real.log_le_log (pow_pos hP0 _) h_mem_1873
    rw [Real.log_pow, Real.log_mul hP0.ne' (by positivity), Real.log_pow] at h1
    have := E.parameter_eq_2
    push_cast at h1
    linarith
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ E.Z)
  have h_le_5896 : 10 ≤ Real.sqrt E.Z := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt int_109
  refine ⟨h_le_5297, ?_, h_le_4215.trans h_le_7858, h_loc_6038⟩
  have h_loc_22660 : (0 : ℝ) ≤ (E.υ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ E.υ := by exact_mod_cast h_le_5297
    linarith
  have h2 : ((E.υ : ℝ) - 1) * 1 ≤ ((E.υ : ℝ) - 1) * Real.log (E.P : ℝ) :=
    mul_le_mul_of_nonneg_left h_le_7534 h_loc_22660
  have h3 : 2 * Real.sqrt E.Z ≤ E.Z / 5 := by nlinarith
  nlinarith

theorem scale_bounds_1 (E : BlowupSequenceOpenCover L) (hcR : 1 ≤ E.nat_matrix_to_real) :
    E.sc.lo ≤ E.sc.Y ∧ E.sc.Y ≤ (E.P : ℝ) ^ (E.υ + 1) := by
  obtain ⟨-, h_loc_11658, -, -, -, -⟩ := exists_same_power_classes_generated E
  obtain ⟨-, -, -, -, -, -, h_loc_24559⟩ := log_terms_le_fractional_powers E hcR
  obtain ⟨-, -, h_le_62, -⟩ := prime_exponent_bounds E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P', hP'⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.sum_fiber_eq_sum_sigma
      rw [h, Finset.sum_empty] at this
      exact zero_ne_one this
    exact (E.sc.exists_computable_growth_exponent P' hP').1.trans (E.sc.exists_computable_growth_exponent P' hP').2
  · rw [pow_succ]
    have h2 : ((E.P : ℝ)) ^ E.υ * 2 ≤ (E.P : ℝ) ^ E.υ * (E.P : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_pos hP0 _).le
    linarith

theorem le_prime_pow_ceil (E : BlowupSequenceOpenCover L) : E.Z ≤ (E.P : ℝ) ^ ⌈E.Z⌉₊ := by
  obtain ⟨-, h_loc_11658, -, -, -, -⟩ := exists_same_power_classes_generated E
  have h1 : E.Z ≤ (⌈E.Z⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈E.Z⌉₊ : ℝ) ≤ (2 : ℝ) ^ ⌈E.Z⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact h1.trans (h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _))

theorem witt_root_ceiling_bounds (E : BlowupSequenceOpenCover L) (hcR : 1 ≤ E.nat_matrix_to_real) {m r : ℕ} (h_loc_17113 : (m : ℝ) ≤ E.Z) (h_linIndep_34 : (r : ℝ) ≤ E.Z ^ 3) :
    4 * E.υ * r + 2 * E.υ + (E.υ + 1) * m + ⌈E.Z ^ 2⌉₊ + 1 ≤ ⌈E.Z ^ 5⌉₊ ∧
      3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ ≤ ⌈E.Z ^ 2⌉₊ := by
  obtain ⟨int_109, -, -, -, -, -⟩ := exists_same_power_classes_generated E
  obtain ⟨-, h_arg_1926, -, -⟩ := prime_exponent_bounds E hcR
  have h_le_5876 : E.Z ^ 5 ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := Nat.le_ceil _
  have h_le_1690 : E.Z ^ 2 ≤ (⌈E.Z ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have h_loc_5192 : (⌈E.Z ^ 2⌉₊ : ℝ) < E.Z ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_loc_2548 : (⌈E.Z⌉₊ : ℝ) < E.Z + 1 := Nat.ceil_lt_add_one (by linarith)
  have h_loc_16041 : (0 : ℝ) ≤ E.υ := by positivity
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h_loc_17972 : (E.υ : ℝ) * r ≤ (E.Z / 5 + 1) * E.Z ^ 3 := mul_le_mul h_arg_1926 h_linIndep_34 hr0 (by positivity)
  have h_loc_21018 : ((E.υ : ℝ) + 1) * m ≤ (E.Z / 5 + 2) * E.Z := mul_le_mul (by linarith) h_loc_17113 hm0 (by positivity)
  have h_loc_23581 : (0 : ℝ) ≤ E.Z ^ 3 := by positivity
  have h_le_6563 : E.Z ^ 5 = E.Z ^ 3 * E.Z * E.Z := by ring
  have hZ2 : E.Z ^ 2 * 100 ≤ E.Z ^ 3 := by nlinarith
  have h_loc_478 : E.Z ^ 3 * 100 ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_left int_109 h_loc_23581
  have h_le_4002 : E.Z ^ 3 * E.Z * 100 ≤ E.Z ^ 3 * E.Z * E.Z :=
    mul_le_mul_of_nonneg_left int_109 (by positivity)
  refine ⟨?_, ?_⟩
  · have : (4 * E.υ * r + 2 * E.υ + (E.υ + 1) * m + ⌈E.Z ^ 2⌉₊ + 1 : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := by
      nlinarith
    exact_mod_cast this
  · have : (3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ : ℝ) ≤ ⌈E.Z ^ 2⌉₊ := by
      nlinarith
    exact_mod_cast this

theorem card_mul_log_le_pow (E : BlowupSequenceOpenCover L) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ E.Z ^ 3 + 2) {k q : ℕ}
    (hk : (k : ℝ) ≤ 3 * E.Z ^ 5) (tan_101 : 0 < q) (hq : (q : ℝ) ≤ (E.P : ℝ) ^ k) :
    a * (Fintype.card E.w.D : ℝ) * Real.log q ≤ E.Z ^ 12 := by
  obtain ⟨int_109, h_loc_11658, h_loc_3635, -, h_loc_13288, -⟩ := exists_same_power_classes_generated E
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast tan_101
  have h_loc_3603 : Real.log q ≤ k * Real.log (E.P : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hq
  have h_le_110 : Real.log (E.P : ℝ) ≤ E.Z := (Real.log_le_sub_one_of_pos hP0).trans (by linarith)
  have h_le_5078 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by linarith)
  have h_le_5005 : 0 ≤ Real.log q := Real.log_nonneg tangent_size_one_of_height_axioms
  have hk' : (k : ℝ) * Real.log (E.P : ℝ) ≤ 3 * E.Z ^ 5 * E.Z :=
    mul_le_mul hk h_le_110 h_le_5078 (by positivity)
  have h_loc_23581 : 2 ≤ E.Z ^ 3 := le_trans (by norm_num) (le_trans int_109 (le_self_pow₀ (by linarith) (by norm_num)))
  calc a * (Fintype.card E.w.D : ℝ) * Real.log q ≤ (2 * E.Z ^ 3) * E.Z * (3 * E.Z ^ 5 * E.Z) := by
        gcongr
        · linarith
        · linarith
    _ = 6 * E.Z ^ 10 := by ring
    _ ≤ E.Z ^ 2 * E.Z ^ 10 := by gcongr; nlinarith
    _ = E.Z ^ 12 := by ring

theorem quartic_le_prime_pow (E : BlowupSequenceOpenCover L) : 125 * E.Z ^ 4 ≤ (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) := by
  obtain ⟨int_109, h_loc_11658, -, -, -, -⟩ := exists_same_power_classes_generated E
  have h1 := le_prime_pow_ceil E
  calc 125 * E.Z ^ 4 ≤ (E.P : ℝ) ^ 3 * ((E.P : ℝ) ^ ⌈E.Z⌉₊) ^ 4 := by
        gcongr
        · calc (125 : ℝ) = 5 ^ 3 := by norm_num
            _ ≤ (E.P : ℝ) ^ 3 := by gcongr
    _ = (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) := by ring

theorem witt_dimension_scale_bound (E : BlowupSequenceOpenCover L) (hcR : 1 ≤ E.nat_matrix_to_real) {m r : ℕ} (h_loc_17113 : (m : ℝ) ≤ E.Z)
    (h_linIndep_34 : (r : ℝ) ≤ E.Z ^ 3) {Q : ℝ} (hQ : (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ ≤ Q) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ E.sc.Y) :
    4 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * x ^ m / Q ≤ E.sc.τ / 8 := by
  obtain ⟨int_109, h_loc_11658, -, -, h_loc_13288, -⟩ := exists_same_power_classes_generated E
  obtain ⟨h_le_1699, h_le_2001, h_le_1924, h_arg_4420, -, h_mem_1684, -⟩ := log_terms_le_fractional_powers E hcR
  obtain ⟨-, -, h_le_62, -⟩ := prime_exponent_bounds E hcR
  obtain ⟨-, hY⟩ := scale_bounds_1 E hcR
  obtain ⟨-, hN2⟩ := witt_root_ceiling_bounds E hcR h_loc_17113 h_linIndep_34
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have h_ne_zero_368 : 0 < Q := lt_of_lt_of_le (pow_pos hP0 _) hQ
  have h_ne_zero_1056 : 0 < E.g.β := by linarith
  have hA : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) ≤ 125 * E.Z ^ 4 := by
    have h1 : ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ (2 * E.Z ^ 3) * E.Z := by
      have h_loc_23581 : 1 ≤ E.Z ^ 3 := by nlinarith
      gcongr
      linarith
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 4]
  have hxm : x ^ m ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hx0 (hx.trans hY) m
  have h_lt_9 : E.g.β ≤ (E.P : ℝ) ^ E.υ := h_le_1924.trans (h_arg_4420.trans h_le_62)
  have key : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m * E.g.β ≤ Q := by
    calc 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m * E.g.β
        ≤ (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) * (E.P : ℝ) ^ ((E.υ + 1) * m) * (E.P : ℝ) ^ E.υ := by
          gcongr
          exact hA.trans (quartic_le_prime_pow E)
      _ = (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ) := by ring
      _ ≤ (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ := pow_le_pow_right₀ hP1 hN2
      _ ≤ Q := hQ
  rw [div_le_iff₀ h_ne_zero_368]
  have h2 : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m ≤ E.g.β⁻¹ * Q := by
    rw [le_inv_mul_iff₀ h_ne_zero_1056]
    linarith
  have h3 : E.g.β⁻¹ * Q ≤ E.sc.τ * Q := mul_le_mul_of_nonneg_right h_mem_1684 h_ne_zero_368.le
  nlinarith

theorem scale_product_le_modulus (E : BlowupSequenceOpenCover L) (hcR : 1 ≤ E.nat_matrix_to_real) {c m r : ℕ} (hc : c ≤ E.nat_matrix_to_real) (h_loc_17113 : (m : ℝ) ≤ E.Z)
    (h_linIndep_34 : (r : ℝ) ≤ E.Z ^ 3) {Q : ℝ} (hQ : (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ ≤ Q) :
    E.sc.Y ^ m * (E.g.β * E.sc.T) ^ c ≤ Q := by
  obtain ⟨int_109, h_loc_11658, -, -, -, -⟩ := exists_same_power_classes_generated E
  obtain ⟨h_le_1699, -, -, -, h_le_5813, -, -⟩ := log_terms_le_fractional_powers E hcR
  obtain ⟨-, -, h_le_62, h_loc_6038⟩ := prime_exponent_bounds E hcR
  obtain ⟨h_le_6472, hY⟩ := scale_bounds_1 E hcR
  obtain ⟨-, hN2⟩ := witt_root_ceiling_bounds E hcR h_loc_17113 h_linIndep_34
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_loc_8098 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  calc E.sc.Y ^ m * (E.g.β * E.sc.T) ^ c ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) * (E.P : ℝ) ^ E.υ := by
        gcongr
        · rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hY m
        · exact (pow_le_pow_right₀ h_loc_8098 hc).trans (h_le_5813.trans h_le_62)
    _ = (E.P : ℝ) ^ ((E.υ + 1) * m + E.υ) := by ring
    _ ≤ (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ := pow_le_pow_right₀ hP1 (by omega)
    _ ≤ Q := hQ

theorem witt_prime_power_bounds (E : BlowupSequenceOpenCover L) (hcR : 1 ≤ E.nat_matrix_to_real) {c r : ℕ} (hc : c ≤ E.nat_matrix_to_real) (h_linIndep_34 : (r : ℝ) ≤ E.Z ^ 3)
    (hT : E.Z ^ 12 ≤ E.sc.T) :
    E.sc.T ^ c ≤ (E.P : ℝ) ^ E.υ ∧
      8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) / (E.P : ℝ) ^ E.υ ≤ E.sc.τ ∧
      E.w.extension_set_of_finset ^ 4 * (E.P : ℝ) ≤ (E.P : ℝ) ^ E.υ := by
  obtain ⟨int_109, h_loc_11658, h_loc_3635, -, h_loc_13288, h_le_5459⟩ := exists_same_power_classes_generated E
  obtain ⟨h_le_1699, h_le_2001, h_le_1924, h_arg_4420, h_le_5813, h_mem_1684, -⟩ := log_terms_le_fractional_powers E hcR
  obtain ⟨-, -, h_le_62, h_loc_6038⟩ := prime_exponent_bounds E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_loc_8098 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_le_7858 : E.sc.lo ^ 2 ≤ ((E.P : ℕ) : ℝ) ^ E.υ := E.lower_scale_sq_le_prime_pow
  have hZ2 : E.Z * E.Z ≤ E.Z ^ 12 := by
    rw [← pow_two]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · calc E.sc.T ^ c ≤ (E.g.β * E.sc.T) ^ c := by gcongr
      _ ≤ (E.g.β * E.sc.T) ^ E.nat_matrix_to_real := pow_le_pow_right₀ h_loc_8098 hc
      _ ≤ (E.P : ℝ) ^ E.υ := h_le_5813.trans h_le_62
  · have hu0 : 0 < (E.P : ℝ) ^ E.υ := pow_pos hP0 _
    have h_ne_zero_1056 : 0 < E.g.β := by linarith
    have hA : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
      have h_loc_23581 : 1 ≤ E.Z ^ 3 := by nlinarith
      have h1 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ 8 * (2 * E.Z ^ 3) * E.Z := by
        gcongr
        linarith
      have h2 : 8 * (2 * E.Z ^ 3) * E.Z ≤ E.Z ^ 12 := by
        have : E.Z ^ 12 = E.Z ^ 4 * E.Z ^ 8 := by ring
        have h_loc_9582 : 16 ≤ E.Z ^ 8 := by nlinarith [pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ E.Z) (by norm_num : 1 ≤ 8)]
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 4]
      linarith
    rw [div_le_iff₀ hu0]
    have h1 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * E.g.β ≤ (E.P : ℝ) ^ E.υ := by
      calc 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * E.g.β ≤ (E.g.β * E.sc.T) * (E.g.β * E.sc.T) := by
            nlinarith
        _ = (E.g.β * E.sc.T) ^ 2 := by ring
        _ ≤ E.sc.lo ^ 2 := by gcongr
        _ ≤ _ := h_le_7858
    have h2 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.g.β⁻¹ * (E.P : ℝ) ^ E.υ := by
      rw [le_inv_mul_iff₀ h_ne_zero_1056]; linarith
    have h3 : E.g.β⁻¹ * (E.P : ℝ) ^ E.υ ≤ E.sc.τ * (E.P : ℝ) ^ E.υ := mul_le_mul_of_nonneg_right h_mem_1684 hu0.le
    linarith
  · have h1 : E.w.extension_set_of_finset ^ 4 * (E.P : ℝ) ≤ E.Z * E.Z := mul_le_mul h_le_5459 h_loc_3635 hP0.le (by linarith)
    linarith

end ExtendedRiemannHypothesis_1.GaloisDistribution.GaloisOrbits_5

end
