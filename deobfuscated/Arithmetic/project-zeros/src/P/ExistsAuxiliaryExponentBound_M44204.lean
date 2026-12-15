module

public import P.GaloisInfinitePlace_M35235

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisIntegers

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_auxiliary_exponent_bound (a : ℝ) (ha : 0 ≤ a) (cH d eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c' nat_matrix_to_real h_arg_5990 : ℕ) (h_arg_13372 : ℝ) (h_le_3644 : 1 ≤ h_arg_13372) (h_loc_6340 : 2 ≤ eq_zero_of_forall_lie_eq_zero)
    (h_loc_852 : h_arg_5990 ≤ eq_zero_of_forall_lie_eq_zero) (hcR : nat_matrix_to_real = h_arg_5990 + 8) (h_le_7125 : nat_matrix_to_real ≤ c') (h_loc_2794 : 5 * eq_zero_of_forall_lie_eq_zero * h_arg_13372 + 1 ≤ primitiveElementConstant_1) :
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ (x T h lo Y Λ extension_set_of_finset Z : ℝ), x₀ ≤ x → x ^ c ≤ T →
      T ^ c ≤ h → (h * T) ^ c ≤ lo → (h * T) ^ c ≤ Λ → lo ≤ Y → Real.log Y ≤ B * Real.log x → x ≤ Z →
      Z ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) → 10 * h_arg_13372 * max extension_set_of_finset 1 ≤ Z →
      Z ^ (10 * (eq_zero_of_forall_lie_eq_zero + primitiveElementConstant_1) + 100) ≤ h ∧ (Z ^ eq_zero_of_forall_lie_eq_zero) ^ 20 ≤ T ∧ (Z ^ eq_zero_of_forall_lie_eq_zero) ^ c' ≤ T ∧ (x ^ (a + 12)) ^ (cH + 1) ≤ T ∧
      (T ^ c)⁻¹ ≤ ((Z ^ eq_zero_of_forall_lie_eq_zero) ^ (nat_matrix_to_real + 2))⁻¹ ∧ (T ^ c)⁻¹ ≤ ((Z ^ eq_zero_of_forall_lie_eq_zero) ^ nat_matrix_to_real)⁻¹ ∧ (T ^ c)⁻¹ ≤ (T ^ c')⁻¹ ∧
      (⌈Z⌉₊ : ℝ) * Real.log Y ≤ Z ^ eq_zero_of_forall_lie_eq_zero ∧ 1 ≤ h * x * Z ^ eq_zero_of_forall_lie_eq_zero ∧ (h * x * Z ^ eq_zero_of_forall_lie_eq_zero) ^ c' ≤ lo ∧
      (h * x * Z ^ eq_zero_of_forall_lie_eq_zero * Z ^ eq_zero_of_forall_lie_eq_zero) ^ c' ≤ Λ ∧ h * x * (Z ^ eq_zero_of_forall_lie_eq_zero) ^ (c' + 1) ≤ Real.exp ((Z ^ eq_zero_of_forall_lie_eq_zero) ^ 5) ∧
      (c' : ℝ) ≤ Z ^ eq_zero_of_forall_lie_eq_zero ∧ Z ^ 2 * Real.exp (((Z ^ eq_zero_of_forall_lie_eq_zero) ^ 5) ^ h_arg_13372 * h_arg_13372) ≤ Real.exp (Z ^ primitiveElementConstant_1) ∧
      h_arg_13372 * max extension_set_of_finset 1 * (Z ^ eq_zero_of_forall_lie_eq_zero) ^ 2 * (10 * (((Z ^ eq_zero_of_forall_lie_eq_zero) ^ nat_matrix_to_real)⁻¹ * (Z ^ eq_zero_of_forall_lie_eq_zero) ^ 2)) ≤ ((Z ^ eq_zero_of_forall_lie_eq_zero) ^ h_arg_5990)⁻¹ ∧
      ∀ β₁ : ℝ, h * x / (Real.exp 1 * Z) ≤ β₁ → β₁ ≤ h * x →
        (Z ^ eq_zero_of_forall_lie_eq_zero) ^ c' ≤ β₁ ∧ (Z ^ eq_zero_of_forall_lie_eq_zero) ^ nat_matrix_to_real ≤ β₁ ∧ (β₁ * Z ^ eq_zero_of_forall_lie_eq_zero) ^ nat_matrix_to_real ≤ lo ∧ (β₁ * Z ^ eq_zero_of_forall_lie_eq_zero) ^ nat_matrix_to_real ≤ Λ ∧
          1 ≤ β₁ * Z ∧ β₁ * Z ≤ Real.exp ((Z ^ eq_zero_of_forall_lie_eq_zero) ^ 5) := by
  subst hcR
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31)) ≤ K :=
    ⟨_, Nat.le_ceil _⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, (a + 12) * ((cH + 1 : ℕ) : ℝ) ≤ A := ⟨_, Nat.le_ceil _⟩
  refine ⟨K * (10 * (eq_zero_of_forall_lie_eq_zero + primitiveElementConstant_1) + 100 + eq_zero_of_forall_lie_eq_zero * (c' + 2) + 20 * eq_zero_of_forall_lie_eq_zero + 2) + A + c' + 1,
    fun c hc B => ?_⟩
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = 2 * (|B| + 1 + (K : ℝ) * eq_zero_of_forall_lie_eq_zero * (c' + 1)) := ⟨_, rfl⟩
  refine ⟨max 10 (max (c' : ℝ) (4 * B' ^ 2)), ?_⟩
  intro x T h lo Y Λ extension_set_of_finset Z hx h_loc_6446 h_arg_5190 hlo hΛ h_le_6472 hY h_loc_21712 h_loc_11651 h_mem_1363
  have h_ne_zero_906 : 10 ≤ x := le_trans (le_max_left _ _) hx
  have h_cont_140 : (c' : ℝ) ≤ x := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hx
  have hxB : 4 * B' ^ 2 ≤ x := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h_le_4131 : 10 ≤ Z := by linarith
  have map_zeta_ratio : 1 ≤ Z := by linarith
  have h_diff : 0 < Z := by linarith
  have hZne : Z ≠ 0 := h_diff.ne'
  have h_ne_zero_322 : eq_zero_of_forall_lie_eq_zero ≠ 0 := by omega
  have h_loc_12289 : Z ≤ x ^ K := by
    calc Z ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) := h_loc_11651
      _ ≤ x ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hK
      _ = x ^ K := Real.rpow_natCast x K
  have h_lt_795 : c' ≤ c := by omega
  have pol_110 : 1 ≤ T := le_trans (one_le_pow₀ hx1) h_loc_6446
  have adj_101 : 0 < T := by linarith
  have h_le_8661 : ∀ m : ℕ, m ≤ c → x ^ m ≤ T := fun m hm =>
    le_trans (pow_le_pow_right₀ hx1 hm) h_loc_6446
  have hZT : ∀ n : ℕ, n ≤ 10 * (eq_zero_of_forall_lie_eq_zero + primitiveElementConstant_1) + 100 + eq_zero_of_forall_lie_eq_zero * (c' + 2) + 20 * eq_zero_of_forall_lie_eq_zero + 2 →
      Z ^ n ≤ T := by
    intro n hn
    calc Z ^ n ≤ (x ^ K) ^ n := pow_le_pow_left₀ h_diff.le h_loc_12289 n
      _ = x ^ (K * n) := (pow_mul x K n).symm
      _ ≤ T := h_le_8661 _ (le_trans (Nat.mul_le_mul_left K hn) (by omega))
  have h_le_2385 : T ≤ T ^ c := le_self_pow₀ pol_110 (by omega)
  have h_loc_14470 : T ≤ h := le_trans h_le_2385 h_arg_5190
  have h_le_3732 : 1 ≤ h := le_trans pol_110 h_loc_14470
  have log_height_linear_family : 0 < h := by linarith
  have h_loc_7722 : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have h_le_5352 : ∀ m : ℕ, m ≤ c → (h * T) ^ m ≤ lo := fun m hm =>
    le_trans (pow_le_pow_right₀ h_loc_7722 hm) hlo
  have h_loc_8054 : ∀ m : ℕ, m ≤ c → (h * T) ^ m ≤ Λ := fun m hm =>
    le_trans (pow_le_pow_right₀ h_loc_7722 hm) hΛ
  have h_le_5879 : h ≤ Y := by
    have h1 : h ≤ h * T := le_mul_of_one_le_right log_height_linear_family.le pol_110
    have h2 := h_le_5352 1 (by omega)
    rw [pow_one] at h2
    linarith
  have h_le_6454 : 1 ≤ Y := by linarith
  have h_mem_1528 : 0 < Y := by linarith
  have h_loc_23286 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_le_6189 : 0 ≤ Real.log Y := Real.log_nonneg h_le_6454
  have hKc : (0 : ℝ) ≤ (K : ℝ) * eq_zero_of_forall_lie_eq_zero * (c' + 1) := by positivity
  have h_le_288 : 0 ≤ B' := by rw [hB']; positivity
  have hlo_102 : B' * Real.log x ≤ x := by
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have h_loc_23497 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    have h_loc_5194 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx0.le]; ring
    have hsB : 2 * B' ≤ Real.sqrt x :=
      (Real.le_sqrt (by positivity) hx0.le).mpr (by linarith [show (2 * B') ^ 2 = 4 * B' ^ 2 by ring])
    have hl : Real.log x ≤ 2 * Real.sqrt x := by linarith
    calc B' * Real.log x ≤ B' * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hl h_le_288
      _ = (2 * B') * Real.sqrt x := by ring
      _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_right hsB hs0
      _ = x := hss
  have h_loc_24871 : Real.log Z ≤ K * Real.log x := by
    calc Real.log Z ≤ Real.log (x ^ K) := Real.log_le_log h_diff h_loc_12289
      _ = K * Real.log x := by rw [Real.log_pow]
  have h_loc_3706 : Real.log Y ≤ |B| * Real.log x :=
    le_trans hY (mul_le_mul_of_nonneg_right (le_abs_self B) h_loc_23286)
  have h_loc_14488 : Real.log h ≤ Real.log Y := Real.log_le_log log_height_linear_family h_le_5879
  have hZW : Z ≤ Z ^ eq_zero_of_forall_lie_eq_zero := le_self_pow₀ map_zeta_ratio h_ne_zero_322
  have polynomial_condition_6 : 1 ≤ Z ^ eq_zero_of_forall_lie_eq_zero := le_trans map_zeta_ratio hZW
  have h_ne_zero_699 : 0 < Z ^ eq_zero_of_forall_lie_eq_zero := by linarith
  have hxW : x * Z ^ eq_zero_of_forall_lie_eq_zero ≤ T := by
    calc x * Z ^ eq_zero_of_forall_lie_eq_zero ≤ Z * Z ^ eq_zero_of_forall_lie_eq_zero := mul_le_mul_of_nonneg_right h_loc_21712 h_ne_zero_699.le
      _ = Z ^ (eq_zero_of_forall_lie_eq_zero + 1) := (pow_succ' Z eq_zero_of_forall_lie_eq_zero).symm
      _ ≤ T := hZT _ (by omega)
  have h_le_3628 : x * Z ^ eq_zero_of_forall_lie_eq_zero * Z ^ eq_zero_of_forall_lie_eq_zero ≤ T := by
    calc x * Z ^ eq_zero_of_forall_lie_eq_zero * Z ^ eq_zero_of_forall_lie_eq_zero ≤ Z * Z ^ eq_zero_of_forall_lie_eq_zero * Z ^ eq_zero_of_forall_lie_eq_zero := by gcongr
      _ = Z ^ (2 * eq_zero_of_forall_lie_eq_zero + 1) := by rw [pow_succ', two_mul, pow_add];       ring
      _ ≤ T := hZT _ (by omega)
  have hP : h * x * (Z ^ eq_zero_of_forall_lie_eq_zero) ^ (c' + 1) ≤ Real.exp ((Z ^ eq_zero_of_forall_lie_eq_zero) ^ 5) := by
    have hP0 : 0 < h * x * (Z ^ eq_zero_of_forall_lie_eq_zero) ^ (c' + 1) := by positivity
    rw [← Real.exp_log hP0, Real.exp_le_exp, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h_le_6563 : Z ≤ (Z ^ eq_zero_of_forall_lie_eq_zero) ^ 5 := by
      rw [← pow_mul]; exact le_self_pow₀ map_zeta_ratio (Nat.mul_ne_zero h_ne_zero_322 (by norm_num))
    have h_loc_5869 : ((c' + 1 : ℕ) : ℝ) * ((eq_zero_of_forall_lie_eq_zero : ℝ) * Real.log Z) ≤
        (K : ℝ) * eq_zero_of_forall_lie_eq_zero * (c' + 1) * Real.log x := by
      push_cast
      calc ((c' : ℝ) + 1) * ((eq_zero_of_forall_lie_eq_zero : ℝ) * Real.log Z) = (((c' : ℝ) + 1) * eq_zero_of_forall_lie_eq_zero) * Real.log Z := by
            ring
        _ ≤ (((c' : ℝ) + 1) * eq_zero_of_forall_lie_eq_zero) * (K * Real.log x) :=
            mul_le_mul_of_nonneg_left h_loc_24871 (by positivity)
        _ = (K : ℝ) * eq_zero_of_forall_lie_eq_zero * (c' + 1) * Real.log x := by ring
    have hS : (|B| + 1 + (K : ℝ) * eq_zero_of_forall_lie_eq_zero * (c' + 1)) * Real.log x ≤ B' * Real.log x :=
      mul_le_mul_of_nonneg_right (by rw [hB']; linarith [abs_nonneg B]) h_loc_23286
    push_cast at h_loc_5869 ⊢
    linarith [h_loc_14488, h_loc_3706, h_loc_5869, hS, hlo_102, h_loc_21712, h_le_6563]
  have hceil : (⌈Z⌉₊ : ℝ) ≤ Z + 1 := (Nat.ceil_lt_add_one h_diff.le).le
  have h_le_4024 : Real.log Y ≤ Z / 2 := by
    have : |B| * Real.log x ≤ B' / 2 * Real.log x :=
      mul_le_mul_of_nonneg_right (by rw [hB']; linarith) h_loc_23286
    linarith [h_loc_3706, hlo_102, h_loc_21712]
  have h_le_5687 : Z ^ 2 ≤ Z ^ eq_zero_of_forall_lie_eq_zero := pow_le_pow_right₀ map_zeta_ratio h_loc_6340
  have hV : ((Z ^ eq_zero_of_forall_lie_eq_zero) ^ 5) ^ h_arg_13372 = Z ^ ((eq_zero_of_forall_lie_eq_zero : ℝ) * 5 * h_arg_13372) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul h_diff.le]
    congr 1
    push_cast
    ring
  have h_loc_10608 : (2 : ℝ) ≤ eq_zero_of_forall_lie_eq_zero := by exact_mod_cast h_loc_6340
  have h_le_5317 : Z ^ 2 ≤ ((Z ^ eq_zero_of_forall_lie_eq_zero) ^ 5) ^ h_arg_13372 := by
    rw [hV, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le map_zeta_ratio
    push_cast
    linarith [mul_le_mul h_loc_10608 h_le_3644 zero_le_one (by positivity : (0 : ℝ) ≤ eq_zero_of_forall_lie_eq_zero)]
  have h_le_4322 : Z * ((Z ^ eq_zero_of_forall_lie_eq_zero) ^ 5) ^ h_arg_13372 ≤ Z ^ primitiveElementConstant_1 := by
    rw [hV, ← Real.rpow_natCast Z primitiveElementConstant_1]
    calc Z * Z ^ ((eq_zero_of_forall_lie_eq_zero : ℝ) * 5 * h_arg_13372) = Z ^ ((eq_zero_of_forall_lie_eq_zero : ℝ) * 5 * h_arg_13372 + 1) := by
          rw [Real.rpow_add_one hZne]; ring
      _ ≤ Z ^ (primitiveElementConstant_1 : ℝ) := Real.rpow_le_rpow_of_exponent_le map_zeta_ratio (by linarith)
  have h_le_7817 : 10 * h_arg_13372 ≤ Z := le_trans (le_mul_of_one_le_right (by positivity)
    (le_max_right _ _)) h_mem_1363
  have hcM : 10 * h_arg_13372 * max extension_set_of_finset 1 ≤ (Z ^ eq_zero_of_forall_lie_eq_zero) ^ 4 :=
    le_trans h_mem_1363 (le_trans hZW (le_self_pow₀ polynomial_condition_6 (by norm_num)))
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h_le_967 : 0 < Real.exp 1 * Z := by positivity
  have h_le_205 : ∀ β₁ : ℝ, h * x / (Real.exp 1 * Z) ≤ β₁ → (Z ^ eq_zero_of_forall_lie_eq_zero) ^ c' ≤ β₁ := by
    intro β₁ h_le_1699
    refine le_trans ?_ h_le_1699
    rw [le_div_iff₀ h_le_967]
    calc (Z ^ eq_zero_of_forall_lie_eq_zero) ^ c' * (Real.exp 1 * Z) ≤ (Z ^ eq_zero_of_forall_lie_eq_zero) ^ c' * (Z * Z) := by
          gcongr; linarith
      _ = Z ^ (eq_zero_of_forall_lie_eq_zero * c' + 2) := by rw [← pow_mul, pow_add, sq]
      _ ≤ T := hZT _ (by have := Nat.mul_le_mul_left eq_zero_of_forall_lie_eq_zero (Nat.le_add_right c' 2); omega)
      _ ≤ h := h_loc_14470
      _ ≤ h * x := le_mul_of_one_le_right log_height_linear_family.le hx1
  refine ⟨(hZT _ (by omega)).trans h_loc_14470, by rw [← pow_mul]; exact hZT _ (by omega),
    by rw [← pow_mul]; exact hZT _ (by have := Nat.mul_le_mul_left eq_zero_of_forall_lie_eq_zero (Nat.le_add_right c' 2); omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP, ?_, ?_,
    ?_, fun β₁ h_le_1699 h_loc_2926 => ?_⟩
  · calc (x ^ (a + 12)) ^ (cH + 1) = x ^ ((a + 12) * ((cH + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      _ ≤ x ^ (A : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hA
      _ = x ^ A := Real.rpow_natCast x A
      _ ≤ T := h_le_8661 _ (by omega)
  · exact inv_anti₀ (by positivity) (by
      rw [← pow_mul]; exact (hZT _ (by have := Nat.mul_le_mul_left eq_zero_of_forall_lie_eq_zero (show h_arg_5990 + 8 + 2 ≤ c' + 2 by omega); omega)).trans h_le_2385)
  · exact inv_anti₀ (by positivity) (by
      rw [← pow_mul]; exact (hZT _ (by have := Nat.mul_le_mul_left eq_zero_of_forall_lie_eq_zero (show h_arg_5990 + 8 ≤ c' + 2 by omega); omega)).trans h_le_2385)
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 h_lt_795)
  · calc (⌈Z⌉₊ : ℝ) * Real.log Y ≤ (Z + 1) * (Z / 2) :=
          mul_le_mul hceil h_le_4024 h_le_6189 (by linarith)
      _ ≤ Z ^ 2 := by linarith [mul_nonneg h_diff.le (sub_nonneg.mpr map_zeta_ratio)]
      _ ≤ Z ^ eq_zero_of_forall_lie_eq_zero := h_le_5687
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_le_3732 hx1) polynomial_condition_6
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ c') (h_le_5352 c' h_lt_795)
    calc h * x * Z ^ eq_zero_of_forall_lie_eq_zero = h * (x * Z ^ eq_zero_of_forall_lie_eq_zero) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left hxW log_height_linear_family.le
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ c') (h_loc_8054 c' h_lt_795)
    calc h * x * Z ^ eq_zero_of_forall_lie_eq_zero * Z ^ eq_zero_of_forall_lie_eq_zero = h * (x * Z ^ eq_zero_of_forall_lie_eq_zero * Z ^ eq_zero_of_forall_lie_eq_zero) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left h_le_3628 log_height_linear_family.le
  · linarith
  · calc Z ^ 2 * Real.exp (((Z ^ eq_zero_of_forall_lie_eq_zero) ^ 5) ^ h_arg_13372 * h_arg_13372)
        ≤ Real.exp (Z ^ 2) * Real.exp (((Z ^ eq_zero_of_forall_lie_eq_zero) ^ 5) ^ h_arg_13372 * h_arg_13372) := by
          gcongr; linarith [Real.add_one_le_exp (Z ^ 2)]
      _ = Real.exp (Z ^ 2 + ((Z ^ eq_zero_of_forall_lie_eq_zero) ^ 5) ^ h_arg_13372 * h_arg_13372) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Z ^ primitiveElementConstant_1) := by
          rw [Real.exp_le_exp]
          have hV0 : 0 ≤ ((Z ^ eq_zero_of_forall_lie_eq_zero) ^ 5) ^ h_arg_13372 := by positivity
          linarith [mul_nonneg (show 0 ≤ Z - h_arg_13372 - 1 by linarith) hV0, h_le_4322, h_le_5317]
  · have hp0 : 0 < (Z ^ eq_zero_of_forall_lie_eq_zero) ^ h_arg_5990 := by positivity
    have h_ne_zero_401 : 0 < (Z ^ eq_zero_of_forall_lie_eq_zero) ^ 4 := by positivity
    calc h_arg_13372 * max extension_set_of_finset 1 * (Z ^ eq_zero_of_forall_lie_eq_zero) ^ 2 * (10 * (((Z ^ eq_zero_of_forall_lie_eq_zero) ^ (h_arg_5990 + 8))⁻¹ * (Z ^ eq_zero_of_forall_lie_eq_zero) ^ 2))
        = (10 * h_arg_13372 * max extension_set_of_finset 1) / (Z ^ eq_zero_of_forall_lie_eq_zero) ^ 4 * ((Z ^ eq_zero_of_forall_lie_eq_zero) ^ h_arg_5990)⁻¹ := by
          rw [pow_add]; field_simp
      _ ≤ 1 * ((Z ^ eq_zero_of_forall_lie_eq_zero) ^ h_arg_5990)⁻¹ := by
          gcongr; exact (div_le_one h_ne_zero_401).mpr  hcM
      _ = ((Z ^ eq_zero_of_forall_lie_eq_zero) ^ h_arg_5990)⁻¹ := one_mul _
  · have h_ne_zero_1056 : 0 < h * x / (Real.exp 1 * Z) := by positivity
    have h_lt_1188 : 0 < β₁ := lt_of_lt_of_le h_ne_zero_1056 h_le_1699
    have h_loc_467 : β₁ * Z ^ eq_zero_of_forall_lie_eq_zero ≤ h * T := by
      calc β₁ * Z ^ eq_zero_of_forall_lie_eq_zero ≤ h * x * Z ^ eq_zero_of_forall_lie_eq_zero := by gcongr
        _ = h * (x * Z ^ eq_zero_of_forall_lie_eq_zero) := by ring
        _ ≤ h * T := mul_le_mul_of_nonneg_left           hxW     log_height_linear_family.le
    refine ⟨h_le_205 β₁ h_le_1699, le_trans (pow_le_pow_right₀ polynomial_condition_6 h_le_7125) (h_le_205 β₁ h_le_1699),
      le_trans (pow_le_pow_left₀ (by positivity) h_loc_467 _) (h_le_5352 _ (by omega)),
      le_trans (pow_le_pow_left₀ (by positivity) h_loc_467 _) (h_loc_8054 _ (by omega)), ?_, ?_⟩
    · have hxh : x ≤ h * x := le_mul_of_one_le_left    hx0.le h_le_3732
      have h1 : 1 ≤ h * x / Real.exp 1 := (one_le_div  he0).mpr (by linarith)
      calc (1 : ℝ) ≤ h * x / Real.exp 1 := h1
        _ = h * x / (Real.exp 1 * Z) * Z := by
            rw [div_mul_eq_mul_div, mul_div_mul_right  _ _ hZne]
        _ ≤ β₁ * Z := by gcongr
    · calc β₁ * Z ≤ h * x * Z := by gcongr
        _ ≤ h * x * (Z ^ eq_zero_of_forall_lie_eq_zero) ^ (c' + 1) := by
            gcongr
            rw [← pow_mul]
            exact le_self_pow₀ map_zeta_ratio (Nat.mul_ne_zero h_ne_zero_322 (by omega))
        _ ≤ _ := hP

end ExtendedRiemannHypothesis_1.GaloisIntegers
