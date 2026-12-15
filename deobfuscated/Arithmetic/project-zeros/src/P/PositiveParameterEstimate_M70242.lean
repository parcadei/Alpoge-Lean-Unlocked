module
public import P.BoundedParameterSetFinsetSumCharacter_M02642
public import P.BinEntropyLeThreeSqrt_M59847

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_condition_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

variable {κ m N : ℕ} {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)}

theorem positive_parameter_estimate {c : ℕ} (hc : 10 ≤ c) {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (hE : RationalMatrixAlgebraConditions c sc g) {κ m : ℕ} (hκ : 1 ≤ κ)
    (h_le_3811 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 2000 : ℝ)) :
    (m : ℝ) / (g.β * sc.T) ^ c ≤ 1 / 4 ∧ 1 ≤ (g.β * sc.T) ^ c ∧
    (m : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * ((m : ℝ) / (g.β * sc.T) ^ c)
      + 2 * sc.τ) sc.T))) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  set T := sc.T with h_arg_14208
  have h_loc_22210 : (100 : ℝ) ≤ T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  obtain ⟨⟨he, -⟩, -, -, h_loc_22088, -⟩ := hE.log_terms_le_fractional_powers
  have hme_102 : (1 : ℝ) ≤ T ^ c := one_le_pow₀ pol_110
  have h_le_1699 : (1 : ℝ) ≤ g.β := hme_102.trans h_loc_22088
  have h_mem_2083 : T ≤ g.β * T := by nlinarith
  set ρ : ℝ := (g.β * T) ^ c with h_loc_19799
  have h_ne_zero_1243 : T ^ 10 ≤ ρ := by
    calc T ^ 10 ≤ T ^ c := pow_le_pow_right₀ pol_110 hc
      _ ≤ ρ := pow_le_pow_left₀ adj_101.le h_mem_2083 c
  have h_le_5827 : 1 ≤ ρ := le_trans (one_le_pow₀ pol_110) h_ne_zero_1243
  have h_lt_505 : 0 < ρ := by linarith
  have hrp : T ^ (1 / 2000 : ℝ) ≤ T := by
    calc T ^ (1 / 2000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = T := Real.rpow_one T
  have hm1 : (m : ℝ) + 1 ≤ T ^ (1 / 2000 : ℝ) := by
    have : (m : ℝ) + 1 ≤ (κ : ℝ) * (m + 1) := by
      have : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
      nlinarith
    linarith
  have h_le_4108 : (m : ℝ) ≤ T := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_le_889 : (m : ℝ) / ρ ≤ (T ^ 9)⁻¹ := by
    rw [div_le_iff₀ h_lt_505]
    calc (m : ℝ) ≤ T := h_le_4108
      _ = (T ^ 9)⁻¹ * T ^ 10 := by
        rw [show T ^ 10 = T ^ 9 * T by ring, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 9 adj_101.ne'), one_mul]
      _ ≤ (T ^ 9)⁻¹ * ρ := by gcongr
  have h_le_3944 : (T ^ 9)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ T ^ 9 := le_trans (by linarith) (le_self_pow₀ pol_110 (by norm_num))
    simpa using this
  refine ⟨h_le_889.trans h_le_3944, h_le_5827, ?_⟩
  set t : ℝ := 2 * ((m : ℝ) / ρ) + 2 * sc.τ with h_arg_10601
  have h_le_4907 : 0 < sc.τ := sc.tau_pos
  have he0 : 0 < sc.e := sc.ramification_index_pos
  have h_loc_6344 : sc.e ≤ 1 / T := sc.linear_count_le_log_cube
  have h_le_1767 : sc.τ ≤ (T ^ 8)⁻¹ := by
    have h1 : sc.τ ≤ (sc.e / T) ^ 4 := sc.tau_eq_1
    have h2 : sc.e / T ≤ (T ^ 2)⁻¹ := by
      rw [div_le_iff₀ adj_101]
      calc sc.e ≤ 1 / T := h_loc_6344
        _ = (T ^ 2)⁻¹ * T := by field_simp
    calc sc.τ ≤ (sc.e / T) ^ 4 := h1
      _ ≤ ((T ^ 2)⁻¹) ^ 4 := by gcongr
      _ = (T ^ 8)⁻¹ := by rw [inv_pow, ← pow_mul]
  have h_le_4412 : (T ^ 9)⁻¹ ≤ (T ^ 8)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ pol_110 (by norm_num)
  have exc_101 : 0 ≤ t := by positivity
  have ht : t ≤ 4 * (T ^ 8)⁻¹ := by
    have : (m : ℝ) / ρ ≤ (T ^ 8)⁻¹ := h_le_889.trans h_le_4412
    linarith
  have h_le_1537 : 4 * (T ^ 8)⁻¹ ≤ 1 / 2 := by
    have : (8 : ℝ) ≤ T ^ 8 := le_trans (by linarith) (le_self_pow₀ pol_110 (by norm_num))
    have h_loc_9582 : (T ^ 8)⁻¹ ≤ 1 / 8 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; simpa using this
    linarith
  have hsq : √t ≤ 2 * (T ^ 4)⁻¹ := by
    rw [Real.sqrt_le_left (by positivity)]
    calc t ≤ 4 * (T ^ 8)⁻¹ := ht
      _ = (2 * (T ^ 4)⁻¹) ^ 2 := by rw [mul_pow, inv_pow, ← pow_mul]; norm_num
  have h_loc_10850 : Real.binEntropy t ≤ 6 * (T ^ 4)⁻¹ := by
    have := bin_entropy_le_three_sqrt exc_101 (ht.trans h_le_1537)
    linarith
  have htT : t * T ≤ 4 * (T ^ 4)⁻¹ := by
    calc t * T ≤ 4 * (T ^ 8)⁻¹ * T := by gcongr
      _ = 4 * (T ^ 4)⁻¹ * (T ^ 3)⁻¹ := by
        rw [show T ^ 8 = T ^ 4 * T ^ 3 * T by ring]
        field_simp
      _ ≤ 4 * (T ^ 4)⁻¹ * 1 := by
        gcongr
        exact inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
      _ = 4 * (T ^ 4)⁻¹ := by ring
  have h_loc_11946 : exists_uniform_approximation_exponent t T ≤ 4 * (T ^ 2)⁻¹ := by
    unfold exists_uniform_approximation_exponent
    rw [Real.sqrt_le_left (by positivity)]
    calc Real.binEntropy t + t * T ≤ 10 * (T ^ 4)⁻¹ := by linarith
      _ ≤ (4 * (T ^ 2)⁻¹) ^ 2 := by
        rw [mul_pow, inv_pow, ← pow_mul]
        have : (0 : ℝ) ≤ (T ^ 4)⁻¹ := inv_nonneg.2 (pow_nonneg adj_101.le 4)
        norm_num
        linarith
  have h_loc_12663 : sc.e ≤ (T ^ 2)⁻¹ := by
    calc sc.e ≤ (T ^ c)⁻¹ := he
      _ ≤ (T ^ 2)⁻¹ := by
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_right₀ pol_110 (by omega)
  have h_loc_5629 : 50 * sc.e + (20 * sc.e + 20 * exists_uniform_approximation_exponent t T) ≤ 150 * (T ^ 2)⁻¹ := by linarith
  have h_loc_18314 : (m : ℝ) * ((κ * (m + 1) : ℕ) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
    push_cast
    have h2 : T ^ (1 / 1000 : ℝ) = T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) := by
      rw [← Real.rpow_add adj_101]; norm_num
    rw [h2]
    have h_le_4818 : (m : ℝ) ≤ T ^ (1 / 2000 : ℝ) := by linarith
    exact mul_le_mul h_le_4818 h_le_3811 (by positivity) (by positivity)
  have hfin : T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [← h_arg_14208]
    have hA : T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have hB : T ^ ((1 / 3 : ℝ) ^ 5) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have h_loc_2946 : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
      rw [← Real.rpow_add adj_101]; norm_num
    have hneg : T ^ (-((1 / 3 : ℝ) ^ 5)) = (T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ := Real.rpow_neg adj_101.le _
    rw [hneg]
    have hpos : 0 < T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_pos_of_pos adj_101 _
    have hX : 0 < T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) :=
      mul_pos (Real.rpow_pos_of_pos adj_101 _) (mul_pos (by norm_num) (inv_pos.2 (pow_pos adj_101 2)))
    have h_loc_1603 : (150 : ℝ) ≤ T :=
      le_trans (by norm_num : (150 : ℝ) ≤ 10 ^ 3)
        ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 3 ≤ 5000)).trans hE.exists_small_power_specialization.1)
    rw [show (T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ = 1 / T ^ ((1 / 3 : ℝ) ^ 5) from (one_div _).symm, le_div_iff₀ hpos]
    have hc0 : (0 : ℝ) ≤ 150 * (T ^ 2)⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.2 (sq_nonneg T))
    calc T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) * T ^ ((1 / 3 : ℝ) ^ 5)
        ≤ T ^ (1 / 2 : ℝ) * (150 * (T ^ 2)⁻¹) * T ^ (1 / 2 : ℝ) := by gcongr
      _ = 150 * (T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ)) * (T ^ 2)⁻¹ := by ring
      _ = 150 / T := by rw [h_loc_2946]; field_simp
      _ ≤ 1 := by rw [div_le_one adj_101]; exact h_loc_1603
  calc (m : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * exists_uniform_approximation_exponent t T)))
      = ((m : ℝ) * ((κ * (m + 1) : ℕ) : ℝ)) * (50 * sc.e + (20 * sc.e + 20 * exists_uniform_approximation_exponent t T)) := by ring
    _ ≤ T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) := by
      have eq_zero_of_rat_mul_integral : 0 ≤ exists_uniform_approximation_exponent t T := Real.sqrt_nonneg _
      apply mul_le_mul h_loc_18314 h_loc_5629 (by linarith) (Real.rpow_nonneg adj_101.le _)
    _ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := hfin

section ObservableFiltrationHypotheses

variable {σ : Type} [Fintype σ]

omit [Fintype σ] in
private theorem abs_lift_coefficient_le {m : ℕ} (a : ℤ) (ha : |a| ≤ 2) (Z : Fin (m + 1) → ℤ) (R : ℤ)
    (int_109 : ∀ j, |Z j| ≤ R) (l : Fin (m + 1)) : |exists_unique_power_series_lift a Z l| ≤ (m + 1) * 4 ^ m * R := by
  have hlo_118 : 0 ≤ R := (abs_nonneg _).trans (int_109 0)
  have h_loc_5629 : ∀ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| ≤ 4 ^ m * R := by
    intro j
    have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.1 j.2
    have hc : (((j : ℕ).choose l : ℕ) : ℤ) ≤ 2 ^ m := by
      have := (Nat.choose_le_two_pow (j : ℕ) l).trans (Nat.pow_le_pow_right (by norm_num) hj)
      exact_mod_cast this
    have hp : |a| ^ ((j : ℕ) - l) ≤ 2 ^ m := by
      calc |a| ^ ((j : ℕ) - l) ≤ 2 ^ ((j : ℕ) - l) := pow_le_pow_left₀ (abs_nonneg a) ha _
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    calc (((j : ℕ).choose l : ℕ) : ℤ) * |a| ^ ((j : ℕ) - l) * |Z j| ≤ 2 ^ m * 2 ^ m * R := by
          apply mul_le_mul (mul_le_mul hc hp (by positivity) (by positivity)) (int_109 j) (abs_nonneg _)
            (by positivity)
      _ = 4 ^ m * R := by rw [← mul_pow]; norm_num
  have hsum : exists_unique_power_series_lift a Z l = ∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j := by
    simp [exists_unique_power_series_lift, scalar_step_matrix, Matrix.mulVec, dotProduct]
  rw [hsum]
  calc |∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j|
      ≤ ∑ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (m + 1), 4 ^ m * R := Finset.sum_le_sum fun j _ => h_loc_5629 j
    _ = (m + 1) * 4 ^ m * R := by simp [Finset.sum_const, Finset.card_univ]; ring

theorem domain_weight_estimate {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) [NeZero N] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) {valuation_range : ℝ}
    (hR1 : 1 ≤ valuation_range) (h_loc_7091 : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range)
    (h_le_3811 : (κ : ℝ) * (m + 1) * (1 + Real.log valuation_range) ≤ sc.T ^ (1 / 2000 : ℝ))
    (v : marked_geometric_fiber) (wed_100 : v = some (-1) ∨ v = some (-2) ∨ v = none) (i' : ℕ) :
    ((Finset.univ.image fun x : EquivariantDomainMap 𝓔 N => restrict_initial_coordinates v i' (domain_weight_vector 𝓔 N x)).card : ℝ) ≤ Real.exp sc.T := by
  classical
  set R : ℕ := ⌈valuation_range⌉₊ with h_loc_18331
  set B : ℕ := (m + 1) * 4 ^ m * R with h_arg_4920
  have int_109 : ∀ x α, |domain_weight_vector 𝓔 N x α| ≤ (R : ℤ) := by
    intro x α
    have h1 := h_loc_7091 x α
    have h2 : valuation_range ≤ (R : ℝ) := Nat.le_ceil _
    have : ((|domain_weight_vector 𝓔 N x α| : ℤ) : ℝ) ≤ ((R : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h_loc_576 : ∀ x p, |restrict_initial_coordinates v i' (domain_weight_vector 𝓔 N x) p| ≤ (B : ℤ) := by
    intro x p
    have hlo_118 : (0 : ℤ) ≤ R := by positivity
    have hB1 : (R : ℤ) ≤ B := by
      have : (1 : ℤ) ≤ (m + 1) * 4 ^ m := by
        have : (1 : ℤ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
        nlinarith
      push_cast [h_arg_4920]
      nlinarith
    rcases wed_100 with rfl | rfl | rfl
    · simp only [restrict_initial_coordinates, fiber_transform]
      have := abs_lift_coefficient_le (m := m) (-1) (by norm_num) (fun l => domain_weight_vector 𝓔 N x (p.1, l)) R
        (fun j => int_109 x _) p.2
      push_cast [h_arg_4920]; exact this
    · simp only [restrict_initial_coordinates, fiber_transform]
      have := abs_lift_coefficient_le (m := m) (-2) (by norm_num) (fun l => domain_weight_vector 𝓔 N x (p.1, l)) R
        (fun j => int_109 x _) p.2
      push_cast [h_arg_4920]; exact this
    · simp only [restrict_initial_coordinates, fiber_transform, Function.comp]
      exact (int_109 x _).trans hB1
  set auxiliary_matrix_minor := Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i'}
  have hsub : (Finset.univ.image fun x : EquivariantDomainMap 𝓔 N => restrict_initial_coordinates v i' (domain_weight_vector 𝓔 N x)) ⊆
      Fintype.piFinset fun _ : auxiliary_matrix_minor => Finset.Icc (-(B : ℤ)) B := by
    intro f hf
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hf
    rw [Fintype.mem_piFinset]
    intro p
    exact Finset.mem_Icc.2 (abs_le.1 (h_loc_576 x p))
  have h_le_5569 : Fintype.card auxiliary_matrix_minor ≤ κ * (m + 1) := by
    simp only [auxiliary_matrix_minor, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans (by simp))
  have hcard : (Finset.univ.image fun x : EquivariantDomainMap 𝓔 N => restrict_initial_coordinates v i' (domain_weight_vector 𝓔 N x)).card ≤
      (2 * B + 1) ^ Fintype.card auxiliary_matrix_minor := by
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
    congr 1
    omega
  set T := sc.T with h_arg_14208
  have h_loc_22210 : (100 : ℝ) ≤ T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < T := by linarith
  have hle_124 : 0 ≤ Real.log valuation_range := Real.log_nonneg hR1
  have hy0 : (0 : ℝ) < 2 * B + 1 := by positivity
  have h_loc_14013 : (R : ℝ) ≤ 2 * valuation_range := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ valuation_range)
    linarith
  have h_loc_20691 : (1 : ℝ) ≤ R := by
    have : (1 : ℕ) ≤ R := Nat.one_le_iff_ne_zero.2 (by
      intro h0; have := Nat.le_ceil valuation_range; rw [← h_loc_18331, h0] at this; push_cast at this; linarith)
    exact_mod_cast this
  have h_loc_7344 : Real.log (2 * B + 1) ≤ 5 * (m + 1) * (1 + Real.log valuation_range) := by
    have hy : (2 * (B : ℝ) + 1) ≤ 6 * ((m + 1) * (4 ^ m * valuation_range)) := by
      have hB : (B : ℝ) = (m + 1) * 4 ^ m * R := by push_cast [h_arg_4920]; ring
      have h4 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
      have hm1 : (1 : ℝ) ≤ m + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
      rw [hB]
      have height_bound_prod : (1 : ℝ) ≤ (m + 1) * 4 ^ m := by nlinarith
      nlinarith
    have hpos : (0 : ℝ) < (m + 1) * (4 ^ m * valuation_range) := by positivity
    have abv_100 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    have hm : Real.log (m + 1) ≤ m := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m + 1); linarith
    have h4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc Real.log (2 * B + 1) ≤ Real.log (6 * ((m + 1) * (4 ^ m * valuation_range))) :=
          Real.log_le_log hy0 hy
      _ = Real.log 6 + (Real.log (m + 1) + (m * Real.log 4 + Real.log valuation_range)) := by
          rw [Real.log_mul (by norm_num) hpos.ne', Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow]
      _ ≤ 5 + (m + (3 * m + Real.log valuation_range)) := by nlinarith
      _ ≤ 5 * (m + 1) * (1 + Real.log valuation_range) := by nlinarith
  have hn : (Fintype.card auxiliary_matrix_minor : ℝ) ≤ κ * (m + 1) := by exact_mod_cast h_le_5569
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((2 * B + 1 : ℕ) : ℝ) ^ Fintype.card auxiliary_matrix_minor = Real.exp (Fintype.card auxiliary_matrix_minor * Real.log (2 * B + 1)) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]; push_cast; ring
  calc ((Finset.univ.image fun x : EquivariantDomainMap 𝓔 N => restrict_initial_coordinates v i' (domain_weight_vector 𝓔 N x)).card : ℝ)
      ≤ ((2 * B + 1 : ℕ) : ℝ) ^ Fintype.card auxiliary_matrix_minor := by exact_mod_cast hcard
    _ = Real.exp (Fintype.card auxiliary_matrix_minor * Real.log (2 * B + 1)) := parabolic_lie_automorphism_exp_of_nilpotent_ad
    _ ≤ Real.exp T := by
      apply Real.exp_le_exp.2
      have h_le_5643 : 0 ≤ Real.log (2 * B + 1) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ B from Nat.cast_nonneg B])
      rcases Nat.eq_zero_or_pos κ with h_loc_8506 | h_loc_8506
      · have : Fintype.card auxiliary_matrix_minor = 0 := Nat.eq_zero_of_le_zero (by simpa [h_loc_8506] using h_le_5569)
        rw [this]; simp; linarith
      · have h_le_1469 : (1 : ℝ) ≤ κ := by exact_mod_cast h_loc_8506
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have h_loc_24386 : (0 : ℝ) ≤ κ * (m + 1) * (1 + Real.log valuation_range) := by positivity
        have hm1 : (m : ℝ) + 1 ≤ T ^ (1   / 2000 : ℝ) := by
          have h1 : (m : ℝ) + 1 ≤ κ *     (m + 1) * (1 + Real.log valuation_range) := by
            have h2 : (m : ℝ) + 1 ≤ κ     * (m + 1) := by nlinarith
            have h3 : (κ : ℝ) * (m + 1)   ≤ κ * (m + 1) * (1 + Real.log valuation_range) := by
              have : (0 : ℝ) ≤ κ * (m     + 1) := by positivity
              nlinarith
            linarith
          linarith
        have h_loc_2946 : T ^ (1 / 2 : ℝ) *  T ^ (1 / 2 : ℝ) = T := by
          rw [← Real.rpow_add adj_101]; norm_num
        have h_lt_1010 : T ^ (1 / 4 : ℝ)    * T ^ (1 / 4 : ℝ) = T ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add adj_101]; norm_num
        have hA : T ^ (1 / 2000 : ℝ) ≤    T ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h5 : (5 : ℝ) ≤ T ^ (1 / 2    : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) adj_101.le]; linarith
        have hp0 : 0 ≤ T ^ (1 / 2000 :    ℝ) := Real.rpow_nonneg adj_101.le _
        have tan_101 : 0 ≤ T ^ (1 / 4 : ℝ) := Real.rpow_nonneg adj_101.le _
        have log_height_linear_family : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg adj_101.le _
        have height_bound_prod : ((m : ℝ) + 1) * (κ * (m + 1) * (1 + Real.log valuation_range)) ≤
            T ^ (1 / 2000 : ℝ) * T ^ (1   / 2000 : ℝ) := mul_le_mul hm1 h_le_3811 h_loc_24386 hp0
        have h_loc_21127 : T ^ (1 / 2000 :    ℝ) * T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) :=
          mul_le_mul hA hA hp0 tan_101
        calc (Fintype.card auxiliary_matrix_minor : ℝ) * Real.log (2 * B + 1)
            ≤ (κ * (m + 1)) * (5 * (m     + 1) * (1 + Real.log valuation_range)) :=
              mul_le_mul hn h_loc_7344 h_le_5643 (by positivity)
          _ = 5 * (((m : ℝ) + 1) * (κ     * (m + 1) * (1 + Real.log valuation_range))) := by ring
          _ ≤ 5 * T ^ (1 / 2 : ℝ) := by   rw [← h_lt_1010]; linarith
          _ ≤ T ^ (1 / 2 : ℝ) * T ^ (1    / 2 : ℝ) := mul_le_mul_of_nonneg_right h5 log_height_linear_family
          _ = T := h_loc_2946

end ObservableFiltrationHypotheses

end ExtendedRiemannHypothesis_1.prime_power_residue_condition_1
