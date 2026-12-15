module
public import P.ExistsNonnegUniformBound_M14122
public import P.EventuallyLogCubeBound_M01764
public import P.ResidueConditionMono_M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.FiniteEntropy_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

set_option maxHeartbeats 800000 in
theorem eventual_bound_unit_parameter : ∀ (c₂ : ℝ) (cG cS : ℕ), finite_measure_growth_condition 1 c₂ cG →
    ∀ (ϑ A a₄ is_admissible_complex_vector : ℝ) (K differential_coefficient_eval : ℕ), 0 < ϑ → 6 ≤ K → A + 1 ≤ K → 3 * K ≤ a₄ →
    1000 * (⌈a₄⌉₊ + cG + cS + 3 * K + 20) ≤ differential_coefficient_eval →
    ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, 0 < η → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h : ℝ), sc.n = n → x ^ differential_coefficient_eval ≤ sc.T → 0 < Real.log sc.Y →
      Real.log sc.T ≤ Real.log sc.Y → Real.log sc.Y ≤ B * Real.log x → ultrascale_measure_condition w sc h η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ G' : ℕ) (phase_pair_condition : ℝ), r ≤ n → 1 ≤ N → 1 ≤ M' → NumberFieldApproximationData η g → (∀ t k, g t k ≤ r) →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ →
      ((e₀ + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 → K * max c₂ 0 / Real.log 2 * Real.log x ≤ G' →
      (r + 1) * Real.log 5 + ((cG + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      phase_pair_condition ≤ is_admissible_complex_vector * n ^ 3 →
      RationalMatrixAlgebraConditions cG (x ^ K) sc h η (Fintype.card (Fin N × Fin M') * (r + 1)) →
      ultrascale_encoding w sc h η r (Λ := Fin N × Fin M') (fun α => g α.1) (fun s => e₀ + (G' + 1) * s) phase_pair_condition n
        (sc.T ^ (-(3 / 5 : ℝ))) (x ^ (-(K * c₂))) →
      ∃ (adjoin_complex_parameters : ℕ) (E ρ o ε : ℝ), (q : ℝ) * sc.T ^ 10 ≤ 2 ^ adjoin_complex_parameters ∧ (2 : ℝ) ^ adjoin_complex_parameters ≤ 2 * q * sc.T ^ 10 ∧
        0 ≤ E ∧ E ≤ max phase_pair_condition 0 + 1 ∧ E ≤ x ^ 6 ∧ 0 ≤ ρ ∧ ρ ≤ x ^ a₄ ∧ 0 ≤ o ∧ o ≤ sc.T ^ (-(1 / 2 : ℝ)) ∧
        0 ≤ ε ∧ ε ≤ x ^ (-(A + 1)) ∧
        Nonempty (ultrascale_encoding w sc h η r (Λ := Fin N × Fin M') (fun α => g α.1) (level_sequence e₀ adjoin_complex_parameters) E ρ o ε) := by
  intro c₂ cG cS hG ϑ A a₄ is_admissible_complex_vector K differential_coefficient_eval theta_pos_1 h_le_2566 hAK h_loc_8915 h_loc_16318 B
  obtain ⟨x₁, hx₁⟩ := eventually_log_cube_bound
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop theta_pos_1).eventually_ge_atTop ((cG : ℝ) + cS + 2))
  refine ⟨max (max x₁ x₂) (max (10 ^ 9) (max (|is_admissible_complex_vector| + 1) (10 * |B| + 1))), ?_⟩
  intro x hx η hη n hn1 hn2 w sc h hsn hT h_mem_1528 hTY h_loc_22259 hSup q _ rat_norm_inv_two_le_one hq3 r N M' g e₀ G' phase_pair_condition hr hN hM' h_loc_17340 hg
    hNM orbit_height hG' he₀ hlo_107 h_le_4956 S
  obtain ⟨⟨h_loc_17242, hx₂'⟩, hxb, hxK, hxB⟩ :
      (x₁ ≤ x ∧ x₂ ≤ x) ∧ (10 : ℝ) ^ 9 ≤ x ∧ |is_admissible_complex_vector| + 1 ≤ x ∧ 10 * |B| + 1 ≤ x := by
    simpa only [max_le_iff] using hx
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hxb]
  have hx0 : (0 : ℝ) < x := by linarith only [hx1]
  have h_le_2021 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_le_2154 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith only [])
  have h_loc_11477 : (1000 : ℝ) * ((⌈a₄⌉₊ : ℝ) + cG + cS + 3 * K + 20) ≤ differential_coefficient_eval := by exact_mod_cast h_loc_16318
  have h_le_1614 : a₄ ≤ (⌈a₄⌉₊ : ℝ) := Nat.le_ceil a₄
  have h_loc_20389 : (0 : ℝ) ≤ cG := Nat.cast_nonneg _
  have h_ne_zero_896 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have h_loc_11760 : (20000 : ℝ) ≤ differential_coefficient_eval := by
    linarith only [h_loc_11477, (Nat.cast_nonneg ⌈a₄⌉₊ : (0 : ℝ) ≤ ⌈a₄⌉₊), h_loc_20389, h_ne_zero_896, hK0]
  have h_ne_zero_74 : differential_coefficient_eval ≠ 0 := by omega
  have h_loc_8028 : x ≤ sc.T := (le_self_pow₀ hx1 h_ne_zero_74).trans hT
  have adj_101 : 0 < sc.T := by linarith only [h_loc_8028, hx0]
  have pol_110 : 1 ≤ sc.T := by linarith only [h_loc_8028, hx1]
  have h_ne_zero_849 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_le_1000 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have h_mem_945 : Real.log 5 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith only [h_loc_8028, hxb])
  have exc_100 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h_loc_11107 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h_lt_612 : 0 < Real.log 2 := by linarith only [exc_100]
  have h_loc_17789 : Real.log sc.T ≤ |B| * x := by
    have h1 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) h_le_2021
    have h2 : |B| * Real.log x ≤ |B| * x := mul_le_mul_of_nonneg_left h_le_2154 (abs_nonneg B)
    linarith only [h1, h2, h_loc_22259, hTY]
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show (0.95 : ℝ) ≤ 1 by norm_num))
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
  have hrx : (r : ℝ) ≤ x := hrn.trans hnx
  have h_loc_7634 : (cG : ℝ) + cS + 2 ≤ n := (hx₂ x hx₂').trans hn1
  have h_mem_894 : ∀ p y : ℝ, 0 ≤ y → p ≤ (differential_coefficient_eval : ℝ) * y → x ^ p ≤ sc.T ^ y := by
    intro p y hy hp
    calc x ^ p ≤ x ^ ((differential_coefficient_eval : ℝ) * y) := Real.rpow_le_rpow_of_exponent_le hx1 hp
      _ = (x ^ (differential_coefficient_eval : ℝ)) ^ y := Real.rpow_mul hx0.le _ _
      _ = (x ^ differential_coefficient_eval) ^ y := by rw [Real.rpow_natCast]
      _ ≤ sc.T ^ y := Real.rpow_le_rpow (pow_nonneg hx0.le _) hT hy
  have h_loc_13634 : ∀ (k : ℕ) (y : ℝ), 0 ≤ y → (k : ℝ) ≤ (differential_coefficient_eval : ℝ) * y → x ^ k ≤ sc.T ^ y := by
    intro k y hy hk
    rw [← Real.rpow_natCast]
    exact h_mem_894 _ _ hy hk
  have h_loc_15220 : ∀ y : ℝ, 0 ≤ y → 1 ≤ (differential_coefficient_eval : ℝ) * y → x ≤ sc.T ^ y := by
    intro y hy hk
    simpa using h_loc_13634 1 y hy (by simpa using hk)
  have h_le_715 : x ≤ x ^ K := le_self_pow₀ hx1 (by omega)
  have h_le_4006 : x ^ 6 ≤ x ^ K := pow_le_pow_right₀ hx1 h_le_2566
  have h_loc_2836 : 0 < x ^ K := pow_pos hx0 K
  have hΘ : (10 : ℝ) ^ 9 ≤ x ^ K := hxb.trans h_le_715
  have hx3 : x ≤ x ^ 3 := le_self_pow₀ hx1 (by norm_num)
  have h_loc_8623 : 0 ≤ x ^ 3 := pow_nonneg hx0.le 3
  have hxx : (10 * |B| + 1) * x ≤ x * x := mul_le_mul_of_nonneg_right hxB hx0.le
  have h_le_3109 : x * x ≤ x ^ 3 := by
    calc x * x = x * x * 1 := by ring
      _ ≤ x * x * x := mul_le_mul_of_nonneg_left hx1 (mul_self_nonneg x)
      _ = x ^ 3 := by ring
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have tan_101 : (0 : ℝ) < q := by linarith only [tangent_size_one_of_height_axioms]
  have h_ne_zero_1243 : (0 : ℝ) < sc.T ^ 10 := pow_pos adj_101 10
  have h_loc_3705 : (1 : ℝ) ≤ q * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le tangent_size_one_of_height_axioms (one_le_pow₀ pol_110)
  obtain ⟨adjoin_complex_parameters, h_arg_3230, h_arg_9074⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ 2 * (q * sc.T ^ 10) by linarith only [h_loc_3705])
    (show (1 : ℝ) < 2 by norm_num)
  have h_loc_1053 : (q : ℝ) * sc.T ^ 10 ≤ 2 ^ adjoin_complex_parameters := by rw [pow_succ (2 : ℝ) adjoin_complex_parameters] at h_arg_9074; linarith only [h_arg_9074]
  have h_loc_6809 : (2 : ℝ) ^ adjoin_complex_parameters ≤ 2 * q * sc.T ^ 10 := by rw [mul_assoc]; exact h_arg_3230
  have h_loc_9529 : Real.log ((2 : ℝ) ^ adjoin_complex_parameters) = adjoin_complex_parameters * Real.log 2 := Real.log_pow _ _
  have h_loc_14878 : (adjoin_complex_parameters : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log q + 10 * Real.log sc.T := by
    have h1 := Real.log_le_log (pow_pos two_pos adjoin_complex_parameters) h_loc_6809
    rw [h_loc_9529, Real.log_mul (mul_pos two_pos tan_101).ne' h_ne_zero_1243.ne', Real.log_mul two_ne_zero tan_101.ne',
      Real.log_pow] at h1
    push_cast at h1
    linarith only [h1]
  have h_le_5418 : Real.log q + 10 * Real.log sc.T ≤ (adjoin_complex_parameters : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log (by linarith only [h_loc_3705]) h_loc_1053
    rw [h_loc_9529, Real.log_mul tan_101.ne' h_ne_zero_1243.ne', Real.log_pow] at h1
    push_cast at h1
    linarith only [h1]
  have h_loc_14879 : (adjoin_complex_parameters : ℝ) * Real.log 2 ≤ 2 * x ^ 3 := by
    linarith only [h_loc_14878, hq3, h_loc_17789, hxx, h_le_3109, h_loc_11107, hx1]
  have h_loc_13003 : (adjoin_complex_parameters : ℝ) ≤ 3 * x ^ 3 := by
    have := mul_le_mul_of_nonneg_left exc_100.le (Nat.cast_nonneg adjoin_complex_parameters : (0 : ℝ) ≤ adjoin_complex_parameters)
    linarith only [this, h_loc_14879, h_loc_8623]
  have h_le_5828 : x ^ 2 ≤ adjoin_complex_parameters := by
    have := mul_le_mul_of_nonneg_left (h_loc_11107.le.trans (by norm_num) : Real.log 2 ≤ 1)
      (Nat.cast_nonneg adjoin_complex_parameters : (0 : ℝ) ≤ adjoin_complex_parameters)
    linarith only [this, h_le_5418, rat_norm_inv_two_le_one, h_ne_zero_849]
  have h_le_1084 : e₀ + (G' + 1) * r ≤ adjoin_complex_parameters := by
    have : ((e₀ + (G' + 1) * r : ℕ) : ℝ) ≤ adjoin_complex_parameters := orbit_height.trans ((hx₁ x h_loc_17242 n hn2).trans h_le_5828)
    exact_mod_cast this
  have h_le_6284 : e₀ ≤ adjoin_complex_parameters := le_trans (Nat.le_add_right _ _) h_le_1084
  have hlast : ∀ s, level_sequence e₀ adjoin_complex_parameters s ≤ adjoin_complex_parameters := by
    intro s
    unfold level_sequence
    split_ifs <;> omega
  have h_le_8747 : 2 * x ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : 2 * x ^ 3 ≤ x ^ 10 := by
      have h7 : x ≤ x ^ 7 := le_self_pow₀ hx1 (by norm_num)
      have e1 : x ^ 10 = x ^ 7 * x ^ 3 := by ring
      rw [e1]
      exact mul_le_mul_of_nonneg_right (by linarith only [h7, hxb]) h_loc_8623
    exact h1.trans (h_loc_13634 10 _ (by norm_num) (by push_cast; linarith only [h_loc_11760]))
  have ha0 : 0 < sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos adj_101 _
  have hab : sc.T ^ (-(1 / 2 : ℝ)) ≤ sc.T ^ (-(1 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hb : sc.T ^ (-(1 / 10 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg adj_101.le]
    have hlo_156 : x ≤ sc.T ^ (1 / 10 : ℝ) := h_loc_15220 _ (by norm_num) (by linarith only [h_loc_11760])
    have h4 : (1 / 4 : ℝ)⁻¹ ≤ sc.T ^ (1 / 10 : ℝ) := by
      rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]
      linarith only [hlo_156, hxb]
    exact inv_le_of_inv_le₀ (by norm_num) h4
  have h_loc_10248 : sc.T ^ (-(3 / 5 : ℝ)) = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ (-(1 / 10 : ℝ)) := by
    rw [← Real.rpow_add adj_101]
    congr 1
    norm_num
  have h_loc_21190 : sc.T⁻¹ = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add adj_101, ← Real.rpow_neg_one]
    congr 1
    norm_num
  have h_lt_1109 := mul_le_mul_of_nonneg_left hb ha0.le
  have h_loc_9889 := mul_le_mul_of_nonneg_left (hab.trans hb) ha0.le
  have h_le_1058 : sc.T ^ (-(3 / 5 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2 := by
    rw [h_loc_10248]
    linarith only [h_lt_1109, ha0]
  have h_loc_17390 : 2 * sc.T ^ (-(3 / 5 : ℝ)) + sc.T⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [h_loc_10248, h_loc_21190]
    linarith only [h_lt_1109, h_loc_9889, ha0]
  have height_cons_one_le_sum : 0 < sc.T ^ (1 / 2000 : ℝ) := Real.rpow_pos_of_pos adj_101 _
  have hvx : x ≤ sc.T ^ (1 / 2000 : ℝ) := h_loc_15220 _ (by norm_num) (by linarith only [h_loc_11760])
  have h_loc_23247 : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add adj_101]
    congr 1
    norm_num
  have hlv : Real.log sc.T = 2000 * Real.log (sc.T ^ (1 / 2000 : ℝ)) := by
    rw [Real.log_rpow adj_101]
    ring
  have h_le_6699 : Real.log (sc.T ^ (1 / 2000 : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    (Real.log_le_sub_one_of_pos height_cons_one_le_sum).trans (by linarith only [])
  have h_loc_3391 : (x ^ K) ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    rw [← pow_mul]
    exact h_loc_13634 _ _ (by norm_num) (by push_cast; linarith only [h_loc_11477, h_le_1614, h_loc_8915, h_loc_20389, h_ne_zero_896, hK0])
  have h_loc_10233 : 10 ^ 9 * sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hvx, hxb]) height_cons_one_le_sum.le
  have hw0 : 0 < sc.T ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos adj_101 _
  have hsplit : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
    rw [← Real.rpow_add adj_101, show (1 / 1000 : ℝ) + 999 / 1000 = 1 by norm_num, Real.rpow_one]
  have h_loc_10897 : x ≤ sc.T ^ (999 / 1000 : ℝ) := h_loc_15220 _ (by norm_num) (by linarith only [h_loc_11760])
  have h_ne_zero_401 : sc.T ^ (1 / 1000 : ℝ) * 4 ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith only [h_loc_10897, hxb]) hw0.le
  have hUT : sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T / 4 := by
    linarith only [hsplit, h_ne_zero_401]
  have hU : 2 * sc.T ^ (1 / 2000 : ℝ) + (x ^ K) ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T := by
    linarith only [h_loc_23247, hlv, h_le_6699, h_loc_3391, h_loc_10233, height_cons_one_le_sum]
  have h_loc_25235 : (N : ℝ) * M' ≤ x ^ a₄ := by exact_mod_cast hNM
  have h_le_4468 : 8 * x ≤ x ^ 4 := by
    have e1 : x ^ 4 = x ^ 3 * x := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by linarith only [hx3, hxb]) hx0.le
  have h_loc_11496 : x ^ (a₄ + K + 4) = x ^ a₄ * x ^ K * x ^ 4 := by
    rw [Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_natCast,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hcard : (N : ℝ) * M' * ((r : ℝ) + 1) * (4 * x ^ K) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_ne_zero_950 : 0 ≤ x ^ a₄ := Real.rpow_nonneg hx0.le _
    have h1 : (N : ℝ) * M' * ((r : ℝ) + 1) ≤ x ^ a₄ * (2 * x) :=
      mul_le_mul h_loc_25235 (by linarith only [hrx, hx1]) (by linarith only [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) h_ne_zero_950
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [h_loc_2836] : (0 : ℝ) ≤ 4 * x ^ K)
    have h3 : x ^ a₄ * x ^ K * (8 * x) ≤ x ^ a₄ * x ^ K * x ^ 4 :=
      mul_le_mul_of_nonneg_left h_le_4468 (mul_nonneg h_ne_zero_950 h_loc_2836.le)
    have h4 : x ^ (a₄ + K + 4) ≤ sc.T ^ (1 / 1000 : ℝ) := h_mem_894 _ _ (by norm_num) (by linarith only [h_loc_11477, h_le_1614, h_loc_20389, h_ne_zero_896, hK0])
    calc (N : ℝ) * M' * ((r : ℝ) + 1) * (4 * x ^ K) ≤ x ^ a₄ * (2 * x) * (4 * x ^ K) := h2
      _ = x ^ a₄ * x ^ K * (8 * x) := by ring
      _ ≤ x ^ a₄ * x ^ K * x ^ 4 := h3
      _ = x ^ (a₄ + K + 4) := h_loc_11496.symm
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := h4
  have log_height_linear_family : 0 ≤ h := le_trans (pow_pos adj_101 cG).le h_le_4956.cubic_splitting_bound
  have hn3 : (n : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hnx 3
  have hKc : phase_pair_condition ≤ |is_admissible_complex_vector| * x ^ 3 :=
    hlo_107.trans ((mul_le_mul_of_nonneg_right (le_abs_self is_admissible_complex_vector) (pow_nonneg (Nat.cast_nonneg _) 3)).trans
      (mul_le_mul_of_nonneg_left hn3 (abs_nonneg _)))
  have hmax : max phase_pair_condition 0 ≤ |is_admissible_complex_vector| * x ^ 3 := max_le hKc (mul_nonneg (abs_nonneg _) h_loc_8623)
  have h_le_8454 : max phase_pair_condition 0 + 1 ≤ x ^ 6 := by
    have h1 := mul_le_mul_of_nonneg_right (hxK.trans hx3) h_loc_8623
    have e1 : x ^ 6 = x ^ 3 * x ^ 3 := by ring
    rw [e1]
    linarith only [h1, hmax, hx3, hx1]
  have hinv : 1 / x ^ K ≤ 1 := (div_le_one h_loc_2836).mpr (one_le_pow₀ hx1)
  have hD : weighted_count_estimate h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) phase_pair_condition ≤
      weighted_count_estimate h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) (max phase_pair_condition 0) := by
    unfold weighted_count_estimate
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (mul_nonneg log_height_linear_family (Nat.cast_nonneg _)))
  obtain ⟨S₁, -⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.RationalBoxApproximation.mono
    (D' := weighted_count_estimate h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) (max phase_pair_condition 0))
    hD le_rfl le_rfl le_rfl S
  have : Nonempty (Fin N × Fin M') := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have h_loc_20603 : (K : ℝ) * max c₂ 0 * Real.log x ≤ G' * Real.log 2 := by
    have e1 : (K : ℝ) * max c₂ 0 / Real.log 2 * Real.log x = (K * max c₂ 0 * Real.log x) / Real.log 2 := by
      ring
    rw [e1, div_le_iff₀ h_lt_612] at hG'
    exact hG'
  have valuation_extension_of_approximation : (x ^ K) ^ c₂ ≤ (2 : ℝ) ^ G' := by
    rw [Real.rpow_def_of_pos h_loc_2836, Real.log_pow, ← Real.rpow_natCast (2 : ℝ) G', Real.rpow_def_of_pos two_pos]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (le_max_left c₂ 0) (mul_nonneg hK0 h_le_2021)
    linarith only [this, h_loc_20603]
  have h_loc_21617 : ((r : ℝ) + 1) * Real.log 5 + ((cG : ℝ) + cS) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 := by
    push_cast at he₀
    linarith only [he₀]
  have integer_ring_criterion_of_saturation : ∀ s ≤ r, e₀ + (G' + 1) * s ≤ level_sequence e₀ adjoin_complex_parameters s := by
    intro s hs
    unfold level_sequence
    split_ifs with h0
    · subst h0
      simp
    · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (G' + 1) hs) _) h_le_1084
  have polynomial_criterion_of_valuation_bounds : ((r : ℝ) + 1) * Real.log 5 + (cG : ℝ) * Real.log sc.T ≤
      (((e₀ + (G' + 1) * 0 : ℕ) : ℝ) - 1) * Real.log 2 := by
    simp only [mul_zero, add_zero]
    linarith only [h_loc_21617, mul_nonneg h_ne_zero_896 h_ne_zero_849]
  have polynomial_elimination_of_local_criteria : ∀ s ≤ r, (r : ℝ) ^ 2 * (level_sequence e₀ adjoin_complex_parameters s : ℝ) ≤ x ^ K := by
    intro s _
    have h1 : ((level_sequence e₀ adjoin_complex_parameters s : ℕ) : ℝ) ≤ adjoin_complex_parameters := by exact_mod_cast hlast s
    have h2 : (r : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hrx 2
    have h3 : (r : ℝ) ^ 2 * (level_sequence e₀ adjoin_complex_parameters s : ℝ) ≤ x ^ 2 * (3 * x ^ 3) :=
      mul_le_mul h2 (h1.trans h_loc_13003) (Nat.cast_nonneg _) (pow_nonneg hx0.le 2)
    have h4 : x ^ 2 * (3 * x ^ 3) ≤ x ^ 6 := by
      have e1 : x ^ 6 = x * x ^ 5 := by ring
      have e2 : x ^ 2 * (3 * x ^ 3) = 3 * x ^ 5 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (by linarith only [hxb]) (pow_nonneg hx0.le 5)
    linarith only [h3, h4, h_le_4006]
  have h_loc_5799 : x ^ (-((K : ℝ) * c₂)) ≤ (x ^ K) ^ (-c₂) :=
    le_of_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; ring)
  have h_loc_8892 : ∀ s ≤ r, Real.log ((2 : ℝ) ^ level_sequence e₀ adjoin_complex_parameters s) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    intro s _
    rw [Real.log_pow]
    have h1 : ((level_sequence e₀ adjoin_complex_parameters s : ℕ) : ℝ) * Real.log 2 ≤ adjoin_complex_parameters * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlast s) h_lt_612.le
    linarith only [h1, h_loc_14879, h_le_8747]
  have h_loc_8604 : ∀ s ≤ r, (r : ℝ) * Real.log 5 + cS * Real.log sc.T + cG * Real.log sc.T + Real.log 2 ≤
      Real.log ((2 : ℝ) ^ (e₀ + (G' + 1) * s)) := by
    intro s _
    rw [Real.log_pow]
    have h1 : (e₀ : ℝ) ≤ ((e₀ + (G' + 1) * s : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 h_lt_612.le
    linarith only [h_loc_21617, h2, h_le_1000]
  have h_loc_3101 : (cG : ℝ) ≤ n := by linarith only [h_loc_7634, h_ne_zero_896]
  have h_loc_13376 : (cS : ℝ) ≤ n := by linarith only [h_loc_7634, h_loc_20389]
  have h_loc_24771 : 0 ≤ (n : ℝ) * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) h_mem_1528.le
  have h_loc_717 : 2 * (sc.n : ℝ) * Real.log sc.Y + cG * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    rw [hsn]
    have h1 := mul_le_mul_of_nonneg_left hTY h_loc_20389
    have h2 := mul_le_mul_of_nonneg_right h_loc_3101 h_mem_1528.le
    linarith only [h1, h2]
  have h_loc_9214 : 3 * (n : ℝ) * Real.log sc.Y ≤ 3 * x ^ K := by
    have := h_le_4956.log_scale_1
    rw [hsn] at this
    linarith only [this]
  have h_loc_3634 : (r : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    have h1 : (r : ℝ) * Real.log 5 ≤ n * Real.log sc.Y :=
      mul_le_mul hrn (h_mem_945.trans hTY) h_le_1000 (Nat.cast_nonneg _)
    have h2 : (cS : ℝ) * Real.log sc.T ≤ n * Real.log sc.Y := mul_le_mul h_loc_13376 hTY h_ne_zero_849 (Nat.cast_nonneg _)
    linarith only [h1, h2, h_loc_24771]
  have hs1 : ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    rw [hsn]
    have h1 := mul_le_mul_of_nonneg_left hTY h_ne_zero_896
    have h2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) + cS ≤ 2 * n by linarith only [h_loc_7634, h_loc_20389]) h_mem_1528.le
    linarith only [h1, h2]
  have hrs : r ≤ sc.n := by rw [hsn]; exact hr
  obtain ⟨S', -⟩ := hG (x ^ K) hΘ w sc h η r (Fin N × Fin M') (fun α => g α.1)
    (fun s => e₀ + (G' + 1) * s) (level_sequence e₀ adjoin_complex_parameters) G' (max phase_pair_condition 0) (n : ℝ) (sc.T ^ (-(3 / 5 : ℝ)))
    (x ^ (-((K : ℝ) * c₂))) (3 * (n : ℝ) * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T) 0
    ((r : ℝ) * Real.log 5 + cS * Real.log sc.T) hrs (fun ℓ k hk => h_loc_17340 ℓ.1 k hk) (fun ℓ k => hg ℓ.1 k) integer_ring_criterion_of_saturation
    (by simp [level_sequence]) valuation_extension_of_approximation
    (by
      intro s _
      show e₀ + (G' + 1) * s + G' + 1 ≤ e₀ + (G' + 1) * (s + 1)
      exact le_of_eq (by ring))
    polynomial_criterion_of_valuation_bounds polynomial_elimination_of_local_criteria (hnx.trans h_le_715) (le_max_right _ _) (by linarith only [h_le_8454, h_le_4006]) h_loc_5799 (Real.rpow_pos_of_pos adj_101 _).le h_le_1058 h_loc_8892 h_loc_8604
    h_loc_717 h_loc_9214 (by linarith only []) le_rfl hU
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) h_le_1000) (mul_nonneg h_ne_zero_896 h_ne_zero_849)) h_loc_3634
    (hSup r hrs _ _ hs1 hUT) h_le_4956
    (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast
      linarith only [hcard])
    S₁
  refine ⟨adjoin_complex_parameters, max phase_pair_condition 0 + 1 / x ^ K, (x ^ K) ^ 3, 2 * sc.T ^ (-(3 / 5 : ℝ)) + sc.T⁻¹, (x ^ K) ^ (-(1 : ℝ)),
    h_loc_1053, h_loc_6809, add_nonneg (le_max_right _ _) (div_nonneg zero_le_one h_loc_2836.le), by linarith only [hinv], by linarith only [hinv, h_le_8454],
    pow_nonneg h_loc_2836.le 3, ?_, add_nonneg (mul_nonneg zero_le_two (Real.rpow_pos_of_pos adj_101 _).le)
      (inv_nonneg.mpr adj_101.le), h_loc_17390, Real.rpow_nonneg h_loc_2836.le _, ?_, ⟨S'⟩⟩
  · rw [← pow_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [h_loc_8915])
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hAK])

end ExtendedRiemannHypothesis_1.FiniteEntropy_1
