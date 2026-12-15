module
public import P.ScaleSeparationOfPowerBounds_M84657
public import P.EventualBoundOfMaxParameter_M97516
public import P.EventualBoundUnitParameter_M23400
public import P.InvariantPairTransportY_M33738
public import P.EventuallyLogCubeBound_M01764

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.FiniteEntropy_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

theorem summands_le_four_term_sum_1 (P₁ P₂ P₃ P₄ : ℕ) : P₁ ≤ P₁ + P₂ + P₃ + P₄ ∧ P₂ ≤ P₁ + P₂ + P₃ + P₄ ∧
    P₃ ≤ P₁ + P₂ + P₃ + P₄ ∧ P₄ ≤ P₁ + P₂ + P₃ + P₄ := by omega

theorem rpow_mono_exponent {x y z : ℝ} (hx : 1 ≤ x) (h : y ≤ z) : x ^ y ≤ x ^ z :=
  Real.rpow_le_rpow_of_exponent_le hx h

theorem mul_le_pow_of_add_le {x u v a b : ℝ} (hx : 1 ≤ x) (hu : u ≤ x ^ a) (height_cons_one_le_sum : 0 ≤ v) (wed_100 : v ≤ x ^ 2)
    (hab : a + 2 ≤ b) : u * v ≤ x ^ b := by
  have hx0 : 0 < x := by linarith
  calc u * v ≤ x ^ a * x ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        exact mul_le_mul hu wed_100 height_cons_one_le_sum (Real.rpow_nonneg hx0.le _)
    _ = x ^ (a + 2) := (Real.rpow_add hx0 _ _).symm
    _ ≤ x ^ b := rpow_mono_exponent hx hab

set_option maxHeartbeats 800000 in
theorem log_bound_of_finite_estimates (hH : galois_field_measure_condition) (hP : galois_profile_base_change_bound) (hG : local_test_condition) (hC : finite_measure_bound_condition) : uniform_measure_condition := by
  obtain ⟨h_arg_11356, cp, hcp, hP1⟩ := hP
  obtain ⟨h_arg_8369, C₃, integral_finset⟩ := hC
  obtain ⟨c₂, cG, h_lt_742, continuous_matrix_eq⟩ := exists_nonneg_uniform_bound hG (max C₃ 0)
  obtain ⟨c₂', h_loc_16877, -, differential_eq⟩ := exists_nonneg_uniform_bound hG 1
  obtain ⟨c₄, h_le_8379⟩ := exists_uniform_growth_threshold
  obtain ⟨h_arg_12463, h_loc_3705⟩ := exists_galois_complexity_constant hH
  obtain ⟨ce, hce⟩ : ∃ ce : ℕ, ce = h_arg_11356 + h_arg_8369 + cG + h_loc_16877 + c₄ + h_arg_12463 + 20 := ⟨_, rfl⟩
  obtain ⟨cS, h_arg_13804, h_le_5294⟩ := h_loc_3705 ce (by omega)
  intro β₀ hβ₀ h_loc_4690
  obtain ⟨c₁, cr, CC, hc₁, h_loc_16502, finite_group_eq⟩ := integral_finset ce (by omega) β₀ cp hβ₀ h_loc_4690 hcp
  obtain ⟨CP, hP2⟩ := hP1 ce (by omega) (4 * c₂) (4 * c₂ / Real.log 2) (cG + cS)
    (div_nonneg (by linarith) (Real.log_nonneg (by norm_num)))
  refine ⟨c₁, 2 * max (max CC 0 * (max CP 0 + 2) + 2) 0 + 2, hc₁, ?_⟩
  intro ϑ δ theta_pos_1 hδ A
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 6 * (⌈A⌉₊ + 1) := ⟨_, rfl⟩
  have h_le_2566 : 6 ≤ K := by omega
  have h_loc_6099 : (6 : ℝ) ≤ K := by exact_mod_cast h_le_2566
  have hAK : A + 1 ≤ (K : ℝ) := by
    have h1 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    have h2 : ((⌈A⌉₊ + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : ⌈A⌉₊ + 1 ≤ K)
    push_cast at h2
    linarith
  obtain ⟨A', h_arg_13105, -, matrix_geometry_identity⟩ := finite_group_eq ϑ (K * max c₂' 0 / Real.log 2 + 1) (K * c₂') (h_loc_16877 + cS) theta_pos_1
  obtain ⟨h_arg_13108, -, h_loc_4302⟩ := hP2 ϑ (A' + 1) theta_pos_1
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℝ,
      h₀ = max (max h_arg_13108 h_arg_13105) (max ((K : ℝ) * ((cG + h_loc_16877 : ℕ) : ℝ) + 1) (2 * A' + 60)) := ⟨_, rfl⟩
  have h_le_2833 : h_arg_13108 ≤ h₀ := by rw [hh₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have h_le_4763 : h_arg_13105 ≤ h₀ := by rw [hh₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  have h_loc_19142 : (K : ℝ) * ((cG + h_loc_16877 : ℕ) : ℝ) + 1 ≤ h₀ := by
    rw [hh₀]; exact (le_max_left _ _).trans (le_max_right _ _)
  have h_le_2811 : 2 * A' + 60 ≤ h₀ := by rw [hh₀]; exact (le_max_right _ _).trans (le_max_right _ _)
  have h_le_8371 : 1 ≤ h₀ := (le_add_of_nonneg_left (by positivity)).trans h_loc_19142
  refine ⟨h₀, by linarith, ?_⟩
  intro a
  obtain ⟨a₁, h_arg_3873, h_le_3288⟩ := h_loc_4302 a
  obtain ⟨complex_structure_intertwine, complex_structure_intertwine_map⟩ : ∃ complex_structure_intertwine : ℝ, complex_structure_intertwine = max (max a a₁) (3 * K) := ⟨_, rfl⟩
  obtain ⟨h_arg_1961, tot_100, submodule_geometry_eq⟩ := matrix_geometry_identity complex_structure_intertwine
  obtain ⟨a₄, h_loc_8915⟩ : ∃ a₄ : ℝ, a₄ = max h_arg_1961 (3 * K) + 1 := ⟨_, rfl⟩
  obtain ⟨scaled_different_family, haM⟩ : ∃ scaled_different_family : ℝ, scaled_different_family = max a₁ h_arg_1961 + 2 := ⟨_, rfl⟩
  have h_le_6103 : a ≤ complex_structure_intertwine := by rw [complex_structure_intertwine_map]; exact (le_max_left _ _).trans (le_max_left _ _)
  have h_le_3165 : a₁ ≤ complex_structure_intertwine := by rw [complex_structure_intertwine_map]; exact (le_max_right _ _).trans (le_max_left _ _)
  have h_loc_13773 : 3 * (K : ℝ) ≤ complex_structure_intertwine := by rw [complex_structure_intertwine_map]; exact le_max_right _ _
  have h_le_4634 : h_arg_1961 + 1 ≤ a₄ := by rw [h_loc_8915]; linarith [le_max_left h_arg_1961 (3 * (K : ℝ))]
  have h_loc_6103 : 3 * (K : ℝ) ≤ a₄ := by rw [h_loc_8915]; linarith [le_max_right h_arg_1961 (3 * (K : ℝ))]
  have h_le_266 : a₁ + 2 ≤ scaled_different_family := by rw [haM]; linarith [le_max_left a₁ h_arg_1961]
  have h_le_2546 : h_arg_1961 + 2 ≤ scaled_different_family := by rw [haM]; linarith [le_max_right a₁ h_arg_1961]
  obtain ⟨differential_coefficient_eval, h_loc_16318⟩ : ∃ differential_coefficient_eval : ℕ, differential_coefficient_eval =
      h_arg_13804 * (ce + (h_arg_3873 + tot_100 + c₄) + (cG + h_loc_16877) + cS + K + ⌈a⌉₊ + ⌈scaled_different_family⌉₊ + ⌈h₀⌉₊ + 1) +
        1000 * (⌈A'⌉₊ + ⌈complex_structure_intertwine⌉₊ + cG + cS + 20) + 1000 * (⌈a₄⌉₊ + h_loc_16877 + cS + 3 * K + 20) +
        c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) := ⟨_, rfl⟩
  obtain ⟨h_loc_12506, h_arg_3052, h_arg_9550, h_arg_13942⟩ := h_loc_16318 ▸ summands_le_four_term_sum_1
    (h_arg_13804 * (ce + (h_arg_3873 + tot_100 + c₄) + (cG + h_loc_16877) + cS + K + ⌈a⌉₊ + ⌈scaled_different_family⌉₊ + ⌈h₀⌉₊ + 1))
    (1000 * (⌈A'⌉₊ + ⌈complex_structure_intertwine⌉₊ + cG + cS + 20)) (1000 * (⌈a₄⌉₊ + h_loc_16877 + cS + 3 * K + 20))
    (c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1))
  refine ⟨3 * a₄ + 10, differential_coefficient_eval, ?_⟩
  intro B
  obtain ⟨x₁, hx₁⟩ := h_le_3288 B
  obtain ⟨x₂, hx₂⟩ := submodule_geometry_eq B
  obtain ⟨x₃, hx₃⟩ := h_le_5294 (h_arg_3873 + tot_100 + c₄) (cG + h_loc_16877) K (by omega) ϑ h₀ a scaled_different_family theta_pos_1 h_loc_19142 differential_coefficient_eval h_loc_12506 B
  obtain ⟨x₄, h_loc_5082⟩ := eventual_bound_of_max_parameter C₃ c₂ cG cS continuous_matrix_eq CP ϑ A' complex_structure_intertwine h₀ differential_coefficient_eval theta_pos_1 (by linarith) h_le_2811 h_arg_3052 B
  obtain ⟨h_arg_14109, h_le_147⟩ := exponent_log_bound c₂ CP ϑ theta_pos_1
  obtain ⟨x₅, h_le_6206⟩ := eventual_bound_unit_parameter c₂' h_loc_16877 cS differential_eq ϑ A a₄ (2 * max CC 0) K differential_coefficient_eval theta_pos_1 h_le_2566 hAK h_loc_6103 h_arg_9550 B
  obtain ⟨x₆, h_le_1401⟩ := h_le_8379 A a₄ ce cS differential_coefficient_eval (by omega) h_arg_13942 B
  obtain ⟨x₈, h_arg_11142⟩ := eventually_log_cube_bound
  obtain ⟨x₇, h_arg_630⟩ := eventual_intermediate_range_estimate (max CC 0 * (max CP 0 + 2) + 2) δ ϑ β₀ B hδ theta_pos_1 hβ₀ h_loc_4690
  refine ⟨max (max (max x₁ x₂) (max x₃ x₄)) (max (max h_arg_14109 x₅) (max x₆ (max x₇ (max x₈ 100)))), ?_⟩
  intro x hx η hη₁ hη₂ n hn₁ hn₂
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hx1, hx2⟩, hx3, h_le_4468⟩, ⟨h_arg_2333, h_loc_6051⟩, h_le_2389, h_loc_24808, h_le_3716, h_loc_2944⟩ := hx
  have h_loc_3325 : (1 : ℝ) ≤ x := by linarith only [h_loc_2944]
  have hx0 : (0 : ℝ) < x := by linarith only [h_loc_2944]
  have h_le_2154 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; linarith only [Real.exp_one_lt_d9, h_loc_2944]
  have hlt_103 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη₁
  have h_le_4393 : η ≤ 1 / 100 := by
    have h1 : x ^ (-h₀) ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h_loc_3325 (by linarith only [h_le_8371])
    have h2 : x ^ (-1 : ℝ) ≤ 1 / 100 := by
      rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) h_loc_2944
    linarith only [hη₂, h1, h2]
  have h_loc_8646 : (1 : ℝ) ≤ n := (Real.one_le_rpow h_loc_3325 theta_pos_1.le).trans hn₁
  have hn1 : 1 ≤ n := by exact_mod_cast h_loc_8646
  have hnx : (n : ℝ) ≤ x := hn₂.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le h_loc_3325 (by norm_num : (0.95 : ℝ) ≤ 1))
  have hn2 : (n : ℝ) + 1 ≤ x ^ 2 := by
    have : x + 1 ≤ x ^ 2 := by nlinarith only [h_loc_2944]
    linarith only [this, hnx]
  have h_mem_193 : η ≤ x ^ (-h_arg_13108) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le h_loc_3325 (by linarith only [h_le_2833]))
  have h_mem_1449 : η ≤ x ^ (-h_arg_13105) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le h_loc_3325 (by linarith only [h_le_4763]))
  have h_le_7855 : x ^ (-complex_structure_intertwine) ≤ η := (Real.rpow_le_rpow_of_exponent_le h_loc_3325 (by linarith only [h_le_6103])).trans hη₁
  obtain ⟨m, Λ, h_loc_19442, finite_configuration_data, iN, f, G, e₀, commute_adjoin_of_commute_pow, hmn, h_loc_18103, hPl, hfm, hΛ, h_loc_20863, h_loc_21739, he₀, h_loc_19122⟩ :=
    hx₁ x hx1 η hη₁ h_mem_193 n hn₁ hn₂
  obtain ⟨G', hG'⟩ : ∃ G' : ℕ, G' = ⌈(K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x⌉₊ := ⟨_, rfl⟩
  have height_cons_one_le_sum : 0 ≤ (K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x :=
    mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
      (Real.log_nonneg (by norm_num))) (by linarith only [h_le_2154])
  have h_loc_9024 : (K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x ≤ G' := by rw [hG']; exact Nat.le_ceil _
  have h_loc_15737 : (G' : ℝ) ≤ ((K : ℝ) * max c₂' 0 / Real.log 2 + 1) * Real.log x := by
    have := Nat.ceil_lt_add_one height_cons_one_le_sum
    rw [hG']; linarith only [this, h_le_2154]
  have h_loc_24903 : (Fintype.card Λ : ℝ) ≤ x ^ complex_structure_intertwine := hΛ.trans (Real.rpow_le_rpow_of_exponent_le h_loc_3325 h_le_3165)
  have orbit_height := h_le_147 x h_arg_2333 n hn₁ hn₂ m G e₀ hmn h_loc_21739 he₀
  obtain ⟨side, hs1, det_eq_weight_two_minor, r, N, M', g, k₀, h_arg_765, h_arg_818, hrn, hN, hM', hNM, hgr, h_le_8422, hk₀, h_arg_4797, h_loc_18451, h_loc_18941,
    h_loc_21617, h_loc_18551⟩ := hx₂ x hx2 η h_le_7855 h_mem_1449 n hn₁ hn₂ m Λ f e₀ G G' commute_adjoin_of_commute_pow hmn h_loc_24903 h_loc_18103 hPl hfm orbit_height h_loc_15737
  have hr1 : 1 ≤ r := by
    have h0 : (0 : ℝ) < r := lt_of_lt_of_le (mul_pos h_loc_16502 (by linarith only [h_loc_8646])) h_arg_818
    have h_loc_23187 : 0 < r := by exact_mod_cast h0
    omega
  have h_loc_18495 : (h_arg_765 : ℝ) ≤ x ^ 2 := by
    have h1 : (h_arg_765 : ℝ) ≤ ((h_arg_765 + (G' + 1) * r : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    linarith only [h1, h_loc_21617, h_arg_11142 x h_le_3716 n hn₂]
  have hlo_119 := shifted_family_conditions β₀ η n r N g k₀ hrn hgr h_loc_18451
  have h_loc_6559 : ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ :=
    hNM.trans (Real.rpow_le_rpow_of_exponent_le h_loc_3325 (by linarith only [h_le_4634]))
  refine ⟨N, M', fun t k => g t (k + k₀), hN, hM', ?_, hlo_119.1, by rw [hlo_119.2]; exact h_loc_18941, ?_⟩
  · have h1 : ((N * n * M' : ℕ) : ℝ) = ((N * M' : ℕ) : ℝ) * n := by push_cast; ring
    rw [h1]
    exact mul_le_pow_of_add_le h_loc_3325 hNM (Nat.cast_nonneg _) (by linarith only  [hn2])
      (by linarith only [h_le_4634, h_loc_6103, h_loc_6099])
  · intro q _ tangent_size_one_of_height_axioms rat_norm_inv_two_le_one w sc h hS J
    obtain ⟨sc', hn', hT', hY', lie_bracket_eq_zero_of_ne, h_loc_22471, hSE, h_loc_6446, h_loc_2689, hTY, h_loc_22259, h_le_4956, hSup, h_loc_23296⟩ :=
      hx₃ x hx3 η hη₁ hη₂ n hn₁ hn₂ w sc h hS k₀ hk₀ h_arg_4797
    have h_le_8661 : x ^ differential_coefficient_eval ≤ sc'.T := by rw [hT']; exact h_loc_6446
    have h_lt_1024 : 0 < Real.log sc'.Y := by rw [hY']; exact h_loc_2689
    have h_le_954 : Real.log sc'.T ≤ Real.log sc'.Y := by rw [hT', hY']; exact hTY
    have hYB' : Real.log sc'.Y ≤ B * Real.log x := by rw [hY']; exact h_loc_22259
    obtain ⟨h_arg_9113, h_arg_9555⟩ := h_loc_19122 w sc' (h * Real.exp (-(k₀ * η))) (hSE h_arg_3873 (by omega)) hn'
    have h_le_4618 : (n : ℝ) ^ 4 ≤ x ^ K :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hnx 4).trans (pow_le_pow_right₀ h_loc_3325 (by omega))
    have h_le_3861 : ((Fintype.card Λ * (m + 1) : ℕ) : ℝ) ≤ x ^ scaled_different_family := by
      push_cast
      have hm : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact mul_le_pow_of_add_le h_loc_3325 hΛ (by positivity) (by linarith only [hm, hn2]) (by linarith only [h_le_266])
    have h_loc_6341 := h_le_4956 cG (by omega) _ le_rfl h_le_4618 _ h_le_3861
    obtain ⟨E₁, ρ₁, h_arg_6607, ε₁, U₁, δ₁, h_le_3219, h_arg_14740, h_arg_3474, h_le_7006, hU₁, hε₁, ho₁, hδ₁, h_arg_13774⟩ :=
      h_loc_5082 x h_le_4468 η hlt_103 hη₂ n hn₁ hn₂ w sc' _ hn' h_le_8661 h_lt_1024 h_le_954 hYB' hSup m Λ f G e₀ side hmn h_loc_18103 hfm h_loc_24903
        h_loc_20863 h_loc_21739 he₀ h_arg_9113 hs1 det_eq_weight_two_minor h_loc_6341 h_arg_9555
    obtain ⟨h_arg_12366, h_arg_8721⟩ := h_loc_18551 w sc' (h * Real.exp (-(k₀ * η))) E₁ ρ₁ h_arg_6607 ε₁
      (3 * sc'.n * Real.log sc'.Y) U₁ δ₁ (hSE tot_100 (by omega)) hn'
    obtain ⟨S₂⟩ := h_arg_8721 h_le_3219 h_arg_3474 h_le_7006 rfl hU₁ hε₁ ho₁ hδ₁ h_arg_13774
    have hL : 0 ≤ (n : ℝ) ^ 2 * Real.log n := mul_nonneg (by positivity) (Real.log_nonneg h_loc_8646)
    have h_le_4273 : 0 ≤ max CC 0 := le_max_right _ _
    have h_le_4334 : 0 ≤ max CP 0 := le_max_right _ _
    have hS0 : 0 ≤ E₁ + n ^ 2 * Real.log n := by linarith only [h_le_3219, hL]
    have h_le_4945 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith only [h_loc_8646])).trans (by linarith only [])
    have h_le_4045 : (n : ℝ) ^ 2 * Real.log n ≤ n ^ 3 := by
      have := mul_le_mul_of_nonneg_left h_le_4945 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
      calc (n : ℝ) ^ 2 * Real.log n ≤ (n : ℝ) ^ 2 * n := this
        _ = (n : ℝ) ^ 3 := by ring
    have hlo_107 : CC * (E₁ + n ^ 2 * Real.log n) ≤ 2 * max CC 0 * n ^ 3 :=
      calc CC * (E₁ + n ^ 2 * Real.log n) ≤ max CC 0 * (E₁ + n ^ 2 * Real.log n) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
        _ ≤ max CC 0 * (2 * n ^ 3) := mul_le_mul_of_nonneg_left (by linarith only [h_arg_3474, h_le_4045]) h_le_4273
        _ = 2 * max CC 0 * n ^ 3 := by ring
    have h_loc_3483 : ((Fintype.card (Fin N × Fin M') * (r + 1) : ℕ) : ℝ) ≤ x ^ scaled_different_family := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have hr : (r : ℝ) ≤ n := by exact_mod_cast hrn
      have h1 : ((N * M' * (r + 1) : ℕ) : ℝ) = ((N * M' : ℕ) : ℝ) * ((r : ℝ) + 1) := by push_cast; ring
      rw [h1]
      exact mul_le_pow_of_add_le h_loc_3325 hNM (by positivity) (by linarith only [hr, hn2]) (by linarith only [h_le_2546])
    have h_loc_20855 := h_le_4956 h_loc_16877 (by omega) _ h_le_4618 le_rfl _ h_loc_3483
    obtain ⟨adjoin_complex_parameters, E, ρ, o, ε, h_arg_3230, h_arg_9074, h_loc_1940, number_field_polynomial_4, h_le_8454, h_lt_505, h_subset_79, h_le_1001, h_le_8337, hε0, h_le_1032, ⟨S₃⟩⟩ :=
      h_le_6206 x h_loc_6051 η hlt_103 n hn₁ hn₂ w sc' _ hn' h_le_8661 h_lt_1024 h_le_954 hYB' hSup q tangent_size_one_of_height_axioms rat_norm_inv_two_le_one r N M' g h_arg_765 G' _ hrn hN hM'
        h_le_8422 hgr h_loc_6559 h_loc_21617 h_loc_9024 h_arg_12366 hlo_107 h_loc_20855 S₂
    have h_le_1630 : 1 ≤ differential_coefficient_eval := by omega
    have h_loc_22210 : (100 : ℝ) ≤ sc.T := by
      have := pow_le_pow_right₀ h_loc_3325 h_le_1630
      rw [pow_one] at this; linarith only [this, hS.hundred_le_thirtieth_power, h_loc_2944]
    have log_height_linear_family : 0 < h := lt_of_lt_of_le (pow_pos (by linarith only [h_loc_22210]) _) hS.scale_pow_le_2
    have h_loc_4410 := h_le_1401 x h_le_2389 η hlt_103 h_le_4393 n hn1 hn₂ w sc sc' h k₀ hS hk₀ h_arg_4797 hn' hT' hY' lie_bracket_eq_zero_of_ne h_loc_22471
      (hSE c₄ (by omega)) hSup h_loc_23296 q tangent_size_one_of_height_axioms rat_norm_inv_two_le_one r N M' g h_arg_765 adjoin_complex_parameters h_loc_16877 E ρ o ε _ _ hr1 hrn hN hM' h_loc_18495 h_loc_6559 h_le_8422
      hgr (by rw [← hT']; exact h_arg_12366) (by rw [← hT']; exact h_arg_3230) (by rw [← hT']; exact h_arg_9074) h_loc_1940 h_le_8454 h_lt_505 h_subset_79 h_le_1001
      (by rw [← hT']; exact h_le_8337) hε0 h_le_1032 le_rfl le_rfl S₃ J
    have hlo_102 : CC * (E₁ + n ^ 2 * Real.log n) ≤
        max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
      calc CC * (E₁ + n ^ 2 * Real.log n) ≤ max CC 0 * (E₁ + n ^ 2 * Real.log n) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
        _ ≤ max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [h_arg_14740]) h_le_4273
    have h_le_8669 : max (CC * (E₁ + n ^ 2 * Real.log n)) 0 ≤
        max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
      max_le hlo_102 (mul_nonneg h_le_4273 (add_nonneg (mul_nonneg (by linarith only [h_le_4334]) hL) zero_le_one))
    have h_loc_3842 : E ≤ (max CC 0 * (max CP 0 + 2) + 2) * n ^ 2 * Real.log n + (max CC 0 * (max CP 0 + 2) + 2) := by
      linarith only [number_field_polynomial_4, h_le_8669, mul_nonneg h_le_4273 hL, mul_nonneg h_le_4273 h_le_4334, hL, h_le_4273]
    have hnum := h_arg_630 x h_loc_24808 η hlt_103 h_le_4393 n hn₁ hn₂ sc.T h q r N M' g k₀ h_arg_765 adjoin_complex_parameters E h_loc_22210 (hTY.trans h_loc_22259) log_height_linear_family
      hk₀ h_arg_4797 hrn hN hM' hgr h_loc_18451 tangent_size_one_of_height_axioms (by rw [← hT']; exact h_arg_9074) h_loc_3842
    exact fun X hX => FlatUltrafilterModel.WeightedFiberEstimate.mono w (h_loc_4410 X hX) le_rfl hnum le_rfl

end ExtendedRiemannHypothesis_1.FiniteEntropy_1
