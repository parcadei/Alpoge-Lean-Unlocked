module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.PrimePowerWindowIterateJump_M88766
public import P.GaloisWeightFamilyBound_M54645
public import P.EventuallyExistsSplitPrimeInInterval_M61968
public import P.ExistsFrobeniusLift_M90682
public import P.CardBasisEqCardAut_M09991
public import P.PrimePowerSquareBounds_M08321
public import P.EventuallyMeshScaleConstraints_M29883
public import P.ExistsEquivariantResidueModel_M98810
public import P.EventuallyLogScaleConstraints_M54756
public import P.ExistsAuxiliaryExponentBound_M44204
public import P.ExponentialConditionMono_M02432
public import P.ExistsGeometricScaleIndex_M93586

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


open GaloisIntegers

open Classical in
theorem exists_galois_estimate_thresholds (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) (hR : galois_number_field_condition_5 L) (hC : is_admissible_shift (galois_prime_weight L)) :
    ∃ K₀ Q cH : ℕ, ∀ (β₀ A a : ℝ), 0 < β₀ → β₀ ≤ 1 / 10 → 12 ≤ A → 0 ≤ a → ∀ h_arg_5990 : ℕ,
    ∃ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B, x₀ ≤ GeneratedFunctionAlgebra.x → 1 ≤ GeneratedFunctionAlgebra.I → Nonempty (AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1) := by
  obtain ⟨Q, hQp, h_loc_13823, h_loc_7783⟩ := exists_large_prime_not_dvd_discr L
  obtain ⟨h_arg_12867, h_le_8313⟩ := exists_exponential_bound_exponent L hH 20
  obtain ⟨h_arg_13372, h_le_3644, h_loc_16293⟩ := exists_masked_coefficient_constant hR
  obtain ⟨X₀, h_le_5730⟩ := eventually_exists_split_prime_in_interval hC
  refine ⟨max Q (NumberField.discr L).natAbs, Q, max h_arg_12867 1, ?_⟩
  intro β₀ A a hβ₀ h_loc_4690 hA ha h_arg_5990
  have exists_normalized_moment_derivative : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  obtain ⟨c', h_loc_18472, h_mem_1440⟩ := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.auxiliary_parameter_size hH (h_arg_5990 + 8) (by omega)
  have h_loc_2794 : 5 * ((h_arg_5990 + 2 : ℕ) : ℝ) * h_arg_13372 + 1 ≤ ((5 * (h_arg_5990 + 2) * ⌈h_arg_13372⌉₊ + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil h_arg_13372
    push_cast
    nlinarith
  obtain ⟨h_arg_4156, ten_101⟩ := exists_auxiliary_exponent_bound a ha (max h_arg_12867 1) (Fintype.card (L ≃ₐ[ℚ] L)) (h_arg_5990 + 2)
    (5 * (h_arg_5990 + 2) * ⌈h_arg_13372⌉₊ + 1) c' (h_arg_5990 + 8) h_arg_5990 h_arg_13372 h_le_3644 (by omega) (by omega) rfl h_loc_18472 h_loc_2794
  refine ⟨h_arg_5990 + 2, 5 * (h_arg_5990 + 2) * ⌈h_arg_13372⌉₊ + 1, max h_arg_4156 (max h_arg_12867 1), fun c hc B => ?_⟩
  obtain ⟨h_arg_2236, hxp⟩ := ten_101 c (le_of_max_le_left hc) B
  obtain ⟨h_arg_12782, hxs⟩ := eventually_log_scale_constraints a ha (max h_arg_12867 1) (Fintype.card (L ≃ₐ[ℚ] L)) (max Q (NumberField.discr L).natAbs)
    exists_normalized_moment_derivative h_arg_13372 B
  obtain ⟨h_arg_634, hxg⟩ := log_exp_scale_bounds a ha
  obtain ⟨h_arg_7063, hxt⟩ := eventually_mesh_scale_constraints a ha
  refine ⟨max (max (max h_arg_2236 h_arg_12782) (max h_arg_634 h_arg_7063)) (max X₀ 100), fun GeneratedFunctionAlgebra hx hI => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨h_loc_19688, hxs'⟩, h_mem_579, h_loc_8862⟩, h_loc_11052, h_loc_2944⟩ := hx
  have hS := GeneratedFunctionAlgebra.exists_normal_closure_valuations
  have hx1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x := by linarith
  have hx0 : (0 : ℝ) < GeneratedFunctionAlgebra.x := by linarith
  have hcpos : 1 ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hc)
  have pol_110 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.sc.T := by linarith [GeneratedFunctionAlgebra.sc.hundred_le_thirtieth_power]
  have h_le_3732 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.h := le_trans (one_le_pow₀ pol_110) hS.scale_pow_le_2
  have log_height_linear_family : (0 : ℝ) < GeneratedFunctionAlgebra.h := by linarith
  have h_loc_7722 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.sc.T := by nlinarith
  have h_le_1780 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.sc.lo := le_trans (one_le_pow₀ h_loc_7722) hS.lower_scale_ge
  have h_le_6472 : GeneratedFunctionAlgebra.sc.lo ≤ GeneratedFunctionAlgebra.sc.Y := by
    obtain ⟨P, hP⟩ : GeneratedFunctionAlgebra.sc.ω.S.Nonempty := by
      by_contra eva_108
      rw [Finset.not_nonempty_iff_eq_empty] at eva_108
      have := GeneratedFunctionAlgebra.sc.ω.sum_fiber_eq_sum_sigma
      rw [eva_108, Finset.sum_empty] at this
      exact zero_ne_one this
    exact le_trans (GeneratedFunctionAlgebra.sc.exists_computable_growth_exponent P hP).1 (GeneratedFunctionAlgebra.sc.exists_computable_growth_exponent P hP).2
  have finite_group_eq : (1 : ℝ) ≤ log_scale_constant a (max h_arg_12867 1) := by
    unfold log_scale_constant
    have : (0 : ℝ) ≤ ((max h_arg_12867 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h_le_8419 : X₀ ≤ GeneratedFunctionAlgebra.x ^ log_scale_constant a (max h_arg_12867 1) := by
    refine le_trans h_loc_11052 ?_
    calc GeneratedFunctionAlgebra.x = GeneratedFunctionAlgebra.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ GeneratedFunctionAlgebra.x ^ log_scale_constant a (max h_arg_12867 1) := Real.rpow_le_rpow_of_exponent_le hx1 finite_group_eq
  obtain ⟨q₀, h_arg_3603, h_arg_2938, h_loc_5393, h_le_3480⟩ := h_le_5730 _ h_le_8419
  obtain ⟨h_le_6929, h_le_5451, h_loc_21712, h_le_1796, h_arg_3636, h_loc_1991, h_le_7817, h_arg_6439, hxq, h_arg_14820, h_arg_1836, h_arg_7309, h_arg_4857, hlo_172⟩ :=
    hxs GeneratedFunctionAlgebra.x hxs' GeneratedFunctionAlgebra.sc.lo GeneratedFunctionAlgebra.sc.Y GeneratedFunctionAlgebra.w.extension_set_of_finset GeneratedFunctionAlgebra.q q₀ h_le_1780 h_le_6472 hS.log_scale_le_3 hS.extension_set_le GeneratedFunctionAlgebra.sq_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero GeneratedFunctionAlgebra.modulus_ne_zero.out)) h_loc_5393 h_le_3480
  have h_le_2516 : 10 * h_arg_13372 * max GeneratedFunctionAlgebra.w.extension_set_of_finset 1 ≤ exponential_estimate_1 (Fintype.card (L ≃ₐ[ℚ] L)) q₀ GeneratedFunctionAlgebra.x a := by
    rwa [abs_of_pos (by linarith : (0 : ℝ) < h_arg_13372)] at h_le_7817
  set Z := exponential_estimate_1 (Fintype.card (L ≃ₐ[ℚ] L)) q₀ GeneratedFunctionAlgebra.x a with h_arg_7554
  obtain ⟨h_arg_9839, h_loc_19907, h_loc_11702, h_loc_8010, h_le_5143, h_loc_15546, h_arg_8371, h_loc_25213, hB1, h_le_4730, h_arg_7867, h_loc_3373, h_arg_5809, h_loc_24287, hγ, hβ₁⟩ :=
    hxp GeneratedFunctionAlgebra.x GeneratedFunctionAlgebra.sc.T GeneratedFunctionAlgebra.h GeneratedFunctionAlgebra.sc.lo GeneratedFunctionAlgebra.sc.Y GeneratedFunctionAlgebra.sc.ω.Λ GeneratedFunctionAlgebra.w.extension_set_of_finset Z h_loc_19688 hS.hundred_le_thirtieth_power hS.scale_pow_le_2 hS.lower_scale_ge hS.bound_trans_eq h_le_6472
      hS.log_scale_le_3 h_loc_21712 h_le_6929 h_le_2516
  have map_zeta_ratio : (1 : ℝ) ≤ Z := by linarith
  have h_le_5802 : Z ≤ Z ^ (h_arg_5990 + 2) := le_self_pow₀ map_zeta_ratio (by omega)
  have h_loc_23033 : (100 : ℝ) ≤ Z ^ (h_arg_5990 + 2) := le_trans h_le_5451 h_le_5802
  have h_le_4148 : GeneratedFunctionAlgebra.w.extension_set_of_finset ^ 10 ≤ Z ^ (h_arg_5990 + 2) := le_trans h_le_1796 h_le_5802
  have hn1 : 1 ≤ ⌈Z⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨c'', sc', combined_constant_le, h_loc_10146, h_loc_22453, hY', hn', hT', lie_bracket_eq_zero_of_ne, hτ', hG', ⟨ℛ⟩⟩ :=
    h_mem_1440 GeneratedFunctionAlgebra.w GeneratedFunctionAlgebra.sc (Z ^ (h_arg_5990 + 2)) ⌈Z⌉₊ (GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x * Z ^ (h_arg_5990 + 2))
      (com_125.Field.Quantitative_1.FlatUltrafilterModel.parameter_size_condition.mono (w := GeneratedFunctionAlgebra.w) h_arg_8371 hS.index_condition_1) hS.scale_bounds_1 hS.valuation_identity h_loc_23033 h_le_4148 h_loc_11702 hn1 h_loc_25213
      hB1 h_le_4730 h_arg_7867
  have h_lt_905 : (0 : ℝ) < Z ^ (h_arg_5990 + 2) := lt_of_lt_of_le one_pos (le_trans map_zeta_ratio h_le_5802)
  have h_diff : (0 : ℝ) < Z := lt_of_lt_of_le one_pos map_zeta_ratio
  have he'' : sc'.e = (sc'.T ^ (h_arg_5990 + 8))⁻¹ := by rw [lie_bracket_eq_zero_of_ne, hT']
  have h_lt_154 : 0 < GeneratedFunctionAlgebra.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) GeneratedFunctionAlgebra.log_bound_6
  have h_le_450 : GeneratedFunctionAlgebra.x ^ 6 ≤ ((⌈GeneratedFunctionAlgebra.x ^ 6⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h_loc_19131 : ((⌈GeneratedFunctionAlgebra.x ^ 6⌉₊ : ℕ) : ℝ) ≤ GeneratedFunctionAlgebra.x ^ 7 := by
    have h1 : ((⌈GeneratedFunctionAlgebra.x ^ 6⌉₊ : ℕ) : ℝ) < GeneratedFunctionAlgebra.x ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
    have abv_100 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ 6 := one_le_pow₀ hx1
    have h2 : GeneratedFunctionAlgebra.x ^ 6 + 1 ≤ GeneratedFunctionAlgebra.x ^ 7 := by
      rw [pow_succ]
      have h7 : GeneratedFunctionAlgebra.x ^ 6 * 2 ≤ GeneratedFunctionAlgebra.x ^ 6 * GeneratedFunctionAlgebra.x := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    linarith
  have h_loc_11861 : (0 : ℝ) < ((⌈GeneratedFunctionAlgebra.x ^ 6⌉₊ : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) h_le_450
  have h_lt_899 : 0 < ⌈GeneratedFunctionAlgebra.x ^ 6⌉₊ := by exact_mod_cast h_loc_11861
  have h_le_2389 : GeneratedFunctionAlgebra.x ^ (-6 : ℝ) = (GeneratedFunctionAlgebra.x ^ 6)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have h_loc_24808 : GeneratedFunctionAlgebra.x ^ (-7 : ℝ) = (GeneratedFunctionAlgebra.x ^ 7)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have h_loc_10433 : GeneratedFunctionAlgebra.η * GeneratedFunctionAlgebra.x ^ (-7 : ℝ) ≤ GeneratedFunctionAlgebra.η / ((⌈GeneratedFunctionAlgebra.x ^ 6⌉₊ : ℕ) : ℝ) := by
    rw [h_loc_24808, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left h_lt_154.le h_loc_11861 h_loc_19131
  have h_loc_23377 : GeneratedFunctionAlgebra.η / ((⌈GeneratedFunctionAlgebra.x ^ 6⌉₊ : ℕ) : ℝ) ≤ GeneratedFunctionAlgebra.η * GeneratedFunctionAlgebra.x ^ (-6 : ℝ) := by
    rw [h_le_2389, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left h_lt_154.le (by positivity) h_le_450
  have h_lt_329 : 0 < GeneratedFunctionAlgebra.η / ((⌈GeneratedFunctionAlgebra.x ^ 6⌉₊ : ℕ) : ℝ) := div_pos h_lt_154 h_loc_11861
  have h_loc_18767 : GeneratedFunctionAlgebra.η / ((⌈GeneratedFunctionAlgebra.x ^ 6⌉₊ : ℕ) : ℝ) ≤ 1 / 50 :=
    le_trans (div_le_self h_lt_154.le (by exact_mod_cast h_lt_899)) GeneratedFunctionAlgebra.scale_eq_4
  have hK₁ : ((⌈GeneratedFunctionAlgebra.x ^ 6⌉₊ * GeneratedFunctionAlgebra.K : ℕ) : ℝ) * (GeneratedFunctionAlgebra.η / ((⌈GeneratedFunctionAlgebra.x ^ 6⌉₊ : ℕ) : ℝ)) = Real.log GeneratedFunctionAlgebra.x := by
    rw [← GeneratedFunctionAlgebra.canonical_order_change_frame]; push_cast; field_simp
  obtain ⟨h_arg_8461, h_arg_2982, h_arg_13752, h_arg_9731⟩ := hxt GeneratedFunctionAlgebra.x h_loc_8862 GeneratedFunctionAlgebra.η (GeneratedFunctionAlgebra.η / ((⌈GeneratedFunctionAlgebra.x ^ 6⌉₊ : ℕ) : ℝ)) GeneratedFunctionAlgebra.h Z q₀
    (⌈GeneratedFunctionAlgebra.x ^ 6⌉₊ * GeneratedFunctionAlgebra.K) log_height_linear_family h_lt_329 h_loc_18767 GeneratedFunctionAlgebra.log_bound_6 h_loc_10433 hK₁ hxq h_arg_14820
  have h_le_4740 : (1 : ℝ) ≤ q₀ := le_trans hx1 hxq
  have h_le_6105 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have h_loc_13157 : (q₀ : ℝ) ^ 3 ≤ Z := by
    have h3 : (q₀ : ℝ) ^ 3 ≤ (q₀ : ℝ) ^ 10 := pow_le_pow_right₀ h_le_4740 (by norm_num)
    have hlo_156 : (q₀ : ℝ) ^ 10 ≤ (q₀ : ℝ) ^ 10 * GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) :=
      le_mul_of_one_le_right (by positivity) h_le_6105
    linarith
  have h_loc_14315 : (q₀ : ℝ) ^ 2 ≤ Z := le_trans (pow_le_pow_right₀ h_le_4740 (by norm_num)) h_loc_13157
  have h_ne_zero_919 : 0 ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x := by positivity
  have h_loc_2028 : ∀ g : FiniteSetWithZeroAndFinset, (g.K : ℝ) ≤ Z → Real.exp (g.K * g.η) ≤ Z → GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x / (Real.exp 1 * Z) ≤ g.β →
      g.β ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x → GeneratedFunctionAlgebra.w.ball_scale_condition (h_arg_5990 + 8) sc' g := by
    intro g hK hE hb1 hb2
    obtain ⟨h_le_4452, h_arg_9499, h_le_6179, h_mem_1573, -, -⟩ := hβ₁ g.β hb1 hb2
    have h_loc_5707 := com_125.Field.Quantitative_1.FlatUltrafilterModel.parameter_size_condition.mono (w := GeneratedFunctionAlgebra.w) h_loc_15546 hS.index_condition_1
    have hw : AdmissibleScale (h_arg_5990 + 8) sc' g sc'.T := by
      unfold com_125.AdmissibleScale
      rw [hT', h_loc_22453, hY', h_loc_10146]
      exact ⟨le_trans hK h_le_5802, le_trans hE h_le_5802, h_arg_9499, h_le_6179, h_mem_1573, hS.valuation_identity, h_loc_5707.card_le_pow_of_binary_map_height_bound, hS.scale_bounds_1⟩
    refine ⟨⟨⟨le_of_eq he'', ?_⟩, hw⟩, hw, ?_, ?_⟩
    · rw [hτ']
      exact inv_anti₀ (pow_pos h_lt_905 _) (le_trans (pow_le_pow_right₀ (le_trans map_zeta_ratio h_le_5802) combined_constant_le) h_le_4452)
    · rw [hT', h_loc_10146, h_loc_22453]; exact h_loc_5707
    · rw [hT']; exact h_le_4148
  obtain ⟨cp, hcp⟩ := h_loc_16293 GeneratedFunctionAlgebra.w.toMaskedCoefficientBounds GeneratedFunctionAlgebra.w.extension_set_of_finset GeneratedFunctionAlgebra.w.m0 GeneratedFunctionAlgebra.w.radial_contraction
  obtain ⟨s, hs, hscard⟩ := exists_finite_padic_valuations (L := L) (q₀ ^ 2)
  have h_ne_zero_467 : Q ≤ max Q (NumberField.discr L).natAbs := le_max_left _ _
  have h_lt_819 : max Q (NumberField.discr L).natAbs < q₀ := by exact_mod_cast h_arg_6439
  have h_le_136 : q₀ ≤ q₀ ^ 2 := Nat.le_self_pow (by norm_num) _
  have hmem : ∀ p : PadicComplexValuation L, p ∈ s.filter (fun p : PadicComplexValuation L => max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∨
      (p.1.P : ℕ) = Q) ↔ (max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∧ (p.1.P : ℕ) ≤ q₀ ^ 2) ∨
      (p.1.P : ℕ) = Q := by
    intro p
    rw [Finset.mem_filter, hs]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr h2
    · rintro (⟨h1, h2⟩ | h2)
      · exact ⟨h2, Or.inl h1⟩
      · exact ⟨by omega, Or.inr h2⟩
  set supp := s.filter (fun p : PadicComplexValuation L => max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∨ (p.1.P : ℕ) = Q)
    with hsupp
  have h_le_2751 : ∀ p ∈ supp, 5 ≤ (p.1.P : ℕ) := by
    intro p hp
    rcases (hmem p).1 hp with ⟨h1, -⟩ | h2 <;> omega
  have hleq : ∀ p ∈ supp, (p.1.P : ℕ) ≤ q₀ ^ 2 := fun p hp => (hs p).1 (Finset.mem_filter.1 hp).1
  have invariant_eq_prod_one_sub_sq := fun (p : PadicComplexValuation L) (hp : p ∈ supp) =>
    hxg GeneratedFunctionAlgebra.x h_mem_579 GeneratedFunctionAlgebra.h Z q₀ (p.1.P : ℕ) log_height_linear_family (h_le_2751 p hp) (hleq p hp) hxq h_arg_14820
  have h_lt_9 : 0 < galois_infinite_place GeneratedFunctionAlgebra.h GeneratedFunctionAlgebra.x q₀ := by unfold galois_infinite_place; positivity
  have h_le_5553 : GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x / (Real.exp 1 * Z) ≤ galois_infinite_place GeneratedFunctionAlgebra.h GeneratedFunctionAlgebra.x q₀ := by
    unfold galois_infinite_place
    refine div_le_div_of_nonneg_left h_ne_zero_919 (by positivity) ?_
    have : Z ≤ Real.exp 1 * Z := le_mul_of_one_le_left h_diff.le (by linarith [Real.add_one_le_exp (1 : ℝ)])
    linarith
  have h_le_5464 : galois_infinite_place GeneratedFunctionAlgebra.h GeneratedFunctionAlgebra.x q₀ ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x := by
    unfold galois_infinite_place
    exact div_le_self h_ne_zero_919 (one_le_pow₀ h_le_4740)
  have h_loc_22419 : ((h_arg_5990 + 8 : ℕ) : ℝ) ≤ sc'.T := by
    rw [hT']; exact le_trans (by exact_mod_cast h_loc_18472) h_arg_5809
  have h_le_7712 : ∀ y : ℝ, y ≤ Z → y ≤ Real.exp (sc'.T ^ 5) := by
    intro y hy
    have h1 : Z ≤ sc'.T ^ 5 := by
      rw [hT']
      exact le_trans h_le_5802 (le_self_pow₀ (le_trans map_zeta_ratio h_le_5802) (by norm_num))
    linarith [Real.add_one_le_exp (sc'.T ^ 5)]
  have h_le_8527 : GeneratedFunctionAlgebra.w.extension_set_of_finset ≤ Real.exp (sc'.T ^ 5) := by
    refine h_le_7712 _ (le_trans (le_max_left _ 1) (le_trans ?_ h_le_2516))
    have : (1 : ℝ) ≤ 10 * h_arg_13372 := by linarith
    have h0 : (0 : ℝ) ≤ max GeneratedFunctionAlgebra.w.extension_set_of_finset 1 := le_trans zero_le_one (le_max_right _ _)
    exact le_mul_of_one_le_left h0 this
  have h_le_650 : sc'.G ≤ Real.exp (sc'.T ^ 5) := by
    rw [hG', hT']
    have hc : (Z ^ (h_arg_5990 + 2)) ^ c'' ≤ (Z ^ (h_arg_5990 + 2)) ^ c' := pow_le_pow_right₀ (le_trans map_zeta_ratio h_le_5802) combined_constant_le
    calc GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x * Z ^ (h_arg_5990 + 2) * (Z ^ (h_arg_5990 + 2)) ^ c''
        ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x * Z ^ (h_arg_5990 + 2) * (Z ^ (h_arg_5990 + 2)) ^ c' :=
          mul_le_mul_of_nonneg_left hc (mul_nonneg h_ne_zero_919 h_lt_905.le)
      _ = GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x * (Z ^ (h_arg_5990 + 2)) ^ (c' + 1) := by ring
      _ ≤ _ := h_loc_3373
  let G : ∀ p : PadicComplexValuation L, p ∈ supp → FiniteSetWithZeroAndFinset := fun p hp =>
    finite_ball_of_log_scale GeneratedFunctionAlgebra.x a GeneratedFunctionAlgebra.h q₀ (p.1.P : ℕ) h_lt_9 (invariant_eq_prod_one_sub_sq p hp).1 (invariant_eq_prod_one_sub_sq p hp).2.1
  have h_loc_21942 : ∀ p (hp : p ∈ supp), GeneratedFunctionAlgebra.w.ball_scale_condition (h_arg_5990 + 8) sc' (G p hp) := fun p hp =>
    h_loc_2028 _ (invariant_eq_prod_one_sub_sq p hp).2.2.2.2.2.2.2.1 (invariant_eq_prod_one_sub_sq p hp).2.2.2.2.2.2.2.2.1 h_le_5553 h_le_5464
  have h_loc_7925 : ∀ g : FiniteSetWithZeroAndFinset, g.β ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x → g.β * sc'.T ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x * Z ^ (h_arg_5990 + 2) := by
    intro g hg
    rw [hT']
    exact mul_le_mul_of_nonneg_right hg h_lt_905.le
  have h_loc_11945 : ∀ p : PadicComplexValuation L, ∃ S : EquivariantResidueModel GeneratedFunctionAlgebra.w.toMaskedCoefficientBounds cp p, ∀ hp : p ∈ supp,
      S.len ≤ Real.exp ((sc'.T ^ 5) ^ h_arg_13372 * h_arg_13372) ∧
      Indep S (finite_ball_pairs ℛ (G p hp)) ((G p hp).β * Z).toNNReal sc'.T
        (h_arg_13372 * max GeneratedFunctionAlgebra.w.extension_set_of_finset 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))) := by
    intro p
    by_cases hp : p ∈ supp
    · obtain ⟨hA1, h_loc_3018⟩ := (hβ₁ _ h_le_5553 h_le_5464).2.2.2.2
      obtain ⟨S, h1, h2⟩ := padic_ball_estimate ℛ h_le_3644 hcp p (G p hp) Z (by omega) h_loc_22419 he''
        (by rw [h_loc_22453, hY']; exact h_le_6472) (h_loc_21942 p hp) (h_loc_7925 _ h_le_5464) hA1 (by rw [hT']; exact h_loc_3018) h_le_650 h_le_8527
      exact ⟨S, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(exists_equivariant_residue_model hcp p).some, fun h => absurd h hp⟩
  have h_ne_157 : (0 : ℝ) < q₀ := by linarith
  have hu : (0 : ℝ) < (q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n * GeneratedFunctionAlgebra.sc.lo ^ 3 := mul_pos (pow_pos h_ne_157 _) (pow_pos (by linarith) _)
  have h_mem_1813 : (q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n * GeneratedFunctionAlgebra.sc.lo ^ 3 ≤ GeneratedFunctionAlgebra.q := by rw [hS.n_eq]; exact hlo_172
  obtain ⟨r', h_lt_51, h_loc_6796⟩ := exists_geometric_scale_index (by omega : 2 ≤ Q) hu h_mem_1813
  have hℓ : 0 ≤ Real.exp ((sc'.T ^ 5) ^ h_arg_13372 * h_arg_13372) := (Real.exp_pos _).le
  have hcard : (supp.card : ℝ) ≤ Z := by
    have h1 : (supp.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_filter_le _ _
    have h2 : (Module.finrank ℚ L : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    have h3 := hscard
    rw [h2] at h3
    push_cast at h3
    linarith
  have h_loc_9737 : exists_aeval_compatible_specialization (fun p => Classical.choose (h_loc_11945 p)) supp ≤
      Real.exp (Z ^ (5 * (h_arg_5990 + 2) * ⌈h_arg_13372⌉₊ + 1)) := by
    have h1 := specialization_le_card_mul_bound (fun p => Classical.choose (h_loc_11945 p)) supp hℓ (M := (q₀ : ℝ) ^ 2)
      (fun p hp => by exact_mod_cast hleq p hp) (fun p hp => ((Classical.choose_spec (h_loc_11945 p)) hp).1)
    refine le_trans h1 (le_trans ?_ h_loc_24287)
    have hlo_200 : 0 ≤ Real.log ((q₀ : ℝ) ^ 2) * Real.exp ((sc'.T ^ 5) ^ h_arg_13372 * h_arg_13372) :=
      mul_nonneg (Real.log_nonneg (one_le_pow₀ h_le_4740)) hℓ
    calc (supp.card : ℝ) * (Real.log ((q₀ : ℝ) ^ 2) * Real.exp ((sc'.T ^ 5) ^ h_arg_13372 * h_arg_13372))
        ≤ Z * (Z * Real.exp ((sc'.T ^ 5) ^ h_arg_13372 * h_arg_13372)) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_right h_arg_4857 hℓ) hlo_200 h_diff.le
      _ = Z ^ 2 * Real.exp (((Z ^ (h_arg_5990 + 2)) ^ 5) ^ h_arg_13372 * h_arg_13372) := by rw [hT']; ring
  refine ⟨{
    I_pos := hI
    le_auxiliary_bound := hA
    parameter_nonneg := ha
    beta_initial_pos := hβ₀
    beta_le_one_tenth := h_loc_4690
    q_le_initial_bound := h_ne_zero_467
    nat_abs_discr_le_of_generator := by rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_right _ _
    not_dvd_discr := h_loc_7783
    exists_uniform_witt_lifts := exponential_condition_mono (h_le_8313 GeneratedFunctionAlgebra.w) (le_max_left _ _)
    one_le_height_constant := le_max_right _ _
    height_constant_le := le_trans (le_max_right _ _) hc
    iterated_pow_le_scale := h_loc_8010
    q_prime := hQp
    five_le_q := h_loc_13823
    M₀ := ⌈GeneratedFunctionAlgebra.x ^ 6⌉₊
    initial_bound_pos_1 := h_lt_899
    eta_mul_rpow_le_div := h_loc_10433
    eta_div_le := h_loc_23377
    q₀ := q₀
    base_prime := h_arg_3603
    ideal_factor_eq_one := h_arg_2938
    generator_pow_le_threshold := h_loc_5393
    modulus_le_two_mul_pow := h_le_3480
    Z := Z
    power_product_le_z := le_of_eq rfl
    generated_space_le_of_mem := h_le_6929
    number_field_measure_eq := h_le_5451
    sc' := sc'
    B' := GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x * Z ^ (h_arg_5990 + 2)
    nat_matrix_to_real := h_arg_5990 + 8
    ℛ := ℛ
    scale_eq_pow := hT'
    n'_eq := hn'
    omega_eq_1 := h_loc_10146
    lower_scale_eq := h_loc_22453
    Y'_eq := hY'
    extension_set_le := h_le_1796
    scale_identity := by rw [hn']; exact Nat.le_ceil _
    parameter_eq_2 := by rw [h_loc_22453]; exact h_arg_3636
    parameter_eq := by rw [hY']; exact h_loc_1991
    threshold_lt_initial_q := h_lt_819
    scale_pow_le_height := h_arg_9839
    mul_le_family_bound := by rw [hT']; exact h_loc_19907
    four_le_parameter := by omega
    e'_eq := he''
    linear_count_le_log_cube := by
      calc GeneratedFunctionAlgebra.sc.e ≤ (GeneratedFunctionAlgebra.sc.T ^ c)⁻¹ := hS.linear_count_le_log_cube
        _ ≤ ((Z ^ (h_arg_5990 + 2)) ^ (h_arg_5990 + 8 + 2))⁻¹ := h_le_5143
        _ = sc'.e / sc'.T ^ 2 := by rw [lie_bracket_eq_zero_of_ne, hT', pow_add, mul_inv, div_eq_mul_inv]
    finite_ball_data := geometric_ball_data GeneratedFunctionAlgebra.x (GeneratedFunctionAlgebra.η / ((⌈GeneratedFunctionAlgebra.x ^ 6⌉₊ : ℕ) : ℝ)) GeneratedFunctionAlgebra.h q₀ (⌈GeneratedFunctionAlgebra.x ^ 6⌉₊ * GeneratedFunctionAlgebra.K) log_height_linear_family h_lt_329 h_loc_18767
    initial_index := log_scale_index_1 GeneratedFunctionAlgebra.x (GeneratedFunctionAlgebra.η / ((⌈GeneratedFunctionAlgebra.x ^ 6⌉₊ : ℕ) : ℝ)) q₀
    eta_eq_div := rfl
    beta_eq_exp := rfl
    ratio_le_beta := h_arg_8461
    beta_le := h_arg_2982
    weight_condition_1 := by
      refine h_loc_2028 _ h_arg_13752 h_arg_9731 (le_trans ?_ h_arg_8461) (le_trans h_arg_2982 (div_le_self h_ne_zero_919 (one_le_pow₀ h_le_4740)))
      refine div_le_div_of_nonneg_left h_ne_zero_919 (by positivity) ?_
      exact mul_le_mul_of_nonneg_left h_loc_14315 (Real.exp_pos 1).le
    beta_mul_time_le := h_loc_7925 _ (le_trans h_arg_2982 (div_le_self h_ne_zero_919 (one_le_pow₀ h_le_4740)))
    scale_eq_add := rfl
    cp := cp
    equivariant_residue_model := fun p => Classical.choose (h_loc_11945 p)
    supp := supp
    mem_supp := hmem
    β := galois_infinite_place GeneratedFunctionAlgebra.h GeneratedFunctionAlgebra.x q₀
    β_eq := rfl
    γ := h_arg_13372 * max GeneratedFunctionAlgebra.w.extension_set_of_finset 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))
    pl := fun p hp => {
      five_le_of_matrix_bound := h_le_2751 p hp
      pow_le := by
        rw [card_basis_eq_card_aut GeneratedFunctionAlgebra.w.toMaskedCoefficientBounds]
        refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _) h_arg_1836
        exact_mod_cast hleq p hp
      DifferentialGeneratingSystem := Classical.choose (exists_frobenius_lift_3 p)
      frob := Classical.choose_spec (exists_frobenius_lift_3 p)
      g := G p hp
      log_terms_le_fractional_powers := h_loc_21942 p hp
      scaled_weight_le_bound := h_loc_7925 _ h_le_5464
      filtration_mono := (invariant_eq_prod_one_sub_sq p hp).2.2.2.2.2.2.2.1
      exp_le_pow_mul_exp := (invariant_eq_prod_one_sub_sq p hp).2.2.2.2.2.2.2.2.1
      N₁ := logarithmic_cutoff_2 GeneratedFunctionAlgebra.x a
      m₁ := logarithmic_cutoff_1 GeneratedFunctionAlgebra.x a (p.1.P : ℕ)
      preserves_product_and_polynomial := logarithmic_scale_index GeneratedFunctionAlgebra.x a q₀ (p.1.P : ℕ)
      two_le_threshold := (invariant_eq_prod_one_sub_sq p hp).2.2.1
      one_le_initial_index := (invariant_eq_prod_one_sub_sq p hp).2.2.2.1
      first_index_le := (invariant_eq_prod_one_sub_sq p hp).2.2.2.2.1
      mul_eta_le := (invariant_eq_prod_one_sub_sq p hp).2.2.2.2.2.1
      relation_term_weight := (invariant_eq_prod_one_sub_sq p hp).2.2.2.2.2.2.1
      canonical_order_change_frame := rfl
      υ := logarithmic_scale_index_1 GeneratedFunctionAlgebra.sc.lo (p.1.P : ℕ)
      lower_scale_sq_le_prime_pow := by rw [h_loc_22453]; exact (prime_power_square_bounds h_le_1780 (by have := h_le_2751 p hp; omega)).1
      prime_pow_le := by rw [h_loc_22453]; exact (prime_power_square_bounds h_le_1780 (by have := h_le_2751 p hp; omega)).2
      γ := h_arg_13372 * max GeneratedFunctionAlgebra.w.extension_set_of_finset 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))
      gamma_pos_1 := by
        have h1 : (0 : ℝ) < max GeneratedFunctionAlgebra.w.extension_set_of_finset 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
        have h2 : (0 : ℝ) < sc'.T := by rw [hT']; exact h_lt_905
        have h3 : (0 : ℝ) < sc'.e := by rw [he'']; positivity
        have h4 : (0 : ℝ) < h_arg_13372 := by linarith
        positivity
      indep := ((Classical.choose_spec (h_loc_11945 p)) hp).2 }
    place_beta_eq := fun _ _ => rfl
    place_gamma_eq := fun _ _ => rfl
    local_parameter_eq_ceil_pow := fun _ _ => rfl
    prime_scale_eq_ceil := fun _ _ => rfl
    height_mul_le_exp := fun p hp => (invariant_eq_prod_one_sub_sq p hp).2.2.2.2.2.2.2.2.2.1
    prime_exp_bound := fun p hp => (invariant_eq_prod_one_sub_sq p hp).2.2.2.2.2.2.2.2.2.2
    local_affine_relations := fun p hp => ⟨by show h_arg_5990 ≤ h_arg_5990 + 8; omega,
      by show Z ^ h_arg_5990 ≤ sc'.T; rw [hT']; exact pow_le_pow_right₀ map_zeta_ratio (by omega),
      by
        show h_arg_13372 * max GeneratedFunctionAlgebra.w.extension_set_of_finset 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2)) ≤ (sc'.T ^ h_arg_5990)⁻¹
        rw [lie_bracket_eq_zero_of_ne, hT']; exact hγ⟩
    frobenius_scaled_sum_le := h_loc_9737
    r' := r'
    scale_product_le := by rw [mul_assoc]; exact h_lt_51
    q_lt_scale_product := by rw [mul_assoc]; exact h_loc_6796 }⟩

end ExtendedRiemannHypothesis_1
