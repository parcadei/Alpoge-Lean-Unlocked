module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ResidueMeasureOfGalois_M86618
public import P.SquareCornerBoundsTrans_M00314
public import P.WeightedSumLeOfMargin_M06181
public import P.UltrascaleSizeUpperBound_M17051
public import P.ExistsResidueCellWithMomentBounds_M18009
public import P.SquareCornerBoundsOfResidueCell_M94480
public import P.ConstantSquareCornerBounds_M88703
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.ExistsChartForParameterFiber_M97304
public import P.InvariantSiegelFamilyExt_M89178
public import P.SevenLeScale_M02033
public import P.FactorialPowLeExp_M35374

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.WeightedCardinality

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSpaces_1

open Classical

set_option maxHeartbeats 800000 in
theorem signed_pairing_family_estimate (hH : galois_field_measure_condition) (hT : ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_class_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
    ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (admissible_parameter_pair : ℕ) (D R o ε U δ : ℝ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → UltrascaleParameterBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → residue_family_bound η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ admissible_parameter_pair →
    (admissible_parameter_pair : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ S : UniformModulusBoxApproximation w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      ∃ ζ : ∀ α : σ₀ × Fin (r + 1), ResidueCellEstimate w sc q' ((root_enumeration_certificate_of_multiplicities r (g α.1) α.2).concatenate_intervals h η),
        (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) ∧
        SquareCornerBounds (residue_box_family r S.st.y q' (Real.toNNReal (2 / 5 * h)) admissible_parameter_pair) (Inv_100.wei_100 fun α => (ζ α).toInv_100)
          ((C * ε + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_arg_5104, hI⟩ := FiniteWeights_3.exists_uniform_ultrascale_threshold hH hT
  obtain ⟨h_arg_4546, hF⟩ := ResidueWeights_2.FiniteWeightSum.ultrascale_size_upper_bound hH
  obtain ⟨C₄, h_loc_13704, hK⟩ := NonnegativeLogBounds_1.finite_residue_family_estimate
  refine ⟨max (max h_arg_5104 h_arg_4546) 20, fun ce hce => ?_⟩
  have h_le_1902 : 20 ≤ ce := by omega
  obtain ⟨cF, hF⟩ := hF ce (by omega)
  refine ⟨2 * C₄, fun C hC A => ?_⟩
  obtain ⟨pre_100, hI⟩ := hI ce (by omega) (A + 1)
  obtain ⟨submodule_size_bound, hK⟩ := hK C (by linarith) ce
  refine ⟨max (max pre_100 cF) (max submodule_size_bound (⌈C⌉₊ + ⌈2 * |A|⌉₊ + 6000)), fun c hc => ?_⟩
  have h_mem_2316 : pre_100 ≤ c := by omega
  have hcF : cF ≤ c := by omega
  have h_le_8713 : submodule_size_bound ≤ c := by omega
  have h_loc_13642 : ⌈C⌉₊ + ⌈2 * |A|⌉₊ + 6000 ≤ c := by omega
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ admissible_parameter_pair D R o ε U δ hS hSt hr1 hrm hmn hlo_138 hlt_103 h_le_3447 hlo_172 hlq hq'
    h_le_5079 h_loc_10765 hε0 congruent_one_pow hD0 hD1 hR1 eva_108 h_le_1001 h_le_1058 hδ dedekind_valuation double_le_scaled_pow S
  have h_loc_4856 : C ≤ c := by
    have h1 : C ≤ ⌈C⌉₊ := Nat.le_ceil C
    have h2 : ((⌈C⌉₊ : ℕ) : ℝ) ≤ c := by exact_mod_cast (show ⌈C⌉₊ ≤ c by omega)
    linarith
  have h_loc_13737 : 2 * A + 2 ≤ c := by
    have h1 : 2 * |A| ≤ ⌈2 * |A|⌉₊ := Nat.le_ceil _
    have h2 : ((⌈2 * |A|⌉₊ : ℕ) : ℝ) + 6000 ≤ c := by
      exact_mod_cast (show ⌈2 * |A|⌉₊ + 6000 ≤ c by omega)
    have h3 : A ≤ |A| := le_abs_self A
    linarith
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : 1 ≤ sc.T := by linarith
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hSt.ge
  have h_le_3767 : 0 < Θ := by linarith
  have h_le_5806 : 1 ≤ Θ := by linarith
  have theta_pow_le_scale_1 : ∀ y : ℝ, y ≤ c → Θ ^ y ≤ sc.T := fun y hy =>
    (Real.rpow_le_rpow_of_exponent_le h_le_5806 hy).trans (by rw [Real.rpow_natCast]; exact hSt.pow_le)
  have hS2 : Θ ^ (3 : ℕ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Θ ^ ((c : ℝ) * (1 / 2000)) ≤ sc.T ^ (1 / 2000 : ℝ) := by
      rw [Real.rpow_mul h_le_3767.le, Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) hSt.pow_le (by norm_num)
    have h2 : (6000 : ℝ) ≤ c := by exact_mod_cast (show 6000 ≤ c by omega)
    calc Θ ^ (3 : ℕ) = Θ ^ (3 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ Θ ^ ((c : ℝ) * (1 / 2000)) := Real.rpow_le_rpow_of_exponent_le h_le_5806 (by linarith)
      _ ≤ _ := h1
  have hL : sc.T ^ (1 / 1000 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  generalize h_arg_7443 : sc.T ^ (1 / 2000 : ℝ) = paired_coordinate_locus_1 at hS2 hL
  have h_loc_3391 : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) h_loc_7234 3
  have h_loc_2429 : (10 : ℝ) ^ 6 ≤ paired_coordinate_locus_1 := h_loc_3391.trans hS2
  have h_le_7582 : Θ ≤ paired_coordinate_locus_1 := (le_self_pow₀ h_le_5806 (by norm_num)).trans hS2
  have h_loc_15390 : (10 : ℝ) ^ 6 * paired_coordinate_locus_1 ≤ paired_coordinate_locus_1 ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h_loc_2429 (by linarith)
  have h_le_2755 : 2 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hL]
    linarith
  have h_ne_zero_522 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_loc_7805 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_loc_22471 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := by
    refine ⟨?_, ?_, ?_⟩
    · calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) h_loc_7234 c
        _ ≤ sc.T := hSt.pow_le
    · linarith [hSt.log_growth_bound_1]
    · rw [hS.eval_fderiv_eq_sum, Real.rpow_neg adj_101.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 h_le_1902)

  have h_le_1561 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
  have log_height_linear_family : 0 < h := lt_of_lt_of_le (by positivity) (h_le_1561.trans hS.scale_pow_le_2)
  have polynomial_relation_iff : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_loc_22210 adj_101.le
  have h_loc_2794 : 100 * sc.T ≤ h := by linarith [hS.scale_pow_le_2]
  have hϖ : ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have h_lt_46 : 0 < Real.toNNReal (2 / 5 * h) := Real.toNNReal_pos.mpr (by positivity)
  have h_loc_7722 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) pol_110
  have h_le_1780 : 1 ≤ sc.lo := le_trans (one_le_pow₀ h_loc_7722) hS.lower_scale_ge
  have h_le_6454 : 1 ≤ sc.Y := h_le_1780.trans sc.lower_scale_le_height
  have h_loc_17531 : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q' :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_le_6454 (by omega)) (by positivity)) hq'
  have h_loc_12463 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have h_mem_1226 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_loc_10235 : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 := by
      have h3 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
      have h4 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 h4) (one_le_pow₀ pol_110)
    calc (q' : ℝ) = q' * 1 := by ring
      _ ≤ q' * (3 ^ r * (r + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := hlo_172
  have h_le_8304 : Real.log q' ≤ Real.log q := Real.log_le_log (by linarith) h_loc_10235
  have h_le_2673 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := hlq.trans h_loc_7805
  have h_le_5473 : Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := h_le_8304.trans h_le_2673
  have h_le_7809 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_le_846 : Real.log q ≤ sc.T := h_le_2673.trans h_ne_zero_522
  have h_le_4584 : Real.log q' ≤ sc.T := h_le_5473.trans h_ne_zero_522
  obtain ⟨Q, h_loc_22225⟩ : ∃ Q : ℕ, Q = q * ⌈sc.T⌉₊ ^ 10 := ⟨_, rfl⟩
  have h_ne_zero_322 : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr adj_101
  haveI : NeZero Q := ⟨by rw [h_loc_22225]; exact mul_ne_zero (NeZero.ne q) (pow_ne_zero _ h_ne_zero_322.ne')⟩
  have hc0 : (0 : ℝ) < ⌈sc.T⌉₊ := by exact_mod_cast h_ne_zero_322
  have h_loc_10484 : (Q : ℝ) = q * (⌈sc.T⌉₊ : ℝ) ^ 10 := by rw [h_loc_22225]; push_cast; ring
  have h_le_276 : sc.T ≤ (⌈sc.T⌉₊ : ℝ) := Nat.le_ceil _
  have h_loc_10608 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
    have := Nat.ceil_lt_add_one adj_101.le
    linarith
  have hQ : (q : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [h_loc_10484]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ adj_101.le h_le_276 10) (by linarith)
  have h_loc_20828 : (q' : ℝ) ≤ Q := by
    have : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ pol_110)
    linarith
  have h_le_3140 : 2 * sc.T ≤ sc.T ^ 2 := by linarith
  have h_loc_21374 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ 4000 * paired_coordinate_locus_1 := by
    have h1 := Real.log_le_rpow_div hc0.le (by norm_num : (0 : ℝ) < 1 / 4000)
    have h2 : (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) ≤ (sc.T ^ 2) ^ (1 / 4000 : ℝ) :=
      Real.rpow_le_rpow hc0.le (by linarith) (by norm_num)
    have h3 : (sc.T ^ 2) ^ (1 / 4000 : ℝ) = paired_coordinate_locus_1 := by
      rw [← h_arg_7443, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
      norm_num
    rw [h3] at h2
    have h4 : (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) / (1 / 4000) = 4000 * (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) := by ring
    linarith
  have h_loc_2990 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_loc_10484, Real.log_mul (by positivity) (by positivity), Real.log_pow, hL]
    push_cast
    linarith [h_loc_15390, hlq, h_le_7582, h_loc_21374, h_loc_2429]
  have h_le_5138 : Real.log Q ≤ sc.T := h_loc_2990.trans h_ne_zero_522
  have continuous_matrix_eq : 100 ≤ sc.G := by linarith [sc.cubic_splitting_bound]
  have h_le_6588 : h ≤ sc.G := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right log_height_linear_family.le pol_110
    have h2 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ h_loc_7722 (by omega)
    linarith [hS.bound_eq_trans]
  obtain ⟨R₀, h_arg_3195⟩ : ∃ R₀ : ℕ, R₀ = ⌈2 / 5 * h * sc.G ^ 2⌉₊ := ⟨_, rfl⟩
  have h_loc_12370 : 2 / 5 * h * sc.G ^ 2 ≤ R₀ := by rw [h_arg_3195]; exact Nat.le_ceil _
  have h_loc_688 : (R₀ : ℝ) ≤ sc.G ^ 4 := by
    have h1 : (R₀ : ℝ) < 2 / 5 * h * sc.G ^ 2 + 1 := by
      rw [h_arg_3195]
      exact Nat.ceil_lt_add_one (by positivity)
    have h2 : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      calc h * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right h_le_6588 (sq_nonneg _)
        _ = sc.G ^ 3 := by ring
    have h3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    have h4 : 2 * sc.G ^ 3 ≤ sc.G ^ 4 := by
      calc 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = sc.G ^ 4 := by ring
    linarith
  have h_le_5071 : 1 ≤ Fintype.card σ₀ := Fintype.card_pos_iff.mpr eva_108
  have h_loc_4634 : admissible_parameter_pair ≤ Fintype.card σ₀ * R₀ := by
    have h1 : Θ ^ C ≤ sc.G ^ 2 := by
      have h4 := theta_pow_le_scale_1 C h_loc_4856
      have h5 : sc.G ≤ sc.G ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      linarith [sc.cubic_splitting_bound]
    have h2 : (admissible_parameter_pair : ℝ) ≤ R₀ := by
      calc (admissible_parameter_pair : ℝ) ≤ 2 / 5 * h * Θ ^ C := h_loc_10765
        _ ≤ 2 / 5 * h * sc.G ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ R₀ := h_loc_12370
    have h3 : admissible_parameter_pair ≤ R₀ := by exact_mod_cast h2
    exact h3.trans (Nat.le_mul_of_pos_left R₀ h_le_5071)
  have h_loc_9743 : ∀ a, (RootEnumerationCertificate.exists_refined_invariant_approximation (g a)).AffineRelationSystem m 0 (integer_scale η) := fun a =>
    FiniteCardinality_1.exists_refined_affine_relation hlt_103 (fun k => hlo_138.1 a k) (fun k => hlo_138.2 a k)
  have h_loc_23208 : ∀ α : σ₀ × Fin (r + 1), (root_enumeration_certificate_of_multiplicities r (g α.1) α.2).AffineRelationSystem m 0 (integer_scale η) := fun α =>
    FiniteCardinality_1.affine_relation_root_enumeration hlt_103 hr1 (fun k => hlo_138.1 α.1 k) (fun k => hlo_138.2 α.1 k) α.2
  have hFc := hF c hcF Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q' hS hSt hmn h_loc_17531
  have J : ∀ a, w.InvariantPairApproximation sc q ((RootEnumerationCertificate.exists_refined_invariant_approximation (g a)).concatenate_intervals h η) := fun a =>
    Classical.choice ((hFc _ (h_loc_9743 a)).2 q h_loc_10235 h_le_846)
  have h_le_6736 : ∀ a, w.InvariantPairApproximation sc Q ((RootEnumerationCertificate.exists_refined_invariant_approximation (g a)).concatenate_intervals h η) := fun a =>
    Classical.choice ((hFc _ (h_loc_9743 a)).2 Q h_loc_20828 h_le_5138)
  have J₀ : ∀ α : σ₀ × Fin (r + 1), w.InvariantPairApproximation sc q' ((root_enumeration_certificate_of_multiplicities r (g α.1) α.2).concatenate_intervals h η) := fun α =>
    Classical.choice ((hFc _ (h_loc_23208 α)).2 q' le_rfl h_le_4584)
  have local_valuation_transfer_of_variable_family := FiniteCardinality_1.root_enumeration_log_bound S.st h_loc_22471 h_le_2673 hQ h_loc_2990 h_le_6736 J
  obtain ⟨even_height_reindex, heI⟩ : ∃ e : ℝ, e = ε * Real.sqrt (Fintype.card σ₀) + 2 / sc.T * Real.sqrt (Fintype.card σ₀) :=
    ⟨_, rfl⟩
  rw [← heI] at local_valuation_transfer_of_variable_family
  have h_le_4178 : 0 ≤ even_height_reindex := by
    rw [heI]
    exact add_nonneg (mul_nonneg hε0 (Real.sqrt_nonneg _))
      (mul_nonneg (div_nonneg (by norm_num) adj_101.le) (Real.sqrt_nonneg _))
  have hrows := FiniteCardinality_1.replicate_siegel_family_error_bound r h_le_4178 local_valuation_transfer_of_variable_family
  have h_loc_8932 : ∀ v : Option ℤ, ((ExtendedRiemannHypothesis_1.Filter.bounded_weighted_family_estimate v : ℝ≥0) : ℝ) ≤ 4 := by
    intro v
    rcases v with _ | u <;> simp [ExtendedRiemannHypothesis_1.Filter.bounded_weighted_family_estimate] <;> norm_num
  have h_ne_zero_1142 : 0 ≤ (r : ℝ) * Real.sqrt (r + 1) * even_height_reindex :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (Real.sqrt_nonneg _)) h_le_4178
  have outside_exceptional_primes : ∀ i : Fin 3, SquareCornerBounds (Inv_100.smul (ExtendedRiemannHypothesis_1.Filter.bounded_weighted_family_estimate (ExtendedRiemannHypothesis_1.Filter.marked_fiber_triple i))
        (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : σ₀ × Fin (r + 1) => q') (ExtendedRiemannHypothesis_1.Filter.marked_fiber_triple i) 0 (replicate_siegel_family r S.st.y)))
      (Inv_100.smul (ExtendedRiemannHypothesis_1.Filter.bounded_weighted_family_estimate (ExtendedRiemannHypothesis_1.Filter.marked_fiber_triple i))
        (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : σ₀ × Fin (r + 1) => q') (ExtendedRiemannHypothesis_1.Filter.marked_fiber_triple i) 0
          (replicate_siegel_family r (Inv_100.wei_100 fun a => (J a).toEquivariantApproximation.toInv_100))))
      (4 * (r * Real.sqrt (r + 1) * even_height_reindex)) := fun i =>
    square_corner_bounds_mono_1 (SquareCornerBounds.smul _ (complex_period_condition.square_corner_comparison (q' := fun _ : σ₀ × Fin (r + 1) => q') _ 0 hrows))
      (mul_le_mul_of_nonneg_right (h_loc_8932 _) h_ne_zero_1142)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have h_loc_21316 : U ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.rpow_nonneg adj_101.le (1 / 1000 : ℝ)
    linarith
  have h_loc_1031 := fun v => hK c h_le_8713 Θ B x w sc h η m r σ₀ g q q' admissible_parameter_pair D R o ε U δ hS hSt hr1 hrm hmn hlo_138 hlo_172 hlq
    h_le_5079 h_loc_10765 hD0 hD1 hR1 eva_108 h_le_1001 h_le_1058 hδ h_loc_21316 S v
  have h1 : SquareCornerBounds (ExtendedRiemannHypothesis_1.Filter.siegel_family_average (Real.toNNReal (2 / 5 * h)) admissible_parameter_pair fun v =>
        complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : σ₀ × Fin (r + 1) => q') v 0 (replicate_siegel_family r S.st.y))
      (ExtendedRiemannHypothesis_1.Filter.siegel_family_average (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : σ₀ × Fin (r + 1) => q') v 0 (replicate_siegel_family r S.st.y))
      (3 * (4 * (C₄ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + 4 / (2 / 5 * h))) := by
    have h0 := SquareCornerBounds.smul 3 (invariant_family_complexity ExtendedRiemannHypothesis_1.Filter.zero_one_two_injective exists_ad_nilpotent_eigenvector_of_row_pairings (by norm_num) h_lt_46 h_loc_4634
      (fun i => Inv_100.smul (ExtendedRiemannHypothesis_1.Filter.bounded_weighted_family_estimate (ExtendedRiemannHypothesis_1.Filter.marked_fiber_triple i))
        (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : σ₀ × Fin (r + 1) => q') (ExtendedRiemannHypothesis_1.Filter.marked_fiber_triple i) 0 (replicate_siegel_family r S.st.y)))
      (fun i => by rw [hϖ]; exact h_loc_1031 (ExtendedRiemannHypothesis_1.Filter.marked_fiber_triple i)))
    refine square_corner_bounds_mono_1 h0 (le_of_eq ?_)
    rw [hϖ]
    norm_num
  have h2 : SquareCornerBounds (ExtendedRiemannHypothesis_1.Filter.siegel_family_average (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : σ₀ × Fin (r + 1) => q') v 0 (replicate_siegel_family r S.st.y))
      (ExtendedRiemannHypothesis_1.Filter.siegel_family_average (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : σ₀ × Fin (r + 1) => q') v 0 (replicate_siegel_family r (Inv_100.wei_100 fun a => (J a).toEquivariantApproximation.toInv_100)))
      (3 * (4 * (r * Real.sqrt (r + 1) * even_height_reindex) + 2 / (2 / 5 * h))) := by
    have h0 := SquareCornerBounds.smul 3 (SquareCornerBounds.has_100 ExtendedRiemannHypothesis_1.Filter.zero_one_two_injective exists_ad_nilpotent_eigenvector_of_row_pairings (by norm_num) h_lt_46 (Fintype.card σ₀ * R₀) outside_exceptional_primes)
    refine square_corner_bounds_mono_1 h0 (le_of_eq ?_)
    rw [hϖ]
    norm_num
  have h3 := hI c h_mem_2316 Θ B x w sc h η m r σ₀ g hS hSt hr1 hrm hmn hlo_138 h_loc_22471 eva_108 q q' hlo_172 h_le_7809 hq' J J₀ R₀
    h_loc_12370 h_loc_688
  have hch := valuation_sub_mul_lt_of_close h1 (valuation_sub_mul_lt_of_close h2 h3)
  have hr0 : (10 * (r : ℝ≥0)) ≠ 0 := by
    have : (0 : ℝ≥0) < r := by exact_mod_cast hr1
    positivity
  have eval2_smul_of_is_homogeneous := SquareCornerBounds.smul (10 * r : ℝ≥0)⁻¹ hch
  rw [FiniteCardinality_1.invariant_family_smul_smul, inv_mul_cancel₀ hr0, FiniteCardinality_1.invariant_family_one_smul] at eval2_smul_of_is_homogeneous
  have hζ : ∀ α : σ₀ × Fin (r + 1), ∃ ζ : ResidueCellEstimate w sc q' ((root_enumeration_certificate_of_multiplicities r (g α.1) α.2).concatenate_intervals h η),
      ζ.toInv_100 = (J₀ α).toEquivariantApproximation.toInv_100 ∧ prime_power_residue_family_condition.ResidueMomentBounds ζ := fun α => prime_power_residue_family_condition.exists_residue_cell_with_moment_bounds h_loc_22471 h_le_5473 (J₀ α)
  choose ζ h_loc_16819 h_le_1503 using hζ
  refine ⟨ζ, h_le_1503, ?_⟩
  have hpi : (Inv_100.wei_100 fun α => (ζ α).toInv_100) = Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100 := by
    congr 1
    funext α
    exact h_loc_16819 α
  rw [hpi]
  refine square_corner_bounds_mono_1 eval2_smul_of_is_homogeneous ?_
  have hM : Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) =
      Real.sqrt (Fintype.card σ₀) * Real.sqrt ((r : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact Real.sqrt_mul (Nat.cast_nonneg _) _
  have hs1 : 1 ≤ Real.sqrt (Fintype.card σ₀ : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast h_le_5071)
  have mem_base_of_mem_dvr_localizations : 1 ≤ Real.sqrt ((r : ℝ) + 1) := Real.one_le_sqrt.mpr (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  have h_le_6257 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hu : sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_mem_1886 : 1 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_2889 : 1 / h ≤ sc.T ^ (-(1 / 2 : ℝ)) :=
    le_trans (one_div_le_one_div_of_le adj_101 (by linarith)) h_mem_1886
  have h_loc_9201 : 0 < Θ ^ A := Real.rpow_pos_of_pos h_le_3767 A
  have hA2 : Θ ^ (A + 1) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have h5 := Real.rpow_le_rpow (by positivity) (theta_pow_le_scale_1 _ h_loc_13737) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_mul h_le_3767.le, show (2 * A + 2) * (1 / 2 : ℝ) = A + 1 by ring] at h5
  have complex_derivative_eq : Θ ^ (A + 1) = Θ ^ A * Θ := by rw [Real.rpow_add h_le_3767, Real.rpow_one]
  have matrix_differential_eq : 100 * Θ ^ A ≤ sc.T ^ (1 / 2 : ℝ) := by
    have h5 : 100 * Θ ^ A ≤ Θ ^ A * Θ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h_loc_7234 h_loc_9201.le
    linarith
  have hτ : 100 * sc.T ^ (-(1 / 2 : ℝ)) ≤ Θ ^ (-A) := by
    rw [Real.rpow_neg adj_101.le, Real.rpow_neg h_le_3767.le]
    have continuous_matrix_eq_2 : 0 < sc.T ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos adj_101 _
    calc 100 * (sc.T ^ (1 / 2 : ℝ))⁻¹ = 100 / sc.T ^ (1 / 2 : ℝ) := by ring
      _ ≤ 100 / (100 * Θ ^ A) := div_le_div_of_nonneg_left (by norm_num) (by positivity) matrix_differential_eq
      _ = (Θ ^ A)⁻¹ := by field_simp
  have hv₁ : 100 * Θ ^ (-(A + 1)) ≤ Θ ^ (-A) := by
    rw [show -(A + 1) = -A + (-1) by ring, Real.rpow_add h_le_3767, Real.rpow_neg_one]
    have h5 : Θ⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_loc_7234
    have abv_100 : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos h_le_3767 _
    have h7 : Θ ^ (-A) * Θ⁻¹ ≤ Θ ^ (-A) * (100 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h5 abv_100.le
    linarith
  have h_ne_zero_528 : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos h_le_3767 _).le
  have key := FiniteCardinality_1.fac_100 (r := (r : ℝ)) (C := C) (C₄ := C₄) (ε := ε) (o := o) (h := h) (T := sc.T)
    (s := Real.sqrt (Fintype.card σ₀)) (t := Real.sqrt ((r : ℝ) + 1)) (u := sc.T ^ (-(9 / 10 : ℝ)))
    (v := Θ ^ (-A)) (v₁ := Θ ^ (-(A + 1))) (τ := sc.T ^ (-(1 / 2 : ℝ))) h_le_6257 h_loc_13704 (by linarith) hε0 h_le_1001 hs1 mem_base_of_mem_dvr_localizations
    adj_101 log_height_linear_family hu h_mem_1886 h_le_2889 hτ hv₁ h_ne_zero_528
  have hcoe : (((10 * (r : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) = (10 * (r : ℝ))⁻¹ := by push_cast; ring
  rw [hcoe, hM, heI]
  refine le_trans (le_of_eq ?_) key
  ring

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.WeightedCardinality
