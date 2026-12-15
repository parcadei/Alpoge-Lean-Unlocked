module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ResidueMeasureOfGalois_M86618
public import P.CombineResidueCoordinatesBijective_M33401
public import P.SiegelUniformizationFstOfProd_M67785
public import P.GaloisResidueScaleEstimate_M14285
public import P.AffineRelationRootEnumeration_M32336

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.WeightedCardinality

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

theorem le_rpow_of_large_power {Θ T : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (hc : 1000 ≤ c) (ten_101 : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  have hc' : (1000 : ℝ) ≤ c := by exact_mod_cast hc
  calc Θ = Θ ^ (1 : ℝ) := (Real.rpow_one Θ).symm
    _ ≤ Θ ^ ((c : ℝ) * (1 / 1000)) := Real.rpow_le_rpow_of_exponent_le hΘ (by linarith)
    _ = (Θ ^ c) ^ (1 / 1000 : ℝ) := by rw [Real.rpow_mul h0, Real.rpow_natCast]
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (pow_nonneg h0 c) ten_101 (by norm_num)

theorem inv_cbrt_le_inv_power {Θ T a : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (ten_101 : Θ ^ c ≤ T) (ha : 3 * a ≤ c) :
    T ^ (-(1 / 3 : ℝ)) ≤ Θ ^ (-a) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  have hpos : 0 < Θ ^ ((c : ℝ) * (1 / 3)) := Real.rpow_pos_of_pos (by linarith) _
  have hle : Θ ^ ((c : ℝ) * (1 / 3)) ≤ T ^ (1 / 3 : ℝ) := by
    rw [Real.rpow_mul h0, Real.rpow_natCast]
    exact Real.rpow_le_rpow (pow_nonneg h0 c) ten_101 (by norm_num)
  have adj_101 : 0 ≤ T := le_trans (pow_nonneg h0 c) ten_101
  calc T ^ (-(1 / 3 : ℝ)) = (T ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg adj_101 _
    _ ≤ (Θ ^ ((c : ℝ) * (1 / 3)))⁻¹ := inv_anti₀ hpos hle
    _ = Θ ^ (-((c : ℝ) * (1 / 3))) := (Real.rpow_neg h0 _).symm
    _ ≤ Θ ^ (-a) := Real.rpow_le_rpow_of_exponent_le hΘ (by linarith)

theorem ultrascale_bounds_of_extended_riemann_hypothesis (hH : galois_field_measure_condition) (hT : ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_class_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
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
      prime_power_residue_family_condition.siegel_scale_bounds sc (fun α : σ₀ × Fin (r + 1) => (root_enumeration_certificate_of_multiplicities r (g α.1) α.2).concatenate_intervals h η)
        (residue_box_family r S.st.y q' (Real.toNNReal (2 / 5 * h)) admissible_parameter_pair) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
        (C * δ + C * r ^ 2 * o + Θ ^ (-A)) := by
  obtain ⟨h_arg_11158, hU⟩ := FiniteWeights_5.galois_residue_scale_estimate hH hT
  refine ⟨max h_arg_11158 20, fun ce hce => ?_⟩
  obtain ⟨h_arg_6236, hU⟩ := hU ce (le_of_max_le_left hce)
  obtain ⟨block_matrix_complexity_bound, hE⟩ := FiniteWeights_5.exists_ultrascale_parameter_threshold hH ce
  refine ⟨max h_arg_6236 0, fun C hC A => ?_⟩
  obtain ⟨h_loc_11205, hU⟩ := hU C (le_of_max_le_left hC) (A + 1)
  refine ⟨max (max h_loc_11205 block_matrix_complexity_bound) (2500 + ⌈3 * |A| + 3⌉₊), fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ admissible_parameter_pair D R o ε U δ h_loc_24702 h_loc_22189 h1r hrm hmn hlo_138 hlt_103 h_le_3447 hlo_172 hlq hq' h_le_5079 h_loc_10765
    hε0 congruent_one_pow hD0 hD1 hR1 eva_108 h_le_1001 h_le_1058 prime_bound_le dedekind_valuation double_le_scaled_pow S
  have analytic_geometry : 0 ≤ C := le_trans (le_max_right _ _) hC
  have hcU : h_loc_11205 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have h_loc_15537 : block_matrix_complexity_bound ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hle_103 : 2500 + ⌈3 * |A| + 3⌉₊ ≤ c := le_trans (le_max_right _ _) hc
  have h_le_5810 : 2500 ≤ c := le_trans (Nat.le_add_right _ _) hle_103
  have h_loc_24499 : 3 * |A| + 3 ≤ (c : ℝ) := by
    have h1 : (3 * |A| + 3 : ℝ) ≤ (⌈3 * |A| + 3⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((2500 + ⌈3 * |A| + 3⌉₊ : ℕ) : ℝ) ≤ c := by exact_mod_cast hle_103
    push_cast at h2
    linarith
  have h_le_1902 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  have h_loc_7234 : 100 ≤ Θ := h_loc_22189.ge
  have h_le_5806 : 1 ≤ Θ := by linarith
  have ten_101 : Θ ^ c ≤ sc.T := h_loc_22189.pow_le
  have theta_pow_le_scale_1 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_le_5806 (by omega)) ten_101
  have pol_110 : 1 ≤ sc.T := by linarith
  have adj_101 : 0 < sc.T := by linarith
  have h_le_4036 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := le_rpow_of_large_power h_le_5806 (by omega) ten_101
  have hTi : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := by
    refine ⟨?_, le_trans h_loc_22189.log_growth_bound_1 h_le_4036, ?_⟩
    · calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := by rw [show (5000 : ℕ) = 2 * 2500 by norm_num, pow_mul]; norm_num
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) h_loc_7234 _
        _ ≤ Θ ^ c := pow_le_pow_right₀ h_le_5806 h_le_5810
        _ ≤ sc.T := ten_101
    · rw [h_loc_24702.eval_fderiv_eq_sum, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg adj_101.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 h_le_1902)
  have hσ : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans h_loc_22189.names h_le_4036
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_5194 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  intro Q _ hQq h_loc_16921 J
  have h_loc_17548 : ∀ α, (q' : ℝ) * sc.T ^ 10 ≤ Q α := hQq
  haveI : Nonempty (σ₀ × Fin (r + 1)) := by
    obtain ⟨a⟩ := eva_108
    exact ⟨(a, 0)⟩
  obtain ⟨α₀, -, hα₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty Q
  set K : ℕ := ⌈sc.T ^ 4⌉₊ with hK
  have integral_base_eq : sc.T ^ 4 ≤ (K : ℝ) := Nat.le_ceil _
  have hK2 : (K : ℝ) ≤ 2 * sc.T ^ 4 := by
    have := Nat.ceil_lt_add_one (pow_nonneg adj_101.le 4)
    have h1 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ pol_110
    rw [← hK] at this
    linarith
  have hK1 : (1 : ℝ) ≤ K := le_trans (one_le_pow₀ pol_110) integral_base_eq
  set Q₀ : ℕ := Finset.univ.sup Q * K with h_monic_37
  have h_loc_7877 : (0 : ℝ) < Q α₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α₀))
  have h_loc_19217 : (Q₀ : ℝ) = Q α₀ * K := by rw [h_monic_37, hα₀]; push_cast; ring
  have h_loc_11608 : (Q α₀ : ℝ) ≤ Q₀ := by rw [h_loc_19217]; nlinarith
  have h_lt_460 : (0 : ℝ) < Q₀ := lt_of_lt_of_le h_loc_7877 h_loc_11608
  haveI : NeZero Q₀ := ⟨by
    intro h0
    rw [h0] at h_lt_460
    simp at h_lt_460⟩
  have h_mem_608 : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ := by
    intro α
    have h1 : Q α ≤ Finset.univ.sup Q := Finset.le_sup (Finset.mem_univ α)
    have h2 : (Q α : ℝ) ≤ Q α₀ := by rw [← hα₀]; exact_mod_cast h1
    rw [h_loc_19217]
    exact mul_le_mul h2 integral_base_eq (pow_nonneg adj_101.le 4) h_loc_7877.le
  have h_le_8335 : Real.log Q₀ ≤ U - C * sc.n - c * Real.log sc.T + 5 * Real.log sc.T := by
    rw [h_loc_19217, Real.log_mul h_loc_7877.ne' (by linarith)]
    have h1 := (h_loc_16921 α₀).2
    have h2 : Real.log (K : ℝ) ≤ Real.log (2 * sc.T ^ 4) := Real.log_le_log (by linarith) hK2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  have h_le_7233 : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : 0 ≤ C * sc.n := mul_nonneg analytic_geometry (Nat.cast_nonneg _)
    have h2 : (5 : ℝ) ≤ c := by
      have : (2500 : ℝ) ≤ c := by exact_mod_cast h_le_5810
      linarith
    have h3 : 5 * Real.log sc.T ≤ c * Real.log sc.T := mul_le_mul_of_nonneg_right h2 h_loc_3903
    have h4 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg adj_101.le _
    linarith
  have h_loc_1881 : (q' : ℝ) * sc.T ^ 10 ≤ Q₀ := le_trans (h_loc_17548 α₀) h_loc_11608
  have h_le_7031 : 3 * sc.n * Real.log sc.Y ≤ Real.log Q₀ :=
    le_trans (h_loc_16921 α₀).1 (Real.log_le_log h_loc_7877 h_loc_11608)
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have h_ne_zero_1227 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have h_le_8338 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ := by
    exact le_trans hq' (le_trans (le_mul_of_one_le_right h_ne_zero_1227 h_ne_zero_1243) h_loc_1881)
  obtain ⟨J₀⟩ := hE c h_loc_15537 Θ B x w sc h η m r σ₀ g h_loc_24702 h_loc_22189 h1r hrm hmn hlo_138 hlt_103 h_le_3447 hTi Q₀ h_le_8338 h_le_7233
  have h₀ := hU c hcU Θ B x w sc h η m r σ₀ g q q' admissible_parameter_pair D R o ε U δ h_loc_24702 h_loc_22189 h1r hrm hmn hlo_138 hlt_103 h_le_3447 hlo_172 hlq hq'
    h_le_5079 h_loc_10765 hε0 congruent_one_pow hD0 hD1 hR1 eva_108 h_le_1001 h_le_1058 prime_bound_le dedekind_valuation double_le_scaled_pow hTi S Q₀ h_loc_1881 h_le_7031 h_le_8335 J₀
  have hq4 : ∀ α, ((fun _ : σ₀ × Fin (r + 1) => q') α : ℝ) * sc.T ^ 4 ≤ Q α := by
    intro α
    have h1 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_left h1 h_ne_zero_1227) (h_loc_17548 α)
  have hd := prime_power_residue_family_condition.comparison_of_bijective_action (Q₀ := fun _ : σ₀ × Fin (r + 1) => Q₀) (Q := Q) hTi hσ
    (residue_box_family r S.st.y q' (Real.toNNReal (2 / 5 * h)) admissible_parameter_pair) (fun _ => h_le_7233) J₀ h₀ hq4 (fun α => h_mem_608 α) J
  refine FiniteIndexData.family_le_mono hd ?_
  have he : prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ Θ ^ (-(A + 1)) := by
    have : prime_power_residue_family_condition.neg_mul_error_bound sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by simp [prime_power_residue_family_condition.neg_mul_error_bound]
    rw [this]
    exact inv_cbrt_le_inv_power h_le_5806 ten_101 (by have := le_abs_self A; linarith)
  have hA : Θ ^ (-(A + 1)) ≤ Θ ^ (-A) / 100 := by
    rw [show -(A + 1) = -A + -1 by ring, Real.rpow_add (by linarith), Real.rpow_neg_one]
    have h1 : 0 ≤ Θ ^ (-A) := Real.rpow_nonneg (by linarith) _
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h_loc_7234) h1
  have hs : 0 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
  have h1 : 0 ≤ Θ ^ (-A) := Real.rpow_nonneg (by linarith) _
  exact mul_le_mul_of_nonneg_right (by linarith) hs

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.WeightedCardinality
