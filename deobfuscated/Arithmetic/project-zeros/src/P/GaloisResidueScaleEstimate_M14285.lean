module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ResidueMeasureOfGalois_M86618
public import P.SiegelUniformizationFstOfProd_M67785
public import P.AffineRelationAtIntegerScale_M09613
public import P.GaloisResidueRankEstimate_M59781
public import P.SquareCornerBoundsTrans_M00314

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteWeights_5

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

theorem valuation_derivation_change_le {r : ℕ} {C δ o Θ A s : ℝ} (h1r : 1 ≤ r) (analytic_geometry : 1 ≤ C) (prime_bound_le : 0 ≤ δ) (h_le_1001 : 0 ≤ o)
    (h_loc_7234 : 100 ≤ Θ) (hs : 0 ≤ s) :
    (10 * r : ℝ)⁻¹ * ((C * r * δ + C * r ^ 2 * o + Θ ^ (-(A + 1))) * s + 2 * (Θ ^ (-(A + 1)) * s)) + 2 * 0 ≤
      (C * δ + C * r ^ 2 * o + Θ ^ (-A)) * s := by
  have h_le_3767 : (0 : ℝ) < Θ := lt_of_lt_of_le (by norm_num) h_loc_7234
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h1r
  have hA : Θ ^ (-(A + 1)) ≤ Θ ^ (-A) / 100 := by
    rw [show -(A + 1) = -A + -1 by ring, Real.rpow_add h_le_3767, Real.rpow_neg_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h_loc_7234) (Real.rpow_pos_of_pos h_le_3767 _).le
  have h_loc_15843 : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos h_le_3767 _).le
  have hp : 0 ≤ Θ ^ (-A) := (Real.rpow_pos_of_pos h_le_3767 _).le
  have h_le_3348 : 0 ≤ (10 * r : ℝ)⁻¹ := by positivity
  have h_loc_15905 : (10 * r : ℝ)⁻¹ ≤ 1 / 10 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  have exists_root_action_scalar : (10 * r : ℝ)⁻¹ * (C * r * δ) ≤ C * δ := by
    have : (10 * r : ℝ)⁻¹ * (C * r * δ) = C * δ / 10 := by field_simp
    rw [this]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C) prime_bound_le]
  have grading_compatibility_of_conjugation : (10 * r : ℝ)⁻¹ * (C * r ^ 2 * o) ≤ C * r ^ 2 * o := by
    have hp2 : 0 ≤ C * r ^ 2 * o := by positivity
    nlinarith
  have h_le_516 : (10 * r : ℝ)⁻¹ * (3 * Θ ^ (-(A + 1))) ≤ Θ ^ (-A) := by nlinarith
  have e1 : (10 * r : ℝ)⁻¹ * ((C * r * δ + C * r ^ 2 * o + Θ ^ (-(A + 1))) * s + 2 * (Θ ^ (-(A + 1)) * s)) +
      2 * 0 = ((10 * r : ℝ)⁻¹ * (C * r * δ) + (10 * r : ℝ)⁻¹ * (C * r ^ 2 * o) +
        (10 * r : ℝ)⁻¹ * (3 * Θ ^ (-(A + 1)))) * s := by ring
  rw [e1]
  exact mul_le_mul_of_nonneg_right (by linarith) hs

theorem galois_residue_scale_estimate (hH : galois_field_measure_condition) (hT : ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_class_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (admissible_parameter_pair : ℕ) (D R o ε U δ : ℝ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → UltrascaleParameterBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → residue_family_bound η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ admissible_parameter_pair →
    (admissible_parameter_pair : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc →
    ∀ S : UniformModulusBoxApproximation w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ : ℕ) [NeZero Q₀], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₀ →
      Real.log Q₀ ≤ U - C * sc.n - c * Real.log sc.T + 5 * Real.log sc.T →
    ∀ J₀ : ∀ α : σ₀ × Fin (r + 1), w.InvariantPairApproximation sc Q₀ ((root_enumeration_certificate_of_multiplicities r (g α.1) α.2).concatenate_intervals h η),
      Le (combine_residue_families_1 (Q := fun _ : σ₀ × Fin (r + 1) => Q₀) (q := fun _ => q'))
        (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100)
        (residue_box_family r S.st.y q' (Real.toNNReal (2 / 5 * h)) admissible_parameter_pair)
        ((C * δ + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_arg_2814, hP0⟩ := FiniteWeights_3.finite_affine_approximation hH
  obtain ⟨h_loc_18659, h_loc_13041⟩ := FiniteWeights_3.galois_residue_rank_estimate hH hT
  obtain ⟨h_arg_9414, hId⟩ := FiniteWeights_3.exists_uniform_ultrascale_threshold hH hT
  refine ⟨max h_arg_2814 (max h_loc_18659 h_arg_9414), fun ce hce => ?_⟩
  have h_le_100 : h_arg_2814 ≤ ce := le_trans (le_max_left _ _) hce
  have h_le_4144 : h_loc_18659 ≤ ce := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce
  have h_le_4867 : h_arg_9414 ≤ ce := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce
  obtain ⟨C1, hP0⟩ := hP0 ce h_le_100
  obtain ⟨card_common_zeros_le_of_not_dvd, h_loc_13041⟩ := h_loc_13041 ce h_le_4144
  refine ⟨max C1 (max card_common_zeros_le_of_not_dvd 1), fun C hC A => ?_⟩
  have integral_finset : C1 ≤ C := le_trans (le_max_left _ _) hC
  have finite_group_eq : card_common_zeros_le_of_not_dvd ≤ C := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hC
  have analytic_geometry : (1 : ℝ) ≤ C := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hC
  obtain ⟨c1, hP0⟩ := hP0 C integral_finset
  obtain ⟨c2, h_loc_13041⟩ := h_loc_13041 C finite_group_eq (A + 1)
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, hId⟩ := hId ce h_le_4867 (A + 1)
  refine ⟨max c1 (max c2 (max curve_point_vanishing_of_fiber_hypotheses 3000)), fun c hc => ?_⟩
  have hc1 : c1 ≤ c := le_trans (le_max_left _ _) hc
  have nor_101 : c2 ≤ c := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hc
  have hc3 : curve_point_vanishing_of_fiber_hypotheses ≤ c := le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hc
  have hlo_110 : 3000 ≤ c := le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hc
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ admissible_parameter_pair D R o ε U δ h_loc_24702 h_loc_22189 h1r hrm hmn hlo_138 hlt_103 h_le_3447 h_loc_18293 hlq hq'
    h_le_5079 h_loc_10765 hε0 congruent_one_pow hD0 hD1 hR1 eva_108 h_le_1001 h_le_1058 prime_bound_le dedekind_valuation double_le_scaled_pow h_loc_22471 S Q₀ _ h_monic_37 h_arg_4742 h_arg_8417 J₀
  obtain ⟨Q₁, h_arg_6152, h_arg_3096, h_arg_7414, h_arg_10518, h_arg_11883, h_arg_6440, ⟨J⟩⟩ := hP0 c hc1 Θ B x w sc h η m r σ₀ g q q' U h_loc_24702
    h_loc_22189 h1r hrm hmn hlo_138 hlq hq' dedekind_valuation double_le_scaled_pow h_loc_22471 Q₀ h_monic_37 h_arg_4742 h_arg_8417
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_thirtieth_power
  have h_le_3732 : sc.T ≤ h := le_trans (le_self_pow₀ pol_110 (by omega)) h_loc_24702.scale_pow_le_2
  have log_height_linear_family : 0 < h := lt_of_lt_of_le adj_101 h_le_3732
  have continuous_matrix_eq : h ≤ sc.G := by
    have h_loc_16353 : (1 : ℝ) ≤ h * sc.T := by nlinarith
    calc h ≤ h * sc.T := le_mul_of_one_le_right log_height_linear_family.le pol_110
      _ ≤ (h * sc.T) ^ c := le_self_pow₀ h_loc_16353 (by omega)
      _ ≤ sc.G := h_loc_24702.bound_eq_trans
  have hne_106 : 0 < sc.G := lt_of_lt_of_le log_height_linear_family continuous_matrix_eq
  set R' : ℕ := ⌈2 / 5 * h * sc.G ^ 2⌉₊ with h_arg_9986
  have h_le_2760 : 2 / 5 * h * sc.G ^ 2 ≤ R' := Nat.le_ceil _
  have h_loc_1580 : (R' : ℝ) ≤ sc.G ^ 4 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 / 5 * h * sc.G ^ 2 by positivity)
    have h_le_50 : (100 : ℝ) ≤ sc.G := le_trans sc.hundred_le_thirtieth_power (h_le_3732.trans continuous_matrix_eq)
    have h2 : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      calc h * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right continuous_matrix_eq (by positivity)
        _ = sc.G ^ 3 := by ring
    have h3 : 2 * sc.G ^ 3 ≤ sc.G ^ 4 := by
      calc 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = sc.G ^ 4 := by ring
    have h4 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have h_le_8687 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ :=
    hq'.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ pol_110)) h_monic_37)
  have hle := h_loc_13041 c nor_101 Θ B x w sc h η m r σ₀ g q q' admissible_parameter_pair D R o ε U δ h_loc_24702 h_loc_22189 h1r hrm hmn hlo_138 hlt_103 h_le_3447 h_loc_18293 hlq
    hq' h_le_5079 h_loc_10765 hε0 congruent_one_pow hD0 hD1 hR1 eva_108 h_le_1001 h_le_1058 prime_bound_le dedekind_valuation double_le_scaled_pow h_loc_22471 S Q₀ Q₁ h_monic_37 h_arg_3096 h_arg_7414 h_arg_10518 h_arg_11883
    h_arg_6440 J R' h_le_2760 h_loc_1580
  have h_loc_19040 := hId c hc3 Θ B x w sc h η m r σ₀ g h_loc_24702 h_loc_22189 h1r hrm hmn hlo_138 h_loc_22471 eva_108 Q₁ Q₀ h_arg_7414 h_arg_6440
    h_le_8687 J J₀ R' h_le_2760 h_loc_1580
  have h1 := action_bound_of_square_error hle h_loc_19040
  have h2 := le_smul h1 (10 * r : ℝ≥0)⁻¹
  have hr0 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast h1r
    positivity
  have h3 : SquareCornerBounds (((Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100).smul (10 * r : ℝ≥0)).smul (10 * r : ℝ≥0)⁻¹)
      (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100) 0 := by
    intro X hX
    show dist ((10 * r : ℝ≥0)⁻¹ • ((10 * r : ℝ≥0) • _)) _ ≤ 0
    rw [smul_smul, inv_mul_cancel₀ hr0, one_smul, dist_self]
  have h4 := action_bound_of_square_error h2 h3
  refine family_le_mono h4 ?_
  have hinv : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (10 * r : ℝ)⁻¹ := by push_cast; ring
  rw [hinv]
  exact valuation_derivation_change_le h1r analytic_geometry prime_bound_le h_le_1001 h_loc_22189.ge (Real.sqrt_nonneg _)

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteWeights_5
