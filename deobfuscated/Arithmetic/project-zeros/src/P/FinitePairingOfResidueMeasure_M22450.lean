module
public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ResidueMeasureOfGalois_M86618
public import P.FiniteWeightFamilyEstimate_M02184
public import P.UniformPairingOfResidueMeasure_M46409
public import P.ExistsResidueScaleConstants_M73803
public import P.UltrascalePowerBoundsMono_M20950
public import P.SumRangeEqOfVanish_M95124
public import P.ResidueConditionMono_M52460
public import P.ExistsRefinedAffineRelation_M64490
public import P.WtNonneg_M99748
public import P.SeparatedScaleBounds_M23067
public import P.AnalyticMatrixBoundsMono_M00916
public import P.SiegelUniformizationFstOfProd_M67785
public import P.ExpIntegerScaleMulLeTwo_M31492

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicWeightBounds

open Classical

set_option maxHeartbeats 800000 in
theorem finite_pairing_of_residue_measure (hH : galois_field_measure_condition) (hT : ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_class_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
    ∀ A : ℝ, 0 ≤ A → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m r : ℕ) (G : Type) [Fintype G] [DecidableEq G]
      (κ : ℕ) (g : G × Fin κ → ℤ → ℕ) (ε₁ : ℝ) (side eq e₁ : ℕ) (D R o ε U δ X : ℝ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → 1 ≤ x → UltrascaleParameterBounds c Θ sc h η (Fintype.card (G × Fin κ)) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 → C ≤ Θ →
    1 ≤ r → r ≤ m → (m : ℝ) ≤ sc.n → residue_family_bound η m g → Nonempty G →
    0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ → κ = ⌈ε₁⁻¹ ^ 2⌉₊ →
    side ≤ eq + 4 * sc.n → (2 : ℝ) ^ eq * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ 2 ^ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ eq →
    (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * sc.T ^ (2 * c) ≤ 2 ^ eq →
    (C / ε₁) ^ (2 * r) * sc.T ^ c ≤ 2 ^ e₁ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ 2 ^ e₁ →
    1 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * sc.T → 0 ≤ X →
    D ≤ h * (∑ α, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (g α)) η m 0 (integer_scale η)) * (side * Real.log 2) +
      h * Fintype.card (G × Fin κ) * X →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ ε → ε ≤ 1 → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    UniformModulusBoxApproximation w sc h η (G × Fin κ) g (2 ^ side) D R o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (RationalBoxApproximation_1 w sc h η ((G × Fin κ) × Fin (r + 1)) (2 ^ eq) (2 ^ e₁)
      (fun α => root_enumeration_certificate_of_multiplicities r (g α.1) α.2) (fun α => root_enumeration_1 r η ⌊Real.log ε₁ / η⌋ α.2) (1 / 2) (1 / 2)
      (h * (∑ α : (G × Fin κ) × Fin (r + 1), RootEnumerationCertificate.wt (root_enumeration_certificate_of_multiplicities r (g α.1) α.2) η m 0 (integer_scale η)) *
          (eq * Real.log 2) +
        C * h * Fintype.card ((G × Fin κ) × Fin (r + 1)) * (X + sc.n ^ 2))
      (Θ ^ C) (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ)))
      (C * Real.sqrt ((m + 1) * Fintype.card ((G × Fin κ) × Fin (r + 1))))
      (C * ε + C * r ^ 2 * o + Θ ^ (-A)) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
      (C * δ + C * r ^ 2 * o + Θ ^ (-A)) (C * r ^ 3 * Real.sqrt ε₁ + C * r ^ 2 * o + prime_power_residue_family_condition.neg_mul_error_bound sc 9)
      (sc.T ^ (1 / 1000 : ℝ)) 100 (C / sc.T)) := by
  obtain ⟨h_arg_14243, C₂, h_arg_553, hK2⟩ := finite_weight_family_estimate hH
  obtain ⟨h_arg_10857, h_loc_1336⟩ := uniform_pairing_of_residue_measure hH hT
  obtain ⟨h_arg_10018, polynomial_extension⟩ := exists_residue_scale_constants hH hT
  refine ⟨max h_arg_14243 (max h_arg_10857 h_arg_10018), fun ce hce => ?_⟩
  have h_le_7733 : h_arg_14243 ≤ ce := le_trans (le_max_left _ _) hce
  have h_le_2908 : h_arg_10857 ≤ ce := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce
  have h_le_7009 : h_arg_10018 ≤ ce := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce
  obtain ⟨c₂, h_loc_9893⟩ := hK2 ce h_le_7733
  obtain ⟨C₃, h_arg_10960, h_loc_18798⟩ := h_loc_1336 ce h_le_2908
  obtain ⟨C₄, h_le_2806, c₄, h_arg_5147⟩ := polynomial_extension ce h_le_7009
  obtain ⟨C', h_arg_2242, h_arg_3635, h_arg_17⟩ : ∃ C' : ℝ, C₂ ≤ C' ∧ C₃ ≤ C' ∧ C₄ ≤ C' :=
    ⟨max C₂ (max C₃ C₄), le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have h_le_2822 : 1 ≤ C' := le_trans h_arg_553 h_arg_2242
  refine ⟨3 * C' + 8, by linarith, fun C hC A hA => ?_⟩
  obtain ⟨c₃, h_arg_1347⟩ := h_loc_18798 A
  refine ⟨8 * (c₂ + c₃ + c₄), fun c hc => ?_⟩
  intro Θ B x w sc h η m r G _ _ κ g ε₁ side eq e₁ D R o ε U δ X hSE hx hSt uniform_point_valuation_bound h_loc_16224 hr hrm hmn hg hG hε₁ h_le_6160
    h_arg_2653 hκ h_le_8100 ten_101 h_arg_13526 hq' h_loc_11315 hq₁ h_mem_1130 hR1 h_loc_5105 hD0 h_loc_10976 hX h_le_3096 h_le_1001 ho hε0 congruent_one_pow hδ dedekind_valuation double_le_scaled_pow S
  have hΘ : 100 ≤ Θ := hSt.ge
  have h_le_3767 : 0 ≤ Θ := by linarith
  have h_le_5806 : 1 ≤ Θ := by linarith
  have pol_110 : 1 ≤ sc.T := le_trans (one_le_pow₀ h_le_5806) hSt.pow_le
  have h_le_3732 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) hSE.scale_pow_le_2
  have hη := hSt.coeff_gap_sub_one
  have complex_coordinates := hSt.error_le_inv_two_pow
  have h_loc_16353 : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) h_le_3732
  have h_le_5037 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_3903 : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log (by linarith) h_loc_16353) hSt.hT
  have h_loc_8506 : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hε₁) 2)
  haveI eva_108 : Nonempty (G × Fin κ) := by obtain ⟨symmetric_shear_conjugation⟩ := hG; exact ⟨(symmetric_shear_conjugation, ⟨0, h_loc_8506⟩)⟩
  have h_le_7843 : (1 : ℝ) ≤ Fintype.card (G × Fin κ) := by exact_mod_cast Fintype.card_pos
  have h_loc_8944 : (Fintype.card (G × Fin κ) : ℝ) ≤ Θ := hSt.names
  have hcard : Fintype.card ((G × Fin κ) × Fin (r + 1)) = Fintype.card (G × Fin κ) * (r + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrn : (r : ℝ) ≤ sc.n := le_trans (by exact_mod_cast hrm) hmn
  have h_loc_5194 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_lt_780 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h_loc_11042 : (3 : ℝ) ^ r ≤ 2 ^ side := by
    have a1 : (1 : ℝ) ≤ 2 ^ eq := one_le_pow₀ (by norm_num)
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
    have le_one_sub_inv_mul : (0 : ℝ) ≤ 3 ^ r := by positivity
    calc (3 : ℝ) ^ r ≤ 2 ^ eq * 3 ^ r := le_mul_of_one_le_left le_one_sub_inv_mul a1
      _ ≤ 2 ^ eq * 3 ^ r * (r + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ 2 ^ eq * 3 ^ r * (r + 1) * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) a3
      _ ≤ 2 ^ side := ten_101
  have h_le_2791 : 1 ≤ Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by norm_num))
  have h_loc_3961 : (r : ℝ) ≤ Θ := by
    have a := Real.log_le_log (by positivity) h_loc_11042
    rw [Real.log_pow, Real.log_pow] at a
    have b : (r : ℝ) * 1 ≤ r * Real.log 3 := mul_le_mul_of_nonneg_left h_le_2791 (Nat.cast_nonneg r)
    linarith
  have h_le_7856 : C' ≤ Θ := by linarith
  have h_le_2171 : Θ ≤ C' * Θ ^ 7 := by
    have a : Θ ≤ Θ ^ 7 := by
      calc Θ = Θ ^ 1 := (pow_one _).symm
        _ ≤ Θ ^ 7 := pow_le_pow_right₀ h_le_5806 (by norm_num)
    have b : Θ ^ 7 ≤ C' * Θ ^ 7 := le_mul_of_one_le_left (by positivity) h_le_2822
    linarith
  have h_loc_17312 : 0 ≤ C' * Θ ^ 7 := by linarith
  have h_le_731 : C' * Θ ^ 7 ≤ Θ ^ 8 := by
    calc C' * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right h_le_7856 (by positivity)
      _ = Θ ^ 8 := by ring
  have hN2 : ((Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
    rw [hcard]; push_cast
    have a : (Fintype.card (G × Fin κ) : ℝ) * ((r : ℝ) + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h_loc_8944 (by linarith) (by positivity) h_le_3767
    have b : Θ ≤ Θ ^ 2 := le_self_pow₀ h_le_5806 (by norm_num)
    linarith only [a, b]
  have h_loc_22189 : ∀ c' : ℕ, 8 * c' ≤ c →
      UltrascaleParameterBounds c' (C' * Θ ^ 7) sc h η (Fintype.card ((G × Fin κ) × Fin (r + 1))) := by
    intro c' hc'
    refine ⟨by linarith, ?_, ?_, by linarith [hSt.eta], by linarith [hSt.log_growth_bound_1], by linarith [hSt.hT], hη, complex_coordinates,
      hSt.measure_eq_of_bound⟩
    · calc (C' * Θ ^ 7) ^ c' ≤ (Θ ^ 8) ^ c' := pow_le_pow_left₀ h_loc_17312 h_le_731 c'
        _ = Θ ^ (8 * c') := by rw [← pow_mul]
        _ ≤ Θ ^ c := pow_le_pow_right₀ h_le_5806 hc'
        _ ≤ sc.T := hSt.pow_le
    · have a : Θ ^ 3 ≤ Θ ^ 7 := pow_le_pow_right₀ h_le_5806 (by norm_num)
      have b : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
        calc 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Θ)
          _ = Θ ^ 3 := by ring
      have d : Θ ^ 7 ≤ C' * Θ ^ 7 := le_mul_of_one_le_left (by positivity) h_le_2822
      linarith
  have h_loc_7857 : ∀ c' : ℕ, c' ≤ c → FiniteEntropy_1.UltrascalePowerBounds ce c' B x sc h := fun c' hc' => CutOutInWeight_1.LatticeSpanningWitness.ultrascale_power_bounds_mono_1 hx hc' hSE
  have hP0 : 0 ≤ 2 / 5 * h * C' * Θ ^ 6 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (pow_nonneg h_le_3767 6)
  obtain ⟨admissible_parameter_pair, h_le_5079, h_loc_10765⟩ : ∃ admissible_parameter_pair : ℕ, 2 / 5 * h * C' * Θ ^ 6 ≤ admissible_parameter_pair ∧ (admissible_parameter_pair : ℝ) ≤ 2 / 5 * h * C' * Θ ^ 6 + 1 :=
    ⟨⌈2 / 5 * h * C' * Θ ^ 6⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one hP0).le⟩
  have h_lt_1202 : 0 ≤ Real.log ((2 ^ side : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)
  have h_loc_836 : Real.log ((2 ^ side : ℕ) : ℝ) ≤ Θ := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]; rw [Real.log_pow]; exact h_arg_13526
  have hlq : Real.log ((2 ^ side : ℕ) : ℝ) ≤ C' * Θ ^ 7 := le_trans h_loc_836 h_le_2171
  have hrc : ∀ is_valuation_admissible : ℝ, 1 ≤ is_valuation_admissible → is_valuation_admissible ≤ C' →
      is_valuation_admissible * r ^ 2 * (R + Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)) * Real.log ((2 ^ side : ℕ) : ℝ)) *
          Real.log sc.T) * (2 / 5 * h) ≤ admissible_parameter_pair ∧ (admissible_parameter_pair : ℝ) ≤ 2 / 5 * h * (C' * Θ ^ 7) ^ is_valuation_admissible := fun is_valuation_admissible h1 h2 =>
    quadratic_scale_bound h1 h2 hΘ h_le_3732 (Nat.cast_nonneg r) h_loc_3961 (by linarith) h_loc_5105 (Nat.cast_nonneg _) hN2 h_lt_1202 h_loc_836 h_le_5037
      h_loc_3903 h_le_5079 h_loc_10765
  have rat_norm_inv_two_le_one : ((2 ^ eq : ℕ) : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ ((2 ^ side : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]; exact ten_101
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  have hc₂ : c₂ ≤ c := by omega
  have hc₃ : c₃ ≤ c := by omega
  have hc₄ : c₄ ≤ c := by omega
  have h_loc_8249 : ∀ c' : ℕ, c' ≤ c → (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := fun c' hc' =>
    pow_le_pow_right₀ (le_trans pol_110 h_loc_16353) hc'
  obtain ⟨h_arg_5398, -, h_arg_12952, h_arg_3515⟩ := h_loc_9893 (C' * Θ ^ 7) B x w sc h η m r (G × Fin κ) g (2 ^ side) (2 ^ eq) admissible_parameter_pair D R o ε
    U δ (h_loc_7857 c₂ hc₂) (h_loc_22189 c₂ (by omega)) hr hrm hmn hg rat_norm_inv_two_le_one hlq (hrc C₂ h_arg_553 h_arg_2242).1 (hrc C₂ h_arg_553 h_arg_2242).2 hD0
    h_loc_10976 hR1 eva_108 h_le_1001 ho hδ hUT S
  have h_le_791 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₃ ≤ ((2 ^ eq : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rcases le_or_gt 0 (sc.Y ^ (3 * sc.n)) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left (h_loc_8249 c₃ hc₃) hY) hq'
    · have : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₃ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) eq]
  obtain ⟨h_arg_9029, h_arg_9294⟩ := h_arg_1347 (C' * Θ ^ 7) B x w sc h η m r (G × Fin κ) g (2 ^ side) (2 ^ eq) admissible_parameter_pair D R o ε U δ
    (h_loc_7857 c₃ hc₃) (h_loc_22189 c₃ (by omega)) hr hrm hmn hg hη complex_coordinates rat_norm_inv_two_le_one hlq h_le_791 (hrc C₃ h_arg_10960 h_arg_3635).1
    (hrc C₃ h_arg_10960 h_arg_3635).2 hε0 congruent_one_pow hD0 h_loc_10976 hR1 eva_108 h_le_1001 ho hδ dedekind_valuation double_le_scaled_pow S
  have submodule_geometry_eq : C₄ ≤ C := by linarith
  have h_loc_12557 : (1 : ℝ) ≤ ((κ * r : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_loc_22912 : ((2 ^ e₁ : ℕ) : ℝ) * C₄ ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C₄) * sc.T ^ (2 * c₄) ≤
      ((2 ^ eq : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have a1 : C₄ ^ (2 * r) ≤ C ^ (2 * r) := pow_le_pow_left₀ (by linarith) submodule_geometry_eq _
    have a2 : ((κ * r : ℕ) : ℝ) ^ (2 * C₄) ≤ ((κ * r : ℕ) : ℝ) ^ (2 * C) :=
      Real.rpow_le_rpow_of_exponent_le h_loc_12557 (by linarith)
    have a3 : sc.T ^ (2 * c₄) ≤ sc.T ^ (2 * c) := pow_le_pow_right₀ pol_110 (by omega)
    refine le_trans ?_ h_loc_11315
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left a1 (by positivity)) a2
      (Real.rpow_nonneg (by linarith) _) (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))) a3
      (by positivity) ?_
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) (Real.rpow_nonneg (by linarith) _)
  have h_le_326 : (C₄ / ε₁) ^ (2 * r) * sc.T ^ c₄ ≤ ((2 ^ e₁ : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have a1 : (C₄ / ε₁) ^ (2 * r) ≤ (C / ε₁) ^ (2 * r) :=
      pow_le_pow_left₀ (div_nonneg (by linarith) hε₁.le) (div_le_div_of_nonneg_right submodule_geometry_eq hε₁.le) _
    refine le_trans (mul_le_mul a1 (pow_le_pow_right₀ pol_110 hc₄) (by positivity) ?_) hq₁
    exact pow_nonneg (div_nonneg (by linarith) hε₁.le) _
  have h_le_8542 : sc.Y ^ sc.n * (h * sc.T) ^ c₄ ≤ ((2 ^ e₁ : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left (h_loc_8249 c₄ hc₄) hY) h_mem_1130
    · have : sc.Y ^ sc.n * (h * sc.T) ^ c₄ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) e₁]
  have h_le_7438 := h_arg_5147 (C' * Θ ^ 7) B x w sc h η m r G κ g ε₁ (2 ^ side) (2 ^ eq) (2 ^ e₁) admissible_parameter_pair D R o ε U δ
    (h_loc_7857 c₄ hc₄) (h_loc_22189 c₄ (by omega)) hr hrm hmn hg hη complex_coordinates hG hε₁ h_le_6160 (le_trans h_arg_2653 h_le_2171) hκ rat_norm_inv_two_le_one hlq h_loc_22912
    h_le_326 h_le_8542 (hrc C₄ h_le_2806 h_arg_17).1 (hrc C₄ h_le_2806 h_arg_17).2 hD0 h_loc_10976 hR1 h_le_1001 ho hδ hUT S
  have h_loc_12526 : specialized_height_data S.st.y ≤ (ε + Real.sqrt (m + 1)) * Real.sqrt (Fintype.card (G × Fin κ)) :=
    residue_family_error_estimate hη (by linarith) pol_110 hg hε0 S
  have h_loc_5653 : 0 ≤ specialized_height_data S.st.y := by
    unfold specialized_height_data
    split_ifs
    · exact dist_nonneg
    · exact le_refl 0
  have h_le_4521 : (C' * Θ ^ 7) ^ (-A) ≤ Θ ^ (-A) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) h_le_2171 (by linarith)
  have h_le_4414 : 0 ≤ Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1))) := Real.sqrt_nonneg _
  have hro : 0 ≤ (r : ℝ) ^ 2 * o := mul_nonneg (by positivity) h_le_1001
  have finite_group_eq : C₂ ≤ C := by linarith
  have matrix_geometry_identity : C₃ ≤ C := by linarith
  refine ⟨⟨residue_box_family r S.st.y (2 ^ eq) (Real.toNNReal (2 / 5 * h)) admissible_parameter_pair, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine cartier_image_condition_mono h_arg_5398 ?_ ?_ ?_
    · have a1 : (admissible_parameter_pair : ℝ) / (2 / 5 * h) ≤ C' * Θ ^ 6 + 5 / 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have a2 : C' * Θ ^ 6 ≤ Θ ^ 7 := by
        calc C' * Θ ^ 6 ≤ Θ * Θ ^ 6 := mul_le_mul_of_nonneg_right h_le_7856 (by positivity)
          _ = Θ ^ 7 := by ring
      have a3 : Θ ^ 7 + 5 ≤ Θ ^ 8 := by
        have evr_100 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
        have blm_100 : 1 ≤ Θ ^ 7 := one_le_pow₀ h_le_5806
        have def_100 : Θ ^ 8 = Θ * Θ ^ 7 := by ring
        linarith
      have le_one_sub_inv_mul : Θ ^ 8 ≤ Θ ^ C := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h_le_5806 (by push_cast; linarith)
      linarith
    · have h_ne_zero_699 : 0 ≤ ∑ α : G × Fin κ, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (g α)) η m 0 (integer_scale η) :=
        Finset.sum_nonneg fun α _ => wt_nonneg _ hη.le _ _ _
      have h_loc_18103 : (∑ α : (G × Fin κ) × Fin (r + 1), RootEnumerationCertificate.wt (root_enumeration_certificate_of_multiplicities r (g α.1) α.2) η m 0 (integer_scale η)) =
          ((r : ℝ) + 1) / 2 * ∑ α : G × Fin κ, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (g α)) η m 0 (integer_scale η) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => refined_root_affine_relations η m r hr (g α) (hg.1 α) 0 (integer_scale η)
      have hW : ∑ α : G × Fin κ, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (g α)) η m 0 (integer_scale η) ≤
          (Fintype.card (G × Fin κ) : ℝ) * sc.n := by
        have hk : (0 : ℤ) ≤ integer_scale η := Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
        have e1 := exp_integer_scale_mul_le_two_1 hη complex_coordinates
        calc ∑ α : G × Fin κ, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (g α)) η m 0 (integer_scale η) ≤ ∑ _α : G × Fin κ, (sc.n : ℝ) := by
              refine Finset.sum_le_sum fun α _ => ?_
              have a := root_weight_le_exp_sub_one (RootEnumerationCertificate.exists_refined_invariant_approximation (g α))
                (fun j k => by unfold RootEnumerationCertificate.exists_refined_invariant_approximation; split_ifs <;> simp) hη.le m hk
              have b := mul_le_mul_of_nonneg_left
                (by linarith : Real.exp (((integer_scale η : ℤ) : ℝ) * η) - 1 ≤ 1) (Nat.cast_nonneg (α := ℝ) m)
              linarith
          _ = (Fintype.card (G × Fin κ) : ℝ) * sc.n := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hs : side * Real.log 2 ≤ eq * Real.log 2 + 4 * sc.n * Real.log 2 := by
        have a : (side : ℝ) ≤ eq + 4 * sc.n := by exact_mod_cast h_le_8100
        have b := mul_le_mul_of_nonneg_right a h_loc_5194
        linarith
      have htc : sc.T ^ c₂ ≤ h := le_trans (pow_le_pow_right₀ pol_110 hc₂) hSE.scale_pow_le_2
      have log_height_linear_family : 0 ≤ h := by linarith
      have h_le_5613 : 0 ≤ C₂ := by linarith
      have h_le_8853 : C₂ + 3 ≤ C := by linarith
      have H := weighted_dimension_bound log_height_linear_family h_ne_zero_699 h_loc_18103 hW h_le_3096 hs h_loc_5194 h_lt_780 hX hr hrn (Nat.cast_nonneg m) hmn h_le_7843
        hε0 congruent_one_pow h_loc_5653 h_loc_12526 h_le_5613 h_le_8853 htc
      refine le_trans H (le_of_eq ?_)
      rw [hcard]; push_cast; ring
    · have := mul_le_mul_of_nonneg_right finite_group_eq hro
      linarith
  · have a1 := succ_le_three_mul_sqrt (Nat.cast_nonneg m) h_le_7843 congruent_one_pow h_loc_12526
    have e2 : Real.sqrt ((m + 1) * (Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ)) =
        Real.sqrt (m + 1) * (Real.sqrt (Fintype.card (G × Fin κ)) * Real.sqrt ((r : ℝ) + 1)) := by
      rw [hcard]; push_cast
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    rw [e2]
    have hsr : Real.sqrt (r : ℝ) ≤ Real.sqrt ((r : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have evr_100 : Real.sqrt (r : ℝ) * (specialized_height_data S.st.y + 1) ≤
        Real.sqrt ((r : ℝ) + 1) * (3 * Real.sqrt ((m : ℝ) + 1) * Real.sqrt (Fintype.card (G × Fin κ))) :=
      mul_le_mul hsr a1 (by linarith) (Real.sqrt_nonneg _)
    have blm_100 := mul_le_mul_of_nonneg_left evr_100 (by linarith : (0 : ℝ) ≤ C₂)
    have def_100 : 0 ≤ Real.sqrt ((m : ℝ) + 1) * (Real.sqrt (Fintype.card (G × Fin κ)) * Real.sqrt ((r : ℝ) + 1)) := by
      positivity
    have par_102 := mul_le_mul_of_nonneg_right (by linarith : 3 * C₂ ≤ C) def_100
    linarith
  · obtain ⟨ζ, hζ, hn⟩ := h_arg_9029
    refine ⟨ζ, hζ, fun pol_105 h_mem_1528 => le_trans (hn pol_105 h_mem_1528) ?_⟩
    have c1 : C₃ * ε ≤ C * ε := mul_le_mul_of_nonneg_right matrix_geometry_identity hε0
    have c2 := mul_le_mul_of_nonneg_right matrix_geometry_identity hro
    exact mul_le_mul_of_nonneg_right (by linarith) h_le_4414
  · refine ScaledFiltrationCompatibility.residue_condition_mono ?_ ?_ h_arg_9294
    · have a : C₃ * (sc.n : ℝ) ≤ C * sc.n := mul_le_mul_of_nonneg_right matrix_geometry_identity (Nat.cast_nonneg _)
      have b : (c₃ : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc₃) h_le_5037
      linarith
    · have a : C₃ * δ ≤ C * δ := mul_le_mul_of_nonneg_right matrix_geometry_identity hδ
      have b := mul_le_mul_of_nonneg_right matrix_geometry_identity hro
      linarith
  · intro ζ₁ hζ₁
    refine family_le_mono (h_le_7438 ζ₁ hζ₁) (mul_le_mul_of_nonneg_right ?_ h_le_4414)
    have d1 := mul_le_mul_of_nonneg_right submodule_geometry_eq (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 3 * Real.sqrt ε₁)
    have d2 := mul_le_mul_of_nonneg_right submodule_geometry_eq hro
    linarith
  · exact analytic_matrix_bounds_mono h_arg_3515 le_rfl (div_le_div_of_nonneg_right finite_group_eq (by linarith))

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights
