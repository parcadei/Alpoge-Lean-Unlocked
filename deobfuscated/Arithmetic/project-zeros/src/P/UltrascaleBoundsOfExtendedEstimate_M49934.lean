module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.ResidueMeasureOfGalois_M86618
public import P.RowDependenceOrExistsInvertibleMinor_M27736
public import P.ExistsLogarithmicScaleExponent_M90802
public import P.UltrametricThetaTorsionCriterion_M34066
public import P.MemBallIntervalIff_M72078
public import P.UltrascalePowerBoundsMono_M20950
public import P.AdmissibleScaleOfLe_M09968

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeLog_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

set_option maxHeartbeats 800000 in
theorem ultrascale_bounds_of_extended_estimate (hH : galois_field_measure_condition) (hT : ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_class_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∀ A : ℝ,
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m r M : ℕ) (g : ℤ → ℕ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → UltrascaleParameterBounds c Θ sc h η M → r + 1 ≤ M → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → residue_family_bound η m (fun _ : Unit => g) → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc →
    ∀ (Q₁ Q₀ : ℕ) [NeZero Q₁] [NeZero Q₀], (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ →
    ∀ (J : w.InvariantPairApproximation sc Q₁ ((RootEnumerationCertificate.exists_refined_invariant_approximation g).concatenate_intervals h η))
      (J₀ : ∀ l : Fin (r + 1), w.InvariantPairApproximation sc Q₀ ((root_enumeration_certificate_of_multiplicities r g l).concatenate_intervals h η)),
    ∀ R : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
      SquareCornerBounds (Full_1.modular_invariant_family r 0 J Q₀ (Real.toNNReal (2 / 5 * h)) R)
        (Inv_100.smul (10 * r : ℝ≥0) (Inv_100.wei_100 fun β : Unit × Fin (r + 1) => (J₀ β.2).toEquivariantApproximation.toInv_100))
        (Θ ^ (-A)) := by
  obtain ⟨h_arg_3529, h_loc_12449⟩ := Full_1.relation_height_data hT hH
  refine ⟨h_arg_3529, fun ce hce A => ?_⟩
  obtain ⟨C, cF, hF⟩ := h_loc_12449 ce hce ⌈A⌉₊
  obtain ⟨c', hD⟩ := matrix_family_prime_weight_condition.exists_logarithmic_scale_exponent h_arg_3529 (max cF C)
  refine ⟨c' + cF + C + 1, fun c hc => ?_⟩
  intro Θ B x w sc h η m r M g h_loc_24702 hSt hrM hr1 hrm hmn h_linIndep_45 h_loc_22471 Q₁ Q₀ _ _ hQ h_loc_2990 h_loc_13687 J J₀ R hR1 h_le_389
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_loc_22471.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hSt.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_loc_7234
  have h_loc_18456 : Θ ^ c ≤ sc.T := hSt.pow_le
  have h_le_272 : Θ ^ c' ≤ sc.T := (pow_le_pow_right₀ h_le_5806 (by omega)).trans h_loc_18456
  have h_le_4940 : Θ ^ cF ≤ sc.T := (pow_le_pow_right₀ h_le_5806 (by omega)).trans h_loc_18456
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans h_loc_24702.scale_pow_le_2
  have hh : 0 < h := by linarith
  have hη : 0 < η := hSt.coeff_gap_sub_one
  have complex_coordinates : η ≤ 1 / 50 := hSt.error_le_inv_two_pow.trans (by norm_num)
  have hx : 1 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hSt.measure_eq_of_bound h_loc_24702.scale_error_le_fourth_pow)
    have := (Nat.lt_ceil.mp h2).le
    exact_mod_cast this
  have h_loc_9644 := CutOutInWeight_1.LatticeSpanningWitness.ultrascale_power_bounds_mono_1 hx (show c' ≤ c by omega) h_loc_24702
  have h_loc_6797 : 0 ≤ Real.log Θ := Real.log_nonneg h_le_5806
  have hi₀ : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ ((max cF C : ℕ) : ℝ) * Real.log Θ + 1 := by
    have h1 : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) < (C : ℝ) * Real.log Θ / η + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg _) h_loc_6797) hη.le)
    have h2 : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ (C : ℝ) * Real.log Θ + η := by
      have := mul_le_mul_of_nonneg_right h1.le hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      exact this
    have h3 : (C : ℝ) ≤ ((max cF C : ℕ) : ℝ) := by exact_mod_cast le_max_right cF C
    have h4 := mul_le_mul_of_nonneg_right h3 h_loc_6797
    have h5 : η ≤ 1 := by linarith [hSt.error_le_inv_two_pow]
    linarith
  obtain ⟨h_loc_2635, h_loc_16275, h_mem_1191⟩ := hD ce B x sc h η Θ hh hη complex_coordinates ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊ h_loc_9644 hce h_loc_22471 h_loc_7234 h_le_272
    hSt.eta hi₀ rfl
  have h_le_1699 : (1 : ℝ) ≤ (Base.finite_ball_parameters h η hh hη complex_coordinates ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β := (one_le_pow₀ pol_110).trans h_loc_16275.2.2.1
  have h_le_8096 : (Base.finite_ball_parameters h η hh hη complex_coordinates ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β ≤ h := by
    show h * Real.exp (-(((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η)) ≤ h
    exact mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr (by
      have : 0 ≤ ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
      linarith))
  have h_loc_8098 : (1 : ℝ) ≤ (Base.finite_ball_parameters h η hh hη complex_coordinates ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T := by nlinarith
  have h_loc_5098 : ((Base.finite_ball_parameters h η hh hη complex_coordinates ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ h_loc_8098 (le_max_left cF C)).trans h_mem_1191
  have h_loc_7722 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := (one_le_pow₀ h_loc_7722).trans h_loc_24702.bound_eq_trans
  have h_le_4697 : sc.G ^ cF ≤ sc.ω.Λ := (pow_le_pow_right₀ continuous_matrix_eq (by omega)).trans h_loc_24702.growth_pow_le_lambda
  have hrn : r ≤ sc.n := hrm.trans (by exact_mod_cast hmn)
  have h_loc_3961 : (r : ℝ) ≤ Θ := by
    have h1 : ((r + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hrM
    push_cast at h1
    linarith [hSt.names]
  have h_le_8835 : Real.log ((Base.finite_ball_parameters h η hh hη complex_coordinates ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ≤ Θ :=
    (Real.log_le_log (by linarith) (mul_le_mul_of_nonneg_right h_le_8096 adj_101.le)).trans hSt.hT
  have hϖ : (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ) = 2 / 5 * ((Base.finite_ball_parameters h η hh hη complex_coordinates ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * Real.exp ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) * (Base.finite_ball_parameters h η hh hη complex_coordinates ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).η)) := by
    rw [Real.coe_toNNReal _ (by linarith)]
    show 2 / 5 * h = 2 / 5 * (h * Real.exp (-(((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η)) * Real.exp (((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η))
    rw [mul_assoc h, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have pairing_neg_left : ∀ i, (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) i ≤ sc.n := fun i => (h_linIndep_45.1 () _).trans (by exact_mod_cast hmn)
  have h_loc_23393 : ∀ i, (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) i ≠ 0 → i < (Base.finite_ball_parameters h η hh hη complex_coordinates ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).K ∧
      (Base.finite_ball_parameters h η hh hη complex_coordinates ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).tendsto_centered_value_log i ⊆ Set.Icc (3 * (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ)) (4 * (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ)) := by
    intro i hi
    rw [Real.coe_toNNReal _ (by linarith)]
    exact ResidueWeights_1.lt_ball_size_of_shift_ne_zero hh hη complex_coordinates ⌈(C : ℝ) * Real.log Θ / η⌉₊ (h_linIndep_45.2 ()) i hi
  have h_loc_20691 : (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ) * sc.G ^ 2 ≤ R := by
    rw [Real.coe_toNNReal _ (by linarith)]
    exact hR1
  have h_loc_13304 : (C : ℝ) ≤ sc.Y := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) C
    have h2C : (1 + 1 : ℝ) ^ C ≤ Θ ^ C := pow_le_pow_left₀ (by norm_num) (by linarith) C
    have h3 : Θ ^ C ≤ Θ ^ c := pow_le_pow_right₀ h_le_5806 (by omega)
    have h4 : sc.T ≤ h * sc.T := le_mul_of_one_le_left adj_101.le h_le_3732
    have h5 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ h_loc_7722 (by omega)
    have abv_100 : (h * sc.T) ^ c ≤ sc.Y := h_loc_24702.lower_scale_ge.trans sc.lower_scale_le_height
    linarith
  have h_le_6454 : (1 : ℝ) ≤ sc.Y := ((one_le_pow₀ h_loc_7722).trans h_loc_24702.lower_scale_ge).trans sc.lower_scale_le_height
  have h_mem_1528 : (0 : ℝ) ≤ sc.Y := by linarith
  have h_loc_1261 : (C : ℝ) ^ r ≤ sc.Y ^ sc.n :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_13304 r).trans (pow_le_pow_right₀ h_le_6454 hrn)
  have h_le_7391 : ((Base.finite_ball_parameters h η hh hη complex_coordinates ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ (h * sc.T) ^ c :=
    (pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_right h_le_8096 adj_101.le) cF).trans
      (pow_le_pow_right₀ h_loc_7722 (by omega))
  have h_le_5584 : sc.Y ^ sc.n * sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ h_le_6454 (by omega)
  have h_ne_zero_107 : (C : ℝ) ^ r * sc.Y ^ sc.n * ((Base.finite_ball_parameters h η hh hη complex_coordinates ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ Q₀ := by
    calc (C : ℝ) ^ r * sc.Y ^ sc.n * ((Base.finite_ball_parameters h η hh hη complex_coordinates ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF
        ≤ sc.Y ^ sc.n * sc.Y ^ sc.n * (h * sc.T) ^ c :=
          mul_le_mul (mul_le_mul_of_nonneg_right h_loc_1261 (pow_nonneg h_mem_1528 _)) h_le_7391 (pow_nonneg (by linarith) _)
            (mul_nonneg (pow_nonneg h_mem_1528 _) (pow_nonneg h_mem_1528 _))
      _ ≤ sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c := mul_le_mul_of_nonneg_right h_le_5584 (pow_nonneg (by linarith) _)
      _ ≤ Q₀ := h_loc_13687
  have key : ∀ (a : ℕ → ℝ → ℝ≥0), a = Full_1.ball_weight_sequence (Base.finite_ball_parameters h η hh hη complex_coordinates ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) →
      ∀ (a' : Fin (r + 1) → ℕ → ℝ → ℝ≥0), (∀ l, a' l = Full_1.finite_ball_weight_2 (Base.finite_ball_parameters h η hh hη complex_coordinates ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) r l) →
      ∀ (J : w.InvariantPairApproximation sc Q₁ a) (J₀ : ∀ l, w.InvariantPairApproximation sc Q₀ (a' l)),
      SquareCornerBounds (Full_1.modular_invariant_family r 0 J Q₀ (Real.toNNReal (2 / 5 * h)) R)
        (Inv_100.smul (10 * r : ℝ≥0) (Inv_100.wei_100 fun β : Unit × Fin (r + 1) => (J₀ β.2).toEquivariantApproximation.toInv_100))
        (Θ ^ (-((⌈A⌉₊ : ℕ) : ℝ))) := by
    intro a ha a' ha' J J₀
    obtain rfl : a' = fun l : Fin (r + 1) => Full_1.finite_ball_weight_2 (Base.finite_ball_parameters h η hh hη complex_coordinates ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) r l := funext ha'
    subst ha
    exact hF w sc (Base.finite_ball_parameters h η hh hη complex_coordinates ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) h_loc_2635 (com_125.LogarithmicSums_1.admissible_scale_of_le h_loc_16275 (le_max_left cF C)) h_loc_5098 h_loc_22471 h_le_4697 h_loc_24702.eval_fderiv_eq_sum
      Θ r hr1 hrn h_loc_3961 h_loc_7234 h_le_4940 hSt.log_growth_bound_1 h_le_8835 (show η ≤ 1 / 10 by linarith [hSt.error_le_inv_two_pow]) _ ⌈(C : ℝ) * Real.log Θ / η⌉₊ le_rfl le_rfl
      hϖ (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) pairing_neg_left h_loc_23393 R h_loc_20691 h_le_389 Q₁ Q₀ hQ h_loc_2990 h_ne_zero_107 J J₀
  have h_loc_3471 := key _ (by rw [Base.root_certificate_interval_comparison, ResidueWeights_1.approximation_eq_shifted_root_family hη ⌈(C : ℝ) * Real.log Θ / η⌉₊ (h_linIndep_45.2 ())]) _
    (fun l => (ResidueWeights_1.finite_ball_weight_identity hh hη complex_coordinates ⌈(C : ℝ) * Real.log Θ / η⌉₊ (h_linIndep_45.2 ()) r l).symm) J J₀
  intro X hX
  refine (h_loc_3471 X hX).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le h_le_5806 (neg_le_neg (Nat.le_ceil A))

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeLog_2
