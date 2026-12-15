module
public import P.BilinearOperationBound_M26065
public import P.ResidueMeasureOfGalois_M86618
public import P.LocalExponentSumSubCorrection_M52190
import P.AdmissibleResidueScaleBound_M43888
import P.PairApproximationPreservesData_M29097
import P.FamilyBoundSmulOfLe_M55414
import P.IndexEqOfSharedScale_M54667
import P.LatticePointHeightEstimate_M82320
import P.ExistsBoundAfterMatrixMap_M59365
import P.FiniteIndexBoundsMono_M22007
import P.AdmissibleScaleOfLe_M09968

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem pow_le_rpow_inv {Θ T m : ℝ} {c k : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ c ≤ T) (hm : 0 < m) (hk : (k : ℝ) * m ≤ c) :
    Θ ^ k ≤ T ^ (1 / m) := by
  have h_le_3767 : 0 ≤ Θ := by linarith
  have h1 : Θ ^ ((k : ℝ) * m) ≤ T := by
    calc Θ ^ ((k : ℝ) * m) ≤ Θ ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hΘ hk
      _ = Θ ^ c := Real.rpow_natCast Θ c
      _ ≤ T := hT
  calc Θ ^ k = (Θ ^ ((k : ℝ) * m)) ^ (1 / m) := by
        rw [← Real.rpow_mul h_le_3767, mul_assoc, mul_one_div_cancel hm.ne', mul_one, Real.rpow_natCast]
    _ ≤ T ^ (1 / m) := Real.rpow_le_rpow (Real.rpow_nonneg h_le_3767 _) h1 (one_div_pos.mpr hm).le

theorem negative_third_power_le {T : ℝ} (hT : 1 ≤ T) {j : ℕ} (hj : j ≤ 7) :
    T ^ (-((1 / 3 : ℝ) ^ j)) ≤ T ^ (-(1 / 2187 : ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le hT
  have h1 : (1 / 3 : ℝ) ^ 7 ≤ (1 / 3) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  have abv_100 : (1 / 3 : ℝ) ^ 7 = 1 / 2187 := by norm_num
  rw [neg_le_neg_iff]
  linarith

theorem relation_height_data (hTS : SignedPairingIdentities.residue_class_measure_condition) (h_mem_412 : com_125.galois_field_measure_condition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c₀ sc g →
    AdmissibleScale c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendsto_centered_value_log i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.InvariantPairApproximation sc q (ball_weight_sequence g f)) (J' : ∀ l : Fin (r + 1), w.InvariantPairApproximation sc q' (finite_ball_weight_2 g f r l)),
      FiniteIndexData.SquareCornerBounds (modular_invariant_family r 0 J q' ϖ R)
        (Inv_100.smul (10 * r : ℝ≥0) (Inv_100.wei_100 fun α : Unit × Fin (r + 1) => (J' α.2).toEquivariantApproximation.toInv_100))
        (Θ ^ (-(A : ℝ))) := by
  obtain ⟨c₀, hc₀⟩ := LocalPlaceEstimates.admissible_residue_scale_bound hTS h_mem_412
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C, c₁, integral_finset, h_loc_13445⟩ := hc₀ ce hce (A + 1)
  refine ⟨C, c₁ + 3000 * (A + 10), ?_⟩
  intro w sc g h_loc_2635 h_loc_16275 h_mem_1191 h_loc_22471 h_le_4697 he Θ r hr1 hrn h_loc_3961 hΘ theta_pow_le_scale_1 h_loc_24771 h_arg_9368 hη ϖ i₀ hi₀ h_loc_8597 hϖ f pairing_neg_left hf R h_loc_5993
    h_loc_19021 q q' _ _ hlo_172 hlq h_arg_10384 J J'
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_loc_22210
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_loc_22210
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_le_3767 : 0 < Θ := lt_of_lt_of_le (by norm_num) hΘ
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := pol_110.trans sc.cubic_splitting_bound
  have hc1 : c₁ ≤ c₁ + 3000 * (A + 10) := by omega
  have polynomial_relation_iff : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine pow_le_rpow_inv (m := 1000) h_le_5806 theta_pow_le_scale_1 (by norm_num) ?_
    have : ((2 * 1000 : ℕ) : ℝ) ≤ ((c₁ + 3000 * (A + 10) : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * 1000 ≤ c₁ + 3000 * (A + 10) by omega)
    push_cast at this ⊢
    linarith only [this]
  have h_le_1350 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ h_le_3767.le
  have hu : sc.T ^ (-(1 / 2187 : ℝ)) ≤ (Θ ^ A)⁻¹ * (Θ ^ 5)⁻¹ := by
    have h := pow_le_rpow_inv (m := 2187) (k := A + 5) h_le_5806 theta_pow_le_scale_1 (by norm_num) (by
      have : (((A + 5) * 2187 : ℕ) : ℝ) ≤ ((c₁ + 3000 * (A + 10) : ℕ) : ℝ) := by
        exact_mod_cast (show (A + 5) * 2187 ≤ c₁ + 3000 * (A + 10) by omega)
      push_cast at this ⊢
      linarith only [this])
    rw [Real.rpow_neg adj_101.le, ← mul_inv, ← pow_add]
    exact inv_anti₀ (pow_pos h_le_3767 _) h
  have hlo_101 : ∀ j ≤ 7, prime_power_residue_family_condition.neg_mul_error_bound sc j ≤ sc.T ^ (-(1 / 2187 : ℝ)) := fun j hj => negative_third_power_le pol_110 hj
  have hx0 : 0 ≤ (Θ ^ A)⁻¹ := inv_nonneg.2 (pow_nonneg h_le_3767.le _)
  have hx1 : (Θ ^ A)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h_le_5806)
  have h5 : (Θ ^ 5)⁻¹ ≤ 1 / 10 ^ 10 := by
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
  have hu' : sc.T ^ (-(1 / 2187 : ℝ)) ≤ (Θ ^ A)⁻¹ / 10 ^ 10 := by
    calc _ ≤ (Θ ^ A)⁻¹ * (Θ ^ 5)⁻¹ := hu
      _ ≤ (Θ ^ A)⁻¹ * (1 / 10 ^ 10) := mul_le_mul_of_nonneg_left h5 hx0
      _ = (Θ ^ A)⁻¹ / 10 ^ 10 := by ring
  have hxA : Θ ^ (-(A : ℝ)) = (Θ ^ A)⁻¹ := by rw [Real.rpow_neg h_le_3767.le, Real.rpow_natCast]
  have h_loc_3027 : Θ ^ (-((A + 1 : ℕ) : ℝ)) ≤ (Θ ^ A)⁻¹ / 100 := by
    rw [Real.rpow_neg h_le_3767.le, Real.rpow_natCast, pow_succ, mul_inv]
    have : Θ⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hΘ
    calc (Θ ^ A)⁻¹ * Θ⁻¹ ≤ (Θ ^ A)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left this hx0
      _ = (Θ ^ A)⁻¹ / 100 := by ring
  have hW' := h_loc_16275
  obtain ⟨_, parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_22088, h_le_6179, _, _, _, _⟩ := hW'
  have h_ne_zero_1056 : 0 < g.β := g.beta_condition
  have hβ : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ pol_110 (by omega)).trans h_loc_22088
  have h_loc_10516 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_loc_22210 adj_101.le
  have h_le_1924 : g.β ≤ g.β * sc.T := le_mul_of_one_le_right h_ne_zero_1056.le pol_110
  have h_le_8580 : 10 ≤ g.β * sc.T := by linarith only [h_le_1924, hβ, h_loc_10516, h_loc_22210]
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := by linarith only [h_le_8580]
  have h_le_7391 : g.β * sc.T ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := le_self_pow₀ h_loc_8098 (by omega)
  have h_loc_1332 : (7 : ℝ) ≤ sc.lo := by linarith only [h_le_6179, h_le_7391, h_le_8580]
  have h_loc_21171 : i₀ ≤ g.K := by omega
  have h_le_5400 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le)
  have h_le_5467 : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_21171) g.inv_sq_pos.le)) parabolic_lie_automorphism_exp_of_nilpotent_ad
  have h_le_2881 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right h_ne_zero_1056.le h_le_5400
  have h_le_5980 : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_le_5467 h_ne_zero_1056.le
  have h_le_632 : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith only [h_le_2881, hβ, h_loc_10516, h_loc_22210]
  have h_loc_12198 : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith only [h_le_5980, h_le_7391, h_mem_1191, h_loc_8098]
  have h_lt_46 : (0 : ℝ) < ϖ := by linarith only [h_le_632, adj_101]
  have h_ne_zero_1094 : 0 < ϖ := by exact_mod_cast h_lt_46
  have h_le_864 : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := by
    rw [le_div_iff₀ h_lt_46, mul_comm]; exact h_loc_5993
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_loc_17531 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have h_lt_1202 : 0 ≤ Real.log q := Real.log_nonneg tangent_size_one_of_height_axioms
  have h_le_4030 : 0 ≤ Real.log q' := Real.log_nonneg h_loc_17531
  have h_loc_3603 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith only [hlq, h_le_4030]
  have h_le_4804 : Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith only [hlq, h_lt_1202]
  have h_loc_3705 : (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 ≤ (q : ℝ) := by
    calc (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ (q : ℝ) := hlo_172
  have h_le_1929 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' := by
    have hC : (1 : ℝ) ≤ (C : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast integral_finset)
    have h2 : 10 * sc.T * g.β ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := by
      have : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := pow_le_pow_right₀ h_loc_8098 (by omega)
      have hlo_156 : 10 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right h_le_8580 (by linarith only [h_loc_8098])
      linarith only [hlo_156, this]
    have h3 : 10 * sc.Y ^ sc.n * sc.T * g.β ≤ q' := by
      rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
      · have a1 := mul_le_mul_of_nonneg_left h2 hY
        have a2 : sc.Y ^ sc.n * (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) ≤
            (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (mul_nonneg hY (pow_nonneg (by linarith) _)) hC
        linarith only [a1, a2, h_arg_10384]
      · linarith only [mul_neg_of_neg_of_pos hY (mul_pos adj_101 h_ne_zero_1056), h_loc_17531]
    have h_ne_zero_507 : g.β ≠ 0 := h_ne_zero_1056.ne'
    calc 10 * sc.Y ^ sc.n * sc.T = g.β⁻¹ * (10 * sc.Y ^ sc.n * sc.T * g.β) := by
          rw [inv_mul_eq_div, mul_div_assoc, div_self h_ne_zero_507, mul_one]
      _ ≤ g.β⁻¹ * q' := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 h_ne_zero_1056.le)
      _ ≤ sc.τ * q' := mul_le_mul_of_nonneg_right h_loc_2635.1.2 (by linarith only [h_loc_17531])
  set mul_vec_eq_zero_of_det_ne_zero := sc.T ^ (1 / 1000 : ℝ)
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ mul_vec_eq_zero_of_det_ne_zero := by
    rw [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]; push_cast; linarith only [polynomial_relation_iff, h_le_1350, hΘ, h_loc_3961]
  have h_le_3293 : ((3 : ℕ) : ℝ) ≤ mul_vec_eq_zero_of_det_ne_zero := by rw [Nat.cast_ofNat]; linarith only [polynomial_relation_iff, h_le_1350, hΘ]
  have hc3 : ∀ i : Fin 3, (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) + r + (marked_fiber_weight_1 0 (marked_fiber_triple i) : ℝ) ≤ mul_vec_eq_zero_of_det_ne_zero := by
    intro i; fin_cases i <;> simp [marked_fiber_triple, bounded_weighted_family_estimate, marked_fiber_weight_1] <;> linarith only [polynomial_relation_iff, h_le_1350, hΘ, h_loc_3961]
  have wed_100 : ∀ (i : Fin 3) (u : ℤ), marked_fiber_triple i = some u → |u| ≤ 2 := by
    intro i u h; fin_cases i <;> simp [marked_fiber_triple] at h <;> subst h <;> norm_num
  have exists_ad_nilpotent_eigenvector_of_row_pairings : FiniteIndexData.lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  have log_height_le_of_size_bound : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith only [polynomial_relation_iff, h_le_1350, hΘ]
    · simp <;> linarith only [polynomial_relation_iff, h_le_1350, hΘ]
    · simp <;> linarith only [polynomial_relation_iff, h_le_1350, hΘ]
  have h_le_6510 : sc.G ^ 100 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ continuous_matrix_eq (by omega)) h_le_4697
  have h_loc_576 := fun i : Fin 3 => ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteTypeMeasure_2.finite_index_bounds_mono
    (complex_period_condition.invariant_pair_estimate (Q := fun _ : Unit × Fin (r + 1) => q) (Q' := fun _ : Unit × Fin (r + 1) => q')
      (g := fun _ => ball_weight_sequence g f) h_loc_22471 (marked_fiber_triple i) (wed_100 i) (marked_fiber_weight_1 0 (marked_fiber_triple i)) (bounded_weighted_family_estimate (marked_fiber_triple i)) (hc3 i)
      (fun _ => J) (fun _ => h_le_1929) (fun _ => hlq) hcard) h_le_864
  have h_loc_21965 : ((10 * r / 3 : ℝ≥0) : ℝ) ≤ mul_vec_eq_zero_of_det_ne_zero := by push_cast; linarith only [polynomial_relation_iff, h_le_1350, hΘ, h_loc_3961]
  have h_le_1058 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ 1 / 100 := by linarith only [hlo_101 5 (by norm_num), hu', hx1]
  have h_loc_23210 := h_loc_13445 w sc g h_loc_2635 (com_125.LogarithmicSums_1.admissible_scale_of_le h_loc_16275 hc1)
    ((pow_le_pow_right₀ h_loc_8098 hc1).trans h_mem_1191) h_loc_22471 ((pow_le_pow_right₀ continuous_matrix_eq hc1).trans h_le_4697) he Θ r hr1 hrn h_loc_3961 hΘ
    ((pow_le_pow_right₀ h_le_5806 hc1).trans theta_pow_le_scale_1) h_loc_24771 h_arg_9368 hη ϖ i₀ hi₀ h_loc_8597 hϖ f pairing_neg_left hf
  have h_loc_19040 := complex_period_condition.lattice_point_height_bound_1 (Φ := Unit) (r := r) h_loc_22471 zero_one_two_injective (by norm_num) h_le_3293 exists_ad_nilpotent_eigenvector_of_row_pairings log_height_le_of_size_bound ϖ h_le_632 h_loc_12198 R
    h_loc_19021 h_le_6510 marked_fiber_triple wed_100 (fun i => bounded_weighted_family_estimate (marked_fiber_triple i)) (fun i => marked_fiber_weight_1 0 (marked_fiber_triple i)) hc3
    (g := fun _ _ => ball_weight_sequence g f) (fun _ _ => J.concatenate_intervals) (fun _ _ => J.le_one) hcard (Q := fun _ _ => q)
    (fun _ _ => h_loc_3603) (fun _ _ => J) q' (fun _ _ => h_loc_3705) h_le_1929 h_le_1058 h_loc_576 (10 * r / 3 : ℝ≥0) h_loc_21965
    (a' := fun α => finite_ball_weight_2 g f r α.2) (fun α => (J' α.2).concatenate_intervals) (fun α => (J' α.2).le_one) (fun α => J' α.2)
    (3⁻¹ * Θ ^ (-((A + 1 : ℕ) : ℝ))) (by
      refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω h_loc_23210 (by linarith only [h_loc_3027, hx1]) fun P hP h E hE => ?_
      have h7 : 7 ≤ (P : ℕ) := by
        have : (7 : ℝ) ≤ (P : ℕ) := h_loc_1332.trans (sc.exists_computable_growth_exponent P hP).1
        exact_mod_cast this
      have hd := h E hE
      rw [LocalPlaceEstimates.uniform_prime_weight_bound g f pairing_neg_left r 0 h_ne_zero_1094 P h7 hE, ← LocalPlaceEstimates.marked_fiber_smul_bound (w := w) g f hr1 pairing_neg_left P hE] at hd
      have e1 : ∀ z : (w.core P).W'.M.F, (10 * r : ℝ≥0) • z = (3 : ℝ≥0) • ((10 * r / 3 : ℝ≥0) • z) := by
        intro z; rw [smul_smul]; congr 1; exact NNReal.eq (by push_cast; ring)
      have h_le_2638 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
      rw [e1, MetricCone.dist_smul_smul, h_le_2638] at hd
      refine le_of_mul_le_mul_left ?_ (by norm_num : (0 : ℝ) < 3)
      exact hd.trans (le_of_eq (by ring)))
  intro X hX
  have h1 := FiniteIndexData.SquareCornerBounds.smul 3 h_loc_19040 X hX
  have e2 : ((Inv_100.smul (10 * r : ℝ≥0) (Inv_100.wei_100 fun α : Unit × Fin (r + 1) => (J' α.2).toEquivariantApproximation.toInv_100)).Y X) =
      (Inv_100.smul 3 (Inv_100.smul (10 * r / 3 : ℝ≥0) (Inv_100.wei_100 fun α : Unit × Fin (r + 1) => (J' α.2).toEquivariantApproximation.toInv_100))).Y X := by
    show (10 * r : ℝ≥0) • _ = (3 : ℝ≥0) • ((10 * r / 3 : ℝ≥0) • _)
    rw [smul_smul]; congr 1; exact NNReal.eq (by push_cast; ring)
  rw [e2]
  refine h1.trans ?_
  have h_le_2638 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  rw [hxA, h_le_2638]
  linarith only [h_loc_3027, hlo_101 7 le_rfl, hlo_101 5 (by norm_num), hu', hx0]

theorem row_100 (hTS : SignedPairingIdentities.residue_class_measure_condition) (h_mem_412 : com_125.galois_field_measure_condition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c₀ sc g →
    AdmissibleScale c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ (U : Finset ℕ) (n' : ℕ), r ≤ n' → n' ≤ sc.n →
      (∀ i ∈ U, i < g.K ∧ g.tendsto_centered_value_log i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (∃ e' : ℕ, q' = 2 ^ e') → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.InvariantPairApproximation sc q (ball_weight_sequence g fun i => if i ∈ U then n' else 0))
      (J' : ∀ l : Fin (r + 1), w.InvariantPairApproximation sc q' (finite_ball_weight_1 g U r l)),
      FiniteIndexData.SquareCornerBounds (FiniteIndexData.global_bound_of_projective_image (5 * r : ℝ≥0) (modular_invariant_family r 0 J q' ϖ R))
        (Inv_100.smul (r : ℝ≥0) (Inv_100.wei_100 fun α : Unit × Fin (r + 1) => (J' α.2).toEquivariantApproximation.toInv_100))
        (Θ ^ (-(A : ℝ))) :=
  LocalPlaceEstimates.admissible_finset_scale_bound hTS h_mem_412 (relation_height_data hTS h_mem_412)

end ExtendedRiemannHypothesis_1.Full_1
