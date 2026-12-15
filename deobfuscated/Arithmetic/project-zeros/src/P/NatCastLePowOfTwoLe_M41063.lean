module
public import P.ExistsScaleExponentsOfLogEstimate_M68873
import P.ExistsResidueScaleThreshold_M44039
import P.DerivationVanishesOnGeneratedField_M18461
import P.FiniteBallWeightBound_M03378
import P.FamilyBoundSmulOfLe_M27143
import P.CombinedErrorLeInv_M00765
import P.IntervalIndexUnique_M04475
import P.BallScaleIndependenceEq_M73284
import P.NonnegOfInvariantApproximation_M63565
import P.AdmissibleScaleOfLe_M09968

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates
open ExtendedRiemannHypothesis_1.Full_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

private theorem nat_cast_le_pow_of_two_le_1 {Θ : ℝ} (hΘ : 2 ≤ Θ) (x : ℕ) : (x : ℝ) ≤ Θ ^ x :=
  calc (x : ℝ) ≤ 2 ^ x := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ Θ ^ x := pow_le_pow_left₀ (by norm_num) hΘ x

private theorem rpow_mul_le_of_pow_le {Θ T x : ℝ} {c : ℕ} (hΘ : 0 ≤ Θ) (h : Θ ^ c ≤ T) (hx : 0 ≤ x) :
    Θ ^ ((c : ℝ) * x) ≤ T ^ x := by
  rw [Real.rpow_mul hΘ, Real.rpow_natCast]
  exact Real.rpow_le_rpow (pow_nonneg hΘ c) h hx

private theorem rpow_neg_le_of_pow_le {Θ T x : ℝ} {c : ℕ} (hΘ : 0 < Θ) (h : Θ ^ c ≤ T) (hx : 0 ≤ x) :
    T ^ (-x) ≤ Θ ^ (-((c : ℝ) * x)) := by
  have hT : 0 ≤ T := (pow_pos hΘ c).le.trans h
  rw [Real.rpow_neg hT, Real.rpow_neg hΘ.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hΘ _) (rpow_mul_le_of_pow_le hΘ.le h hx)

private theorem siegel_prime_residue_comparison {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : Inv_100 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : siegel_scale_estimate sc τ' y yp e) (he : e ≤ e') : siegel_scale_estimate sc τ' y yp e' := by
  intro X hX
  exact indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (h X hX) he fun P _ hP E hE h_loc_16937 => (hP E hE h_loc_16937).trans he

theorem log_exp_of_residue_and_galois (hTS : SignedPairingIdentities.residue_class_measure_condition) (h_mem_412 : com_125.galois_field_measure_condition) : modular_measure_condition := by
  obtain ⟨h_arg_7648, h_mem_2440⟩ := exists_residue_scale_threshold hTS
  obtain ⟨h_arg_12563, h_mem_1248⟩ := derivation_vanishes_on_generated_field h_mem_412
  obtain ⟨h_arg_13585, h_arg_11290⟩ := exists_scale_exponent_1
  refine ⟨h_arg_7648 + h_arg_12563 + h_arg_13585, fun ce hce A => ?_⟩
  obtain ⟨C, cartier_operator_of_perfect_field, hq⟩ := h_mem_2440 ce (by omega) (A + 1)
  obtain ⟨c₂, hmo⟩ := h_mem_1248 ce (cartier_operator_of_perfect_field + 1)
  set s : ℕ := cartier_operator_of_perfect_field + c₂ + h_arg_13585 + 20 * ce + 729 * A + 20000 with hs
  refine ⟨C, 1000000 * s * s, ?_⟩
  intro w sc g hR h_loc_999 hG h_loc_22471 h_le_4697 he Θ r m k hm1 uniform_intermediate_valuation_condition_1 hrn h_loc_3961 hΘ theta_pow_le_scale_1 h_loc_24771 hβ hη ϖ i₀ hi₀ h_loc_8597 hϖ f hf hft
  set c : ℕ := 1000000 * s * s with hc
  have hs1 : 1 ≤ s := by omega
  have h_le_8591 : 10000 + 20 * ce ≤ s := by omega
  have aev_102 : 1000000 * s ≤ c := Nat.le_mul_of_pos_right _ hs1
  have hss : s * s ≤ c := by
    rw [hc, mul_assoc]
    exact Nat.le_mul_of_pos_left (s * s) (by norm_num)
  have hcs : s ≤ c := le_trans (Nat.le_mul_of_pos_left s (by norm_num)) aev_102
  have h_loc_4405 : (cartier_operator_of_perfect_field + c₂ + 9) * cartier_operator_of_perfect_field ≤ c := le_trans (Nat.mul_le_mul (by omega) (by omega)) hss
  have h_loc_15676 : ∀ a : ℕ, a ≤ s → a * 1000000 ≤ c := fun a ha =>
    le_trans (Nat.mul_le_mul_right _ ha) (by rw [mul_comm]; exact aev_102)
  have h_loc_13464 : ∀ a : ℕ, a ≤ s → 1000 * a ≤ c := fun a ha =>
    le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left a (by norm_num : 1000 ≤ 1000000)) (h_loc_15676 a ha)
  have hle : ∀ a : ℕ, a ≤ s → a ≤ c := fun a ha => le_trans ha hcs
  have hc0 : c ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by omega : 0 < s) hcs)
  have h_le_3767 : 0 < Θ := by linarith
  have h_le_5806 : 1 ≤ Θ := by linarith
  have pol_110 : 1 ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : 0 < sc.T := by linarith
  have ten_101 : ∀ a : ℕ, a ≤ c → Θ ^ a ≤ sc.T := fun a ha => (pow_le_pow_right₀ h_le_5806 ha).trans theta_pow_le_scale_1
  have scaled_root_bound : ∀ a : ℕ, 1000 * a ≤ c → Θ ^ a ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro a ha
    calc Θ ^ a = Θ ^ ((a : ℕ) : ℝ) := (Real.rpow_natCast Θ a).symm
      _ ≤ Θ ^ ((c : ℝ) * (1 / 1000)) := by
          refine Real.rpow_le_rpow_of_exponent_le h_le_5806 ?_
          have : (1000 * a : ℕ) ≤ (c : ℕ) := ha
          have h' : ((1000 * a : ℕ) : ℝ) ≤ c := by exact_mod_cast this
          push_cast at h'
          linarith
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := rpow_mul_le_of_pow_le h_le_3767.le theta_pow_le_scale_1 (by norm_num)
  have h_loc_3391 : Θ ≤ Θ ^ 3 := le_self_pow₀ h_le_5806 (by norm_num)
  have h_le_2888 : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ h_le_3767.le
  have h_le_1350 : 5 * Θ + 4 ≤ Θ ^ 2 := by rw [sq]; linarith
  have h_le_1699 : 1 ≤ g.β := by
    have h1 : 1 ≤ sc.T ^ c := one_le_pow₀ pol_110
    exact h1.trans h_loc_999.2.2.1
  have h_loc_8098 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have continuous_matrix_eq : 1 ≤ sc.G := by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]
  have h_loc_3331 : ∀ a : ℕ, a ≤ c → sc.G ^ a ≤ sc.ω.Λ := fun a ha => (pow_le_pow_right₀ continuous_matrix_eq ha).trans h_le_4697
  have h_le_4866 : ∀ a : ℕ, a ≤ c → (g.β * sc.T) ^ a ≤ sc.G := fun a ha => (pow_le_pow_right₀ h_loc_8098 ha).trans hG
  have h_loc_16964 : m ≤ r := by omega
  have hrR : (r : ℝ) = m + k := by exact_mod_cast uniform_intermediate_valuation_condition_1.symm
  obtain ⟨q, q', N₁, R, iq, h_arg_645, iN, J, continuous_measure_condition_3, hN₁, h_arg_370, h_loc_10235, hlq, h_loc_8319, h_loc_5409, hR1, h_le_389⟩ :=
    hmo c (hle _ (by omega)) w sc g (com_125.FiniteMeasureScaleBounds.mono (by omega) hR) h_loc_999 hG h_loc_22471 h_le_4697 he Θ r m k hm1 uniform_intermediate_valuation_condition_1 hrn h_loc_3961 hΘ theta_pow_le_scale_1 h_loc_24771 hβ
      hη ϖ i₀ ⌈C * Real.log Θ / g.η⌉₊ hi₀ h_loc_8597 hϖ f hf hft
  haveI := iq
  haveI := h_arg_645
  haveI := iN
  have h_mem_1226 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_loc_12463 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have h_le_1119 : (1 : ℝ) ≤ N₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
  have h_inj_131 : (1 : ℝ) ≤ Θ ^ (((cartier_operator_of_perfect_field + 1 : ℕ) : ℝ) * Θ) := Real.one_le_rpow h_le_5806 (by positivity)
  have h_loc_9081 : (N₁ : ℝ) ≤ q' := le_trans (le_mul_of_one_le_right (by positivity) h_inj_131) h_arg_370
  have h_loc_9645 : (q' : ℝ) ≤ q := by
    refine le_trans ?_ h_loc_10235
    have h3 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
    have hr1 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h1 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 hr1) h_ne_zero_1243
    calc (q' : ℝ) = q' * 1 := by ring
      _ ≤ q' * (3 ^ r * (r + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
  have h_le_5005 : 0 ≤ Real.log q := Real.log_nonneg h_mem_1226
  have h_loc_5769 : Real.log q' ≤ Real.log q := Real.log_le_log (by linarith) h_loc_9645
  have h_ne_zero_180 : Real.log N₁ ≤ Real.log q := Real.log_le_log (by linarith) (h_loc_9081.trans h_loc_9645)
  set Z : ℝ := ((cartier_operator_of_perfect_field + c₂ + 6 : ℕ) : ℝ) * Θ ^ 3 with int_109
  have h_le_7599 : 0 ≤ Θ ^ 3 := (pow_pos h_le_3767 3).le
  have h_loc_23581 : Θ ^ 3 ≤ Z :=
    le_mul_of_one_le_left h_le_7599 (by exact_mod_cast (by omega : 1 ≤ cartier_operator_of_perfect_field + c₂ + 6))
  have h_loc_4571 : Z ≤ Θ ^ (cartier_operator_of_perfect_field + c₂ + 9) := by
    rw [int_109, show cartier_operator_of_perfect_field + c₂ + 9 = (cartier_operator_of_perfect_field + c₂ + 6) + 3 by omega, pow_add]
    exact mul_le_mul_of_nonneg_right (nat_cast_le_pow_of_two_le_1 (by linarith) _) h_le_7599
  have h_le_2228 : Real.log q ≤ Z := by
    refine hlq.trans ?_
    rw [int_109]
    refine mul_le_mul_of_nonneg_right ?_ h_le_7599
    push_cast
    linarith
  have h_le_5451 : 100 ≤ Z := by linarith
  have hZT : Z ^ 1000000 ≤ sc.T := by
    calc Z ^ 1000000 ≤ (Θ ^ (cartier_operator_of_perfect_field + c₂ + 9)) ^ 1000000 := pow_le_pow_left₀ (by linarith) h_loc_4571 _
      _ = Θ ^ ((cartier_operator_of_perfect_field + c₂ + 9) * 1000000) := (pow_mul _ _ _).symm
      _ ≤ sc.T := ten_101 _ (h_loc_15676 _ (by omega))
  have h_le_878 : Real.log q ^ cartier_operator_of_perfect_field ≤ sc.T := by
    calc Real.log q ^ cartier_operator_of_perfect_field ≤ (Θ ^ (cartier_operator_of_perfect_field + c₂ + 9)) ^ cartier_operator_of_perfect_field := pow_le_pow_left₀ h_le_5005 (h_le_2228.trans h_loc_4571) _
      _ = Θ ^ ((cartier_operator_of_perfect_field + c₂ + 9) * cartier_operator_of_perfect_field) := (pow_mul _ _ _).symm
      _ ≤ sc.T := ten_101 _ h_loc_4405
  have h_loc_5194 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hP := pow_pos h_le_3767 (cartier_operator_of_perfect_field + c₂ + 9)
    have h1 : Real.log q + Real.log q' ≤ Θ ^ (cartier_operator_of_perfect_field + c₂ + 10) := by
      calc Real.log q + Real.log q' ≤ 2 * Θ ^ (cartier_operator_of_perfect_field + c₂ + 9) := by linarith
        _ ≤ Θ ^ (cartier_operator_of_perfect_field + c₂ + 9) * Θ := by
          have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ)      ≤ Θ) hP.le
          linarith
        _ = Θ ^ (cartier_operator_of_perfect_field + c₂ + 10) := (pow_succ _ _).symm
    exact h1.trans (scaled_root_bound _ (h_loc_13464 _ (by omega)))
  have h_loc_22301 : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (m : ℝ) + k + 4 ≤ Θ ^ 2 := by rw [← hrR]; linarith
    exact this.trans (scaled_root_bound 2 (h_loc_13464 _ (by omega)))
  have h_loc_10017 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_loc_16964) h_loc_3961
  have h_loc_10326 : (5 * m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (by linarith : (5 * m : ℝ) + 4 ≤ Θ ^ 2).trans (scaled_root_bound 2 (h_loc_13464 _ (by omega)))
  have h_le_5467 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.2 ?_) h_loc_999.2.1
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (by omega : i₀ ≤ g.K)
    exact mul_le_mul_of_nonneg_right this g.inv_sq_pos.le
  have h_le_5400 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le)
  have h_loc_22088 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ pol_110 (hle 2 (by omega))).trans h_loc_999.2.2.1
  have h_le_2881 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.beta_condition.le h_le_5400
  have polynomial_relation_iff : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right sc.hundred_le_thirtieth_power adj_101.le
  have h_le_632 : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have h_le_1575 : g.β * sc.T ≤ sc.G := (le_self_pow₀ h_loc_8098 hc0).trans hG
  have h_le_4586 : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_le_5467 g.beta_condition.le
  have h_loc_12198 : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith
  have h_le_7490 : (R : ℝ) ≤ sc.G ^ 4 := h_le_389.trans (pow_le_pow_right₀ continuous_matrix_eq (by norm_num))
  have h_monic_31 : (3 : ℝ) ^ m * (m + 1) * q' * sc.T ^ 10 ≤ q := by
    refine le_trans ?_ h_loc_10235
    have h3 : (3 : ℝ) ^ m ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) h_loc_16964
    have hm' : (m : ℝ) + 1 ≤ r + 1 := by
      have : (m : ℝ) ≤ r := by exact_mod_cast h_loc_16964
      linarith
    have hA : (3 : ℝ) ^ m * (m + 1) ≤ 3 ^ r * (r + 1) := mul_le_mul h3 hm' (by positivity) (by positivity)
    have hB : (0 : ℝ) ≤ q' * sc.T ^ 10 := mul_nonneg (by positivity) (pow_nonneg adj_101.le _)
    calc (3 : ℝ) ^ m * (m + 1) * q' * sc.T ^ 10 = (3 ^ m * (m + 1)) * (q' * sc.T ^ 10) := by ring
      _ ≤ (3 ^ r * (r + 1)) * (q' * sc.T ^ 10) := mul_le_mul_of_nonneg_right hA hB
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
  have h_loc_16413 := hq w sc g (com_125.FiniteMeasureScaleBounds.mono (by omega) hR) (com_125.LogarithmicSums_1.admissible_scale_of_le h_loc_999 (hle _ (by omega)))
    (h_le_4866 cartier_operator_of_perfect_field (hle _ (by omega))) h_loc_22471 (h_loc_3331 cartier_operator_of_perfect_field (hle _ (by omega))) he Θ r m k hm1 uniform_intermediate_valuation_condition_1 hrn h_loc_3961 hΘ (ten_101 cartier_operator_of_perfect_field (hle _ (by omega))) h_loc_24771 hβ
    hη ϖ i₀ hi₀ h_loc_8597 hϖ f hf hft q q' N₁ R
    (le_trans (Real.rpow_le_rpow_of_exponent_le h_le_5806 (by push_cast; rw [add_mul, one_mul]; linarith)) hN₁)
    (le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h_le_5806 (by push_cast; rw [add_mul, one_mul]; linarith))
      (by positivity)) h_arg_370)
    h_loc_10235 h_le_878 h_loc_8319 h_loc_5409 hR1 h_le_389 J continuous_measure_condition_3
  have h_loc_22245 := h_arg_11290 w sc g (com_125.FiniteMeasureScaleBounds.mono (by omega) hR) (h_le_4866 h_arg_13585 (hle _ (by omega))) h_loc_22471 (h_loc_3331 h_arg_13585 (hle _ (by omega))) Θ r
    m k hm1 uniform_intermediate_valuation_condition_1 hrn h_loc_3961 hΘ (ten_101 h_arg_13585 (hle _ (by omega))) h_loc_24771 hβ hη ϖ i₀ h_loc_8597 hϖ f hf hft R hR1 h_le_7490 q q' h_loc_10235 h_loc_5194 h_loc_8319 J
  have h_loc_22492 := (compare_scaled_measures h_loc_22471 h_loc_22301 (ExtendedRiemannHypothesis_1.PrimeDistribution_2.ball_weight_sequence_bound g f hf)
    (ExtendedRiemannHypothesis_1.Full_1.PrimeMeasure_10.ball_weight_le_one g f) J h_monic_31 h_loc_5194 h_loc_8319 (h_loc_3331 100 (hle _ (by omega))) h_le_632 h_loc_12198 hR1 h_le_7490).1
  have h_le_5664 : Real.log N₁ ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans h_ne_zero_180 (le_trans (by linarith [Real.log_nonneg h_loc_12463]) h_loc_5194)
  have h_loc_6275 := unit_coordinate_approximation_bound h_loc_22471 g (by omega : m ≤ sc.n) h_loc_10326 i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ continuous_measure_condition_3 h_loc_5409
    h_le_5664
  have h_loc_20242 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := Real.rpow_nonneg adj_101.le _
  have h_le_781 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_191 : prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ Θ ^ (-((A : ℝ) + 10)) := by
    have h1 := rpow_neg_le_of_pow_le (x := (1 / 3 : ℝ) ^ 6) h_le_3767 theta_pow_le_scale_1 (by norm_num)
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le h_le_5806 ?_)
    have : ((729 * (A + 10) : ℕ) : ℝ) ≤ c := by exact_mod_cast le_trans (Nat.mul_le_mul_right _ (by norm_num : 729 ≤ 1000)) (h_loc_13464 (A + 10) (by omega))
    push_cast at this
    norm_num
    linarith
  have hu : 0 < Θ ^ (-(A : ℝ)) := Real.rpow_pos_of_pos h_le_3767 _
  have hlo_156 : Θ ^ (-((A : ℝ) + 10)) ≤ Θ ^ (-(A : ℝ)) / 10000 := by
    rw [show -((A : ℝ) + 10) = -(A : ℝ) + (-10) by ring, Real.rpow_add h_le_3767]
    have h_le_6662 : Θ ^ (-10 : ℝ) ≤ 1 / 10000 := by
      rw [Real.rpow_neg h_le_3767.le]
      have h2 : (10000 : ℝ) ≤ Θ ^ (10 : ℝ) := by
        have h3 : Θ ^ (2 : ℝ) ≤ Θ ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le h_le_5806 (by norm_num)
        rw [Real.rpow_two, sq] at h3
        have h4 : (100 : ℝ) * 100 ≤ Θ * Θ := mul_le_mul hΘ hΘ (by norm_num) h_le_3767.le
        linarith
      rw [one_div]
      exact inv_anti₀ (by norm_num) h2
    calc Θ ^ (-(A : ℝ)) * Θ ^ (-10 : ℝ) ≤ Θ ^ (-(A : ℝ)) * (1 / 10000) := mul_le_mul_of_nonneg_left h_le_6662 hu.le
      _ = Θ ^ (-(A : ℝ)) / 10000 := by ring
  have h1 : Θ ^ (-((A + 1 : ℕ) : ℝ)) ≤ Θ ^ (-(A : ℝ)) / 100 := by
    rw [show -((A + 1 : ℕ) : ℝ) = -(A : ℝ) + (-1) by push_cast; ring, Real.rpow_add h_le_3767, Real.rpow_neg_one]
    have h_loc_21736 : Θ⁻¹ ≤ 1 / 100 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hΘ
    calc Θ ^ (-(A : ℝ)) * Θ⁻¹ ≤ Θ ^ (-(A : ℝ)) * (1 / 100) := mul_le_mul_of_nonneg_left h_loc_21736 hu.le
      _ = Θ ^ (-(A : ℝ)) / 100 := by ring
  have ho : 10 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) := by
    have h_loc_2797 : (10 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := (by rw [pow_one]; linarith : (10 : ℝ) ≤ Θ ^ 1).trans (scaled_root_bound 1 (h_loc_13464 _ (by omega)))
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    calc 10 * sc.T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 5)) :=
          mul_le_mul_of_nonneg_right h_loc_2797 (Real.rpow_nonneg adj_101.le _)
      _ = sc.T ^ (1 / 1000 + -((1 / 3 : ℝ) ^ 5)) := (Real.rpow_add adj_101 _ _).symm
      _ ≤ sc.T ^ (-(1 / 400 : ℝ)) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_8337 : 1 / sc.T ≤ 10 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    have h_loc_21736 : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    rw [h_loc_21736]
    have h2 : sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    linarith [Real.rpow_nonneg adj_101.le (-((1 / 3 : ℝ) ^ 5))]
  have h_le_4907 : sc.τ ≠ 0 := sc.tau_pos.ne'
  have h_mem_1886 : sc.T / sc.τ ≤ g.β * sc.T := by
    have h_loc_21736 : sc.T / sc.τ ≤ sc.T / g.β⁻¹ :=
      div_le_div_of_nonneg_left adj_101.le (inv_pos.2 g.beta_condition) hR.1.2
    rw [div_inv_eq_mul] at h_loc_21736
    linarith
  have h_le_2724 : g.β * sc.T ≤ Real.exp Θ := by
    rw [← Real.exp_log (by linarith : 0 < g.β * sc.T)]
    exact Real.exp_le_exp.2 hβ
  have h_le_7008 : Real.exp Θ ≤ Θ ^ (((cartier_operator_of_perfect_field + 1 : ℕ) : ℝ) * Θ) := by
    rw [Real.rpow_def_of_pos h_le_3767]
    apply Real.exp_le_exp.2
    have hl : 1 ≤ Real.log Θ := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hc1 : (1 : ℝ) ≤ ((cartier_operator_of_perfect_field + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ cartier_operator_of_perfect_field + 1)
    have hP : 1 ≤ Real.log Θ * ((cartier_operator_of_perfect_field + 1 : ℕ) : ℝ) := one_le_mul_of_one_le_of_one_le hl hc1
    calc Θ = 1 * Θ := by ring
      _ ≤ (Real.log Θ * ((cartier_operator_of_perfect_field + 1 : ℕ) : ℝ)) * Θ := mul_le_mul_of_nonneg_right hP h_le_3767.le
      _ = Real.log Θ * (((cartier_operator_of_perfect_field + 1 : ℕ) : ℝ) * Θ) := by ring
  have h_loc_21562 : (N₁ : ℝ) ≤ sc.τ / sc.T * q' := by
    have h_loc_24018 : 0 ≤ sc.τ / sc.T := div_nonneg sc.tau_pos.le adj_101.le
    calc (N₁ : ℝ) = sc.τ / sc.T * (N₁ * (sc.T / sc.τ)) := by field_simp
      _ ≤ sc.τ / sc.T * (N₁ * Θ ^ (((cartier_operator_of_perfect_field + 1 : ℕ) : ℝ) * Θ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_mem_1886.trans (h_le_2724.trans h_le_7008)) (by positivity)) h_loc_24018
      _ ≤ sc.τ / sc.T * q' := mul_le_mul_of_nonneg_left h_arg_370 h_loc_24018
  have h_le_2390 : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * N₁ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ adj_101]
    linarith
  have h_loc_12093 : ((((5 * r - k : ℕ) : ℝ≥0)) : ℝ) ≤ Z := by
    rw [NNReal.coe_natCast]
    have h_loc_21736 : ((5 * r - k : ℕ) : ℝ) ≤ 5 * r := by
      have : (5 * r - k : ℕ) ≤ 5 * r := Nat.sub_le _ _
      exact_mod_cast this
    have h_le_5678 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_le_5806 (by norm_num)
    linarith
  have h_loc_19068 : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ Z := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    have h_le_5678 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_le_5806 (by norm_num)
    linarith
  refine ⟨q', N₁, h_arg_645, iN, modular_invariant_family m k J q' ϖ R, Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (continuous_measure_condition_3 α).toEquivariantApproximation.toInv_100),
    sc.τ / sc.T, Θ ^ (-((A + 1 : ℕ) : ℝ)), 20 * prime_power_residue_family_condition.neg_mul_error_bound sc 6, 10 * prime_power_residue_family_condition.neg_mul_error_bound sc 5, Z, ?_⟩
  have h_le_187 : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := h_loc_3331 (10000 + 20 * ce) (hle _ h_le_8591)
  refine ⟨h_le_5451, hZT, h_loc_24771.trans (h_loc_3391.trans h_loc_23581), h_le_187, div_pos sc.tau_pos adj_101, div_le_self sc.tau_pos.le pol_110,
    h_le_2390, h_ne_zero_180.trans h_le_2228, h_loc_21562, h_loc_5769.trans h_le_2228, h_loc_12093, h_loc_19068, h_loc_16413, ?_, ?_, ?_, h_loc_22245, ?_, ?_, ?_⟩
  · exact ho
  · exact FiniteIndexData.cartier_image_condition_mono h_loc_22492 (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)) (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)) le_rfl
  · exact FiniteIndexData.cartier_image_condition_mono h_loc_6275.2 (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)) (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)) h_le_8337
  · exact siegel_prime_residue_comparison h_loc_6275.1 (by linarith)
  · linarith
  · linarith

end ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates
