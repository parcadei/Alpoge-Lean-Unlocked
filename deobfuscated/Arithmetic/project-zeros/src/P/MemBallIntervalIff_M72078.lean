module
public import P.FiniteBallParameters_M52628
public import P.SiegelScaleEstimate_M48164

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities ExtendedRiemannHypothesis_1.Full_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

variable {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50) (kl linear_approximation_filter : ℕ)

private theorem mem_ball_interval_iff {i : ℕ} {μ : ℝ} :
    μ ∈ (finite_ball_parameters h η hh hη complex_coordinates kl linear_approximation_filter).tendsto_centered_value_log i ↔ 0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 + kl = i := by
  have e1 : h * Real.exp (-(kl * η)) * Real.exp (i * η) = h * Real.exp (((i : ℝ) - kl) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e2 : h * Real.exp (-(kl * η)) * Real.exp ((i + 1) * η) = h * Real.exp (((i : ℝ) - kl + 1) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, finite_ball_parameters, Set.mem_Ioc, e1, e2]
  constructor
  · rintro ⟨h1, h2⟩
    have hμ : 0 < μ := lt_trans (by positivity) h1
    refine ⟨hμ, ?_⟩
    have hq : 0 < μ / h := div_pos hμ hh
    have l1 : ((i : ℝ) - kl) * η < Real.log (μ / h) := by
      rw [Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hh]
      linarith
    have exists_square_decomposition_of_quartic : Real.log (μ / h) ≤ ((i : ℝ) - kl + 1) * η := by
      rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hh]
      linarith
    have hc : ⌈Real.log (μ / h) / η⌉ = (i : ℤ) - kl + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor
      · rw [lt_div_iff₀ hη]
        linarith
      · rw [div_le_iff₀ hη]
        linarith
    omega
  · rintro ⟨hμ, hc⟩
    have hc' : ⌈Real.log (μ / h) / η⌉ = (i : ℤ) - kl + 1 := by omega
    rw [Int.ceil_eq_iff] at hc'
    push_cast at hc'
    obtain ⟨c1, c2⟩ := hc'
    rw [lt_div_iff₀ hη] at c1
    rw [div_le_iff₀ hη] at c2
    have hq : 0 < μ / h := div_pos hμ hh
    have l1 := (Real.lt_log_iff_exp_lt hq).1 (by linarith : ((i : ℝ) - kl) * η < Real.log (μ / h))
    have exists_square_decomposition_of_quartic := (Real.log_le_iff_le_exp hq).1 (by linarith : Real.log (μ / h) ≤ ((i : ℝ) - kl + 1) * η)
    rw [lt_div_iff₀ hh] at l1
    rw [div_le_iff₀ hh] at exists_square_decomposition_of_quartic
    constructor <;> linarith

private theorem interval_indicator_eq_zero (S : Finset ℕ) (F : ℕ → ℝ≥0) {μ : ℝ}
    (h0 : ∀ i ∈ S, μ ∉ (finite_ball_parameters h η hh hη complex_coordinates kl linear_approximation_filter).tendsto_centered_value_log i) :
    ∑ i ∈ S, F i * ((finite_ball_parameters h η hh hη complex_coordinates kl linear_approximation_filter).tendsto_centered_value_log i).indicator 1 μ = 0 := by
  classical
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Set.indicator_apply, if_neg (h0 i hi), mul_zero]

private theorem sum_interval_indicators_eq_ite (S : Finset ℕ) (F : ℕ → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) (n : ℕ)
    (hn : ⌈Real.log (μ / h) / η⌉ - 1 + kl = n) :
    ∑ i ∈ S, F i * ((finite_ball_parameters h η hh hη complex_coordinates kl linear_approximation_filter).tendsto_centered_value_log i).indicator 1 μ = if n ∈ S then F n else 0 := by
  classical
  by_cases hnS : n ∈ S
  · rw [if_pos hnS, Finset.sum_eq_single n]
    · rw [Set.indicator_apply, if_pos ((mem_ball_interval_iff hh hη complex_coordinates kl linear_approximation_filter).2 ⟨hμ, hn⟩), Pi.one_apply, mul_one]
    · intro i _ combine_arithmetic_bounds
      rw [Set.indicator_apply, if_neg, mul_zero]
      intro hm
      have := ((mem_ball_interval_iff hh hη complex_coordinates kl linear_approximation_filter).1 hm).2
      exact combine_arithmetic_bounds (by omega)
    · intro h
      exact absurd hnS h
  · rw [if_neg hnS]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Set.indicator_apply, if_neg, mul_zero]
    intro hm
    have := ((mem_ball_interval_iff hh hη complex_coordinates kl linear_approximation_filter).1 hm).2
    have combine_arithmetic_bounds : i = n := by omega
    exact hnS (combine_arithmetic_bounds ▸ hi)

def root_certificate_family (f : ℕ → ℕ) : RootEnumerationCertificate := fun j k =>
  if 0 ≤ k + kl ∧ k + kl < kl + linear_approximation_filter ∧ j < f (k + kl).toNat then 1 else 0

def root_certificate_of_finset (U : Finset ℕ) (r l : ℕ) : RootEnumerationCertificate := fun j k =>
  if 0 ≤ k + kl ∧ k + kl < kl + linear_approximation_filter ∧ (k + kl).toNat ∈ U then ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) else 0

def indexed_root_enumeration_certificate (m i : ℕ) : RootEnumerationCertificate := fun j k =>
  if 0 ≤ k ∧ k < linear_approximation_filter then ((m - i - j : ℕ) : ℝ≥0) / (5 * m : ℝ≥0)
  else if -(kl : ℤ) ≤ k ∧ k < 0 then (if j < m then 1 else 0) else 0

theorem root_certificate_interval_comparison (f : ℕ → ℕ) :
    ball_weight_sequence (finite_ball_parameters h η hh hη complex_coordinates kl linear_approximation_filter) f = RootEnumerationCertificate.concatenate_intervals (root_certificate_family kl linear_approximation_filter f) h η := by
  funext j μ
  have hF : ∀ i, (if j < f i then ((finite_ball_parameters h η hh hη complex_coordinates kl linear_approximation_filter).tendsto_centered_value_log i).indicator 1 μ else 0 : ℝ≥0) =
      (if j < f i then 1 else 0) * ((finite_ball_parameters h η hh hη complex_coordinates kl linear_approximation_filter).tendsto_centered_value_log i).indicator 1 μ := by
    intro i
    split_ifs <;> simp
  have hK : (finite_ball_parameters h η hh hη complex_coordinates kl linear_approximation_filter).K = kl + linear_approximation_filter := rfl
  simp only [ball_weight_sequence, RootEnumerationCertificate.concatenate_intervals, root_certificate_family]
  rw [Finset.sum_congr rfl fun i _ => hF i, hK]
  by_cases hμ : 0 < μ
  · rw [if_pos hμ]
    rcases lt_or_ge (⌈Real.log (μ / h) / η⌉ - 1 + kl) 0 with hz | hz
    · rw [interval_indicator_eq_zero hh hη complex_coordinates kl linear_approximation_filter _ _ fun i _ hm => by
        have := ((mem_ball_interval_iff hh hη complex_coordinates kl linear_approximation_filter).1 hm).2
        omega]
      rw [if_neg (by omega)]
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz
      rw [sum_interval_indicators_eq_ite hh hη complex_coordinates kl linear_approximation_filter _ _ hμ n hn, hn]
      simp only [Finset.mem_range, Int.toNat_natCast]
      by_cases h1 : n < kl + linear_approximation_filter
      · rw [if_pos h1]
        by_cases h2 : j < f n
        · rw [if_pos h2, if_pos ⟨by omega, by omega, h2⟩]
        · rw [if_neg h2, if_neg fun h => h2 h.2.2]
      · rw [if_neg h1, if_neg fun h => h1 (by omega)]
  · rw [if_neg hμ]
    exact interval_indicator_eq_zero hh hη complex_coordinates kl linear_approximation_filter _ _ fun i _ hm => hμ ((mem_ball_interval_iff hh hη complex_coordinates kl linear_approximation_filter).1 hm).1

theorem concatenate_filter_profile (U : Finset ℕ) (r l : ℕ) :
    finite_ball_weight_1 (finite_ball_parameters h η hh hη complex_coordinates kl linear_approximation_filter) U r l = RootEnumerationCertificate.concatenate_intervals (root_certificate_of_finset kl linear_approximation_filter U r l) h η := by
  funext j μ
  have hK : (finite_ball_parameters h η hh hη complex_coordinates kl linear_approximation_filter).K = kl + linear_approximation_filter := rfl
  have hF : ∀ i, (((r - (l + j) : ℕ) : ℝ≥0) / ((r : ℝ≥0) * ((finite_ball_parameters h η hh hη complex_coordinates kl linear_approximation_filter).tendsto_centered_value_log i).indicator 1 μ) :
      ℝ≥0) = ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) * ((finite_ball_parameters h η hh hη complex_coordinates kl linear_approximation_filter).tendsto_centered_value_log i).indicator 1 μ := by
    intro i
    classical
    rw [Set.indicator_apply]
    split_ifs <;> simp
  simp only [finite_ball_weight_1, RootEnumerationCertificate.concatenate_intervals, root_certificate_of_finset, smul_eq_mul, hK]
  rw [Finset.sum_congr rfl fun i _ => hF i]
  by_cases hμ : 0 < μ
  · rw [if_pos hμ]
    rcases lt_or_ge (⌈Real.log (μ / h) / η⌉ - 1 + kl) 0 with hz | hz
    · rw [interval_indicator_eq_zero hh hη complex_coordinates kl linear_approximation_filter _ _ fun i _ hm => by
        have := ((mem_ball_interval_iff hh hη complex_coordinates kl linear_approximation_filter).1 hm).2
        omega]
      rw [if_neg (by omega)]
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz
      rw [sum_interval_indicators_eq_ite hh hη complex_coordinates kl linear_approximation_filter _ (fun _ => ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0)) hμ n hn, hn]
      simp only [Finset.mem_filter, Int.toNat_natCast]
      by_cases h1 : n ∈ U ∧ n < kl + linear_approximation_filter
      · rw [if_pos h1, if_pos ⟨by omega, by omega, h1.1⟩]
      · rw [if_neg h1, if_neg fun h => h1 ⟨h.2.2, by omega⟩]
  · rw [if_neg hμ]
    exact interval_indicator_eq_zero hh hη complex_coordinates kl linear_approximation_filter _ _ fun i _ hm => hμ ((mem_ball_interval_iff hh hη complex_coordinates kl linear_approximation_filter).1 hm).1

theorem root_enumeration_concatenate {κ m : ℕ} (α : NormalizedWeightCoordinates κ m) :
    finite_ball_weight_3 (finite_ball_parameters h η hh hη complex_coordinates kl linear_approximation_filter) kl kl linear_approximation_filter α = RootEnumerationCertificate.concatenate_intervals (indexed_root_enumeration_certificate kl linear_approximation_filter m α.2) h η := by
  funext j μ
  simp only [finite_ball_weight_3, RootEnumerationCertificate.concatenate_intervals, indexed_root_enumeration_certificate, Nat.sub_self]
  by_cases hμ : 0 < μ
  · rw [if_pos hμ]
    rcases lt_or_ge (⌈Real.log (μ / h) / η⌉ - 1 + kl) 0 with hz | hz
    · rw [interval_indicator_eq_zero hh hη complex_coordinates kl linear_approximation_filter _ _ fun i _ hm => by
        have := ((mem_ball_interval_iff hh hη complex_coordinates kl linear_approximation_filter).1 hm).2
        omega]
      rw [if_neg (by omega), if_neg (by omega)]
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz
      rw [sum_interval_indicators_eq_ite hh hη complex_coordinates kl linear_approximation_filter _ _ hμ n hn]
      generalize ⌈Real.log (μ / h) / η⌉ - 1 = c at hn ⊢
      simp only [Finset.mem_Ico]
      split_ifs <;> first | rfl | (exfalso; omega)
  · rw [if_neg hμ]
    exact interval_indicator_eq_zero hh hη complex_coordinates kl linear_approximation_filter _ _ fun i _ hm => hμ ((mem_ball_interval_iff hh hη complex_coordinates kl linear_approximation_filter).1 hm).1

theorem remaining_ratio_eq_separator {r : ℕ} (hr : 1 ≤ r) (l j : ℕ) (k : ℤ) :
    ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) = exists_integral_adjoint_separator r l j k := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  simp only [exists_integral_adjoint_separator]
  rw [← NNReal.coe_inj, NNReal.coe_div, Real.coe_toNNReal', NNReal.coe_natCast, NNReal.coe_natCast]
  rcases le_or_gt (l + j) r with h | h
  · rw [Nat.cast_sub h, max_eq_left]
    · push_cast
      rw [sub_div, div_self hr'.ne']
    · rw [sub_nonneg, div_le_one hr']
      exact_mod_cast h
  · rw [show r - (l + j) = 0 by omega, Nat.cast_zero, zero_div, max_eq_right]
    rw [sub_nonpos, le_div_iff₀ hr', one_mul]
    exact_mod_cast h.le

theorem scale_root_certificate_identity {m : ℕ} (hm : 1 ≤ m) (h_loc_10353 : linear_approximation_filter = ⌈Real.log 2 / η⌉₊) (i j : ℕ) (k : ℤ) :
    (0 ≤ k → k < linear_approximation_filter → indexed_root_enumeration_certificate kl linear_approximation_filter m i j k = exists_integral_adjoint_separator m i j k / 5) ∧
      min 1 (5 * indexed_root_enumeration_certificate kl linear_approximation_filter m i j k) = root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) i j k := by
  have height_ratio_le : ((m - i - j : ℕ) : ℝ≥0) / (5 * m : ℝ≥0) = exists_integral_adjoint_separator m i j k / 5 := by
    rw [← remaining_ratio_eq_separator hm i j k, Nat.sub_sub, div_div, mul_comm (5 : ℝ≥0)]
  have hK : (0 ≤ k ∧ k < (linear_approximation_filter : ℤ)) ↔ (0 ≤ k ∧ k < ⌈Real.log 2 / η⌉) := by
    constructor
    · rintro ⟨h0, h1⟩
      lift k to ℕ using h0
      refine ⟨by omega, ?_⟩
      rw [Int.lt_ceil]
      have : k < ⌈Real.log 2 / η⌉₊ := by rw [← h_loc_10353]; exact_mod_cast h1
      exact_mod_cast Nat.lt_ceil.1 this
    · rintro ⟨h0, h1⟩
      lift k to ℕ using h0
      refine ⟨by omega, ?_⟩
      rw [Int.lt_ceil] at h1
      have : k < ⌈Real.log 2 / η⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h1)
      rw [← h_loc_10353] at this
      exact_mod_cast this
  have hom : exists_integral_adjoint_separator m i j k ≤ 1 := by
    simp only [exists_integral_adjoint_separator]
    rw [Real.toNNReal_le_one]
    have : 0 ≤ ((i : ℝ) + j) / m := by positivity
    linarith
  refine ⟨fun h0 h1 => ?_, ?_⟩
  · simp only [indexed_root_enumeration_certificate]
    rw [if_pos ⟨h0, h1⟩, height_ratio_le]
  · simp only [indexed_root_enumeration_certificate, root_enumeration_certificate_at_scale_1]
    by_cases hA : 0 ≤ k ∧ k < (linear_approximation_filter : ℤ)
    · rw [if_pos hA, if_pos (hK.1 hA), height_ratio_le, mul_div_cancel₀ _ (by norm_num : (5 : ℝ≥0) ≠ 0)]
      exact min_eq_right hom
    · rw [if_neg hA, if_neg fun h => hA (hK.2 h)]
      split_ifs <;> simp

end ExtendedRiemannHypothesis_1.Base
