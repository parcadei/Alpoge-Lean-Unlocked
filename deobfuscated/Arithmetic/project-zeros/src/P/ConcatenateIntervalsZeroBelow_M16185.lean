module
public import P.FiniteMeasureScaleBounds_M03453
public import P.MeasurableConcatenateIntervals_M64885
public import P.ExistsMeasureScaleConstant_M67933

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeMeasure_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1 ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

theorem weight_le_one_and_vanish {r : ℕ} {η : ℝ} {k₀ : ℤ} (hr : 1 ≤ r) {ω : RootEnumerationCertificate} {i : ℕ}
    (hle : ∀ j k, ω j k ≤ matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k) : (∀ j k, ω j k ≤ 1) ∧ ∀ j k, r ≤ j → ω j k = 0 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨fun j k => ?_, fun j k hj => ?_⟩
  · refine (hle j k).trans ?_
    unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  · refine le_antisymm ((hle j k).trans (le_of_eq ?_)) (by positivity)
    have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr0]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have h_loc_17545 : ¬ j < r := by omega
    unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
    split_ifs <;> simp_all

theorem concatenate_intervals_zero_below {h η : ℝ} (hh : 0 < h) (hη : 0 < η) {T : RootEnumerationCertificate}
    (hT : ∀ j k, ¬ matrix_family_prime_weight_condition.admissible_scale_index η k → T j k = 0) {μ : ℝ} (hμ : μ < 6 / 5 * h) (j : ℕ) :
    T.concatenate_intervals h η j μ = 0 := by
  unfold RootEnumerationCertificate.concatenate_intervals
  split_ifs with h0
  · apply hT
    intro hB
    have hk : (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) < Real.log (μ / h) / η := by
      push_cast
      linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
    have h1 : (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η < Real.log (μ / h) := (lt_div_iff₀ hη).mp hk
    have h2 : Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η) < μ / h := by
      calc Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η) < Real.exp (Real.log (μ / h)) :=
            Real.exp_lt_exp.mpr h1
        _ = μ / h := Real.exp_log (div_pos h0 hh)
    have h3 : μ / h < 6 / 5 := by
      rw [div_lt_iff₀ hh]
      linarith
    linarith [hB.1]
  · rfl

theorem prime_scale_measure_estimate : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ} {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    (∀ α j k, (h_loc_23096 α j k : ℝ) ≤ r * ((h_loc_23096 α j k : ℝ) - h_loc_23096 α (j + 1) k)) →
    (∀ α j k, h_loc_23096 α j k ≤ matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ α.2 j k) → (∀ α j k, ¬ matrix_family_prime_weight_condition.admissible_scale_index η k → h_loc_23096 α j k = 0) →
    ∀ P ∈ sc.ω.S, ∀ α : Φ × Fin (r + 1), ∃ L : Non_100 (P : ℕ) sc.n, (L.a : ℝ) = scale_by_seven_fifths h ∧
      L.b = (h_loc_23096 α).concatenate_intervals h η ∧ L.c = RootEnumerationCertificate.concatenate_intervals (fun j k => (r : ℝ≥0) * h_loc_23096 α j k) h η ∧
      ∀ j μ, μ ∉ real_parameter_region (L.a : ℝ) → L.b j μ = 0 ∧ L.c j μ = 0 := by
  obtain ⟨c, hc⟩ := exists_measure_scale_constant
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc h_loc_23096 hN hR hst hle hb P hP α
  obtain ⟨h_loc_17721, h_loc_13889⟩ := weight_le_one_and_vanish hN.one_le_rank (hle α)
  obtain ⟨_, hp2, h2, h_loc_18809, -⟩ := hc hN hR P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hh := hN.h_pos
  have hη := hN.inv_sq_pos
  have matrix_comparison_of_local_data : (k₀ : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hN.initial_index_nonpos) hη.le
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : h * Real.exp (k₀ * η) ≤ h := mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr matrix_comparison_of_local_data)
  obtain ⟨L, ha, -, -, hbL, extension_size_le⟩ := mem_prime_power_measure_interval hN (p := (P : ℕ)) (n := sc.n) (lo := 2) le_rfl hp2 hR.r_le
    (by linarith) (fun μ h1 h3 => h_loc_18809 μ (by linarith) (by linarith)) (hst α) h_loc_17721 h_loc_13889 (hb α)
  refine ⟨L, ha, hbL, extension_size_le, fun j μ hμ => ?_⟩
  have hμ' : μ < 6 / 5 * h := by
    simp only [real_parameter_region, Set.mem_setOf_eq, not_le] at hμ
    rw [ha] at hμ
    unfold scale_by_seven_fifths at hμ
    norm_num at hμ
    linarith
  refine ⟨?_, ?_⟩
  · rw [hbL]
    exact concatenate_intervals_zero_below hh hη (hb α) hμ' j
  · rw [extension_size_le]
    exact concatenate_intervals_zero_below hh hη (fun j k hk => by simp [hb α j k hk]) hμ' j

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeMeasure_4
