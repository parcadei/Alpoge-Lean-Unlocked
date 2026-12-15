module

public import P.AffineRelationSystem_M78906
public import P.LocalExponentSumSubCorrection_M52190

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3

open com_125

def interval_ball_data {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50) (k₀ k₁ : ℤ) : FiniteSetWithZeroAndFinset :=
  ⟨h * Real.exp (k₀ * η), η, (k₁ - k₀).toNat, by positivity, hη, complex_coordinates⟩

theorem mem_exp_interval_iff {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50) (k₀ k₁ : ℤ) (i : ℕ) (μ : ℝ) :
    μ ∈ (interval_ball_data hh hη complex_coordinates k₀ k₁).tendsto_centered_value_log i ↔ 0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 = k₀ + i := by
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, interval_ball_data, Set.mem_Ioc]
  have e1 : h * Real.exp (k₀ * η) * Real.exp (i * η) = h * Real.exp (((k₀ + i : ℤ) : ℝ) * η) := by
    rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
  have e2 : h * Real.exp (k₀ * η) * Real.exp ((i + 1) * η) =
      h * Real.exp ((((k₀ + i : ℤ) : ℝ) + 1) * η) := by
    rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
  rw [e1, e2, sub_eq_iff_eq_add, Int.ceil_eq_iff]
  constructor
  · rintro ⟨hl, hr⟩
    have hμ : 0 < μ := lt_trans (by positivity) hl
    refine ⟨hμ, ?_, ?_⟩
    · have := Real.log_lt_log (by positivity) hl
      rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      rw [Real.log_div hμ.ne' hh.ne', lt_div_iff₀ hη]
      push_cast at this ⊢
      linarith
    · have := Real.log_le_log hμ hr
      rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      rw [Real.log_div hμ.ne' hh.ne', div_le_iff₀ hη]
      push_cast at this ⊢
      linarith
  · rintro ⟨hμ, hl, hr⟩
    rw [Real.log_div hμ.ne' hh.ne', lt_div_iff₀ hη] at hl
    rw [Real.log_div hμ.ne' hh.ne', div_le_iff₀ hη] at hr
    push_cast at hl hr
    constructor
    · rw [← Real.exp_log hμ, ← Real.exp_log hh, ← Real.exp_add]
      exact Real.exp_lt_exp.2 (by push_cast; linarith)
    · rw [← Real.exp_log hμ, ← Real.exp_log hh, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by push_cast; linarith)

theorem finite_ball_estimate (P : RootEnumerationCertificate) {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AffineRelationSystem m k₀ k₁) {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (complex_coordinates : η ≤ 1 / 50) :
    nonnegative_function_family_bound m (P.concatenate_intervals h η) ∧ (∀ j μ, P.concatenate_intervals h η j μ ≤ 1) ∧
      (interval_ball_data hh hη complex_coordinates k₀ k₁).is_ball_bound (P.concatenate_intervals h η) ∧
      ∀ j μ, P.concatenate_intervals h η j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + (interval_ball_data hh hη complex_coordinates k₀ k₁).K),
        μ ∈ (interval_ball_data hh hη complex_coordinates k₀ k₁).tendsto_centered_value_log i := by
  obtain ⟨hanti, hle, house_zero_2, hsupp⟩ := hP
  have hsup : ∀ j μ, P.concatenate_intervals h η j μ ≠ 0 → ∃ i < (interval_ball_data hh hη complex_coordinates k₀ k₁).K,
      μ ∈ (interval_ball_data hh hη complex_coordinates k₀ k₁).tendsto_centered_value_log i := by
    intro j μ eva_108
    unfold RootEnumerationCertificate.concatenate_intervals at eva_108
    split_ifs at eva_108 with hμ
    · obtain ⟨matrix_comparison_of_local_data, val_151⟩ := hsupp j _ eva_108
      refine ⟨(⌈Real.log (μ / h) / η⌉ - 1 - k₀).toNat, ?_, ?_⟩
      · show _ < (k₁ - k₀).toNat
        omega
      · rw [mem_exp_interval_iff]
        exact ⟨hμ, by omega⟩
    · exact absurd rfl eva_108
  have h_le_3549 : ∀ j μ, P.concatenate_intervals h η j μ ≤ 1 := by
    intro j μ
    unfold RootEnumerationCertificate.concatenate_intervals
    split_ifs
    · exact hle _ _
    · exact zero_le_one
  refine ⟨⟨fun j => ?_, ⟨1, h_le_3549⟩, fun j μ => ?_, fun j hj => ?_⟩, h_le_3549, ⟨?_, ?_⟩, ?_⟩
  · have hc : Measurable fun μ : ℝ => ⌈Real.log (μ / h) / η⌉ :=
      Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)
    unfold RootEnumerationCertificate.concatenate_intervals
    exact Measurable.ite measurableSet_Ioi ((measurable_of_countable fun k : ℤ => P j (k - 1)).comp hc)
      measurable_const
  · unfold RootEnumerationCertificate.concatenate_intervals
    split_ifs
    · exact hanti _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold RootEnumerationCertificate.concatenate_intervals
    split_ifs
    · exact house_zero_2 _ _ hj
    · rfl
  · intro j i _ μ hμ μ' hμ'
    rw [mem_exp_interval_iff] at hμ hμ'
    unfold RootEnumerationCertificate.concatenate_intervals
    rw [if_pos hμ.1, if_pos hμ'.1, hμ.2, hμ'.2]
  · intro j μ hoff
    by_contra eva_108
    obtain ⟨i, hi, hμ⟩ := hsup j μ eva_108
    exact hoff i hi hμ
  · intro j μ eva_108
    obtain ⟨i, hi, hμ⟩ := hsup j μ eva_108
    exact ⟨i, Finset.mem_Ico.2 ⟨Nat.zero_le _, by simpa using hi⟩, hμ⟩

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3
