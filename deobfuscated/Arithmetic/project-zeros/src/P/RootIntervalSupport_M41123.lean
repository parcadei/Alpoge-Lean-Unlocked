module
public import P.FamilyCoordinateLeRank_M49100
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.NegMulErrorBound_M48366
public import P.RationalBoxApproximation_M51188
public import P.ExistsUniformWeightPowerBound_M38826
public import P.FinsetSumZero_M61436

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.IntegrableLogBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

theorem integral_div_le_log {h c : ℝ} (hh : 0 < h) (hc : 1 ≤ c) {f : ℝ → ℝ} (eq_zero_of_rat_mul_integral : ∀ μ, 0 ≤ f μ)
    (hf1 : ∀ μ, f μ ≤ 1) (hs : ∀ μ, 0 < μ → f μ ≠ 0 → h < μ ∧ μ ≤ c * h) :
    ∫ μ in Set.Ioi (0 : ℝ), f μ / μ ≤ Real.log c := by
  have hch : h ≤ c * h := le_mul_of_one_le_left hh.le hc
  have hI : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc h (c * h)) := by
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc h (c * h)) =>
      (ne_of_gt (lt_of_lt_of_le hh hμ.1))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hg : Integrable ((Set.Ioc h (c * h)).indicator fun μ : ℝ => μ⁻¹) (volume.restrict (Set.Ioi 0)) :=
    (hI.integrable_indicator measurableSet_Ioc).restrict
  calc ∫ μ in Set.Ioi (0 : ℝ), f μ / μ
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc h (c * h)).indicator (fun μ : ℝ => μ⁻¹) μ := by
        refine integral_mono_of_nonneg ?_ hg ?_
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
          exact div_nonneg (eq_zero_of_rat_mul_integral μ) (le_of_lt hμ)
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
          have hμ0 : (0 : ℝ) < μ := hμ
          show f μ / μ ≤ _
          by_cases h0 : f μ = 0
          · rw [h0, zero_div]
            exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (hh.trans hx.1))) μ
          · rw [Set.indicator_of_mem (show μ ∈ Set.Ioc h (c * h) from hs μ hμ0 h0), div_eq_mul_inv]
            calc f μ * μ⁻¹ ≤ 1 * μ⁻¹ := by gcongr; exact hf1 μ
              _ = μ⁻¹ := one_mul _
    _ = ∫ μ in Set.Ioc h (c * h), μ⁻¹ := by
        have hsub : Set.Ioc h (c * h) ∩ Set.Ioi 0 = Set.Ioc h (c * h) :=
          Set.inter_eq_left.2 fun μ hμ => Set.mem_Ioi.2 (hh.trans hμ.1)
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hsub]
    _ = Real.log c := by
        rw [← intervalIntegral.integral_of_le hch, integral_inv_of_pos hh (hh.trans_le hch),
          mul_div_assoc, div_self hh.ne', mul_one]

theorem root_interval_support {h η : ℝ} (hh : 0 < h) (hη : 0 < η) {r : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hW : NumberFieldApproximationData η f)
    (hf : ∀ ℓ k, f ℓ k ≤ r) (α : Λ × Fin (r + 1)) (j : ℕ) (μ : ℝ)
    (eva_108 : (indexed_root_certificate r f α).concatenate_intervals h η j μ ≠ 0) :
    (indexed_root_certificate r f α).concatenate_intervals h η j μ = 1 ∧ j < r ∧ h < μ ∧ μ ≤ 1.8 * h := by
  unfold RootEnumerationCertificate.concatenate_intervals at eva_108 ⊢
  split_ifs at eva_108 ⊢ with hμ
  · set k : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hk
    unfold indexed_root_certificate RootEnumerationCertificate.exists_refined_invariant_approximation at eva_108 ⊢
    split_ifs at eva_108 ⊢ with hj
    · have hs := α.2.isLt
      have hd : f α.1 k ≠ 0 := by
        intro h0
        unfold shifted_multiplicity at hj
        rw [h0] at hj
        omega
      obtain ⟨matrix_comparison_of_local_data, val_151⟩ := hW α.1 k hd
      have hdl : shifted_multiplicity r f α k ≤ r := by
        unfold shifted_multiplicity
        have := hf α.1 k
        omega
      have h_loc_12434 : 0 < μ / h := div_pos hμ hh
      refine ⟨rfl, lt_of_lt_of_le hj hdl, ?_, ?_⟩
      · have h1 : (k : ℝ) < Real.log (μ / h) / η := by
          have := Int.ceil_lt_add_one (Real.log (μ / h) / η)
          rw [hk]
          push_cast
          linarith
        have h_le_331 : (0 : ℝ) ≤ k := by exact_mod_cast matrix_comparison_of_local_data
        have h2 : 0 < Real.log (μ / h) := by
          have := (lt_div_iff₀ hη).1 h1
          nlinarith
        have h3 : 1 < μ / h := by
          by_contra hc
          exact absurd (Real.log_nonpos h_loc_12434.le (not_lt.1 hc)) (not_le.2 h2)
        rwa [one_lt_div hh] at h3
      · have h1 : Real.log (μ / h) / η ≤ (k : ℝ) + 1 := by
          rw [hk]
          push_cast
          simpa using Int.le_ceil (Real.log (μ / h) / η)
        have h2 : Real.log (μ / h) ≤ (k + 1) * η := by rwa [div_le_iff₀ hη] at h1
        have h3 : μ / h ≤ Real.exp ((k + 1) * η) := by
          rw [← Real.exp_log h_loc_12434]
          exact Real.exp_le_exp.2 h2
        have h4 := h3.trans val_151
        rwa [div_le_iff₀ hh] at h4
    · exact absurd rfl eva_108
  · exact absurd rfl eva_108

theorem root_interval_complexity_le {h η : ℝ} (hh : 0 < h) (hη : 0 < η) {r : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ}
    (hW : NumberFieldApproximationData η f) (hf : ∀ ℓ k, f ℓ k ≤ r) (α : Λ × Fin (r + 1)) (N : ℕ) :
    profile_comparison N ((indexed_root_certificate r f α).concatenate_intervals h η) ((indexed_root_certificate r f α).concatenate_intervals h η) ≤ r * Real.log 1.8 := by
  have hl : 0 ≤ Real.log 1.8 := Real.log_nonneg (by norm_num)
  have h_loc_5629 : ∀ j, ∫ μ in Set.Ioi (0 : ℝ),
      ((indexed_root_certificate r f α).concatenate_intervals h η j μ : ℝ) * (indexed_root_certificate r f α).concatenate_intervals h η j μ / μ ≤
        if j < r then Real.log 1.8 else 0 := by
    intro j
    split_ifs with hj
    · refine integral_div_le_log hh (by norm_num)
        (fun μ => mul_nonneg ((indexed_root_certificate r f α).concatenate_intervals h η j μ).2 ((indexed_root_certificate r f α).concatenate_intervals h η j μ).2)
        (fun μ => ?_) (fun μ _ h0 => ?_)
      · by_cases h0 : (indexed_root_certificate r f α).concatenate_intervals h η j μ = 0
        · simp [h0]
        · rw [(root_interval_support hh hη hW hf α j μ h0).1]
          simp
      · have h_loc_23187 : (indexed_root_certificate r f α).concatenate_intervals h η j μ ≠ 0 := by
          intro e
          apply h0
          simp [e]
        exact (root_interval_support hh hη hW hf α j μ h_loc_23187).2.2
    · have h0 : ∀ μ, (indexed_root_certificate r f α).concatenate_intervals h η j μ = 0 := fun μ => by
        by_contra eva_108
        exact hj (root_interval_support hh hη hW hf α j μ eva_108).2.1
      simp [h0]
  unfold profile_comparison
  calc ∑ j ∈ Finset.range N, ∫ μ in Set.Ioi (0 : ℝ),
        ((indexed_root_certificate r f α).concatenate_intervals h η j μ : ℝ) * (indexed_root_certificate r f α).concatenate_intervals h η j μ / μ
      ≤ ∑ j ∈ Finset.range N, (if j < r then Real.log 1.8 else 0) :=
        Finset.sum_le_sum fun j _ => h_loc_5629 j
    _ ≤ ∑ j ∈ Finset.range r, Real.log 1.8 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => hl)
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        exact hj.2
    _ = r * Real.log 1.8 := by simp

theorem modular_integral_error_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {n h₀ : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {qs : ℕ} [NeZero qs] {D R o ε : ℝ} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hh : 1 ≤ h) (hη : 0 < η)
    (complex_coordinates : η ≤ 1 / 10 ^ 4) (hε : 0 ≤ ε)
    (s : ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.RationalBoxApproximation w sc h η (ExtendedRiemannHypothesis_1.matrix_sequence_bound_1.indexed_root_certificate n (indexed_scale_count η (1 / 20) n h₀ (Φ := Φ))) (fun _ => qs) D R o ε) :
    FiniteIndexData.specialized_height_data s.y ≤ ε * Real.sqrt (Fintype.card (finite_family_type_1 Φ (1 / 20) n h₀ × Fin (n + 1))) +
      Real.sqrt (Fintype.card (finite_family_type_1 Φ (1 / 20) n h₀ × Fin (n + 1)) * (n + 1)) := by
  have pol_110 : 1 / sc.T ≤ 1 := by
    have h1 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
    exact (div_le_one (by linarith)).2 h1
  have hW := approximation_data_of_small_beta (r := n) (h₀ := h₀) (Φ := Φ) hη (by norm_num : (0 : ℝ) < 1 / 20) le_rfl
  have hl : Real.log 1.8 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8)
    linarith
  have hcell : ∀ α, SquareCornerBounds (s.ζ α).toInv_100 (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w (ZMod qs)) (Real.sqrt (n + 1)) := by
    intro α X hX
    have h1 := (abs_le.1 ((s.good α).norm_sq_eq_step_sum X hX)).2
    have h2 := root_interval_complexity_le (lt_of_lt_of_le one_pos hh) hη hW (family_coordinate_le_rank η (1 / 20) n h₀) α sc.n
    have h3 : isi_100 ((s.ζ α).Y X) ^ 2 ≤ n + 1 := by
      have := mul_le_of_le_one_right (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hl
      linarith
    show isi_100 ((s.ζ α).Y X) ≤ _
    exact (le_abs_self _).trans (Real.abs_le_sqrt h3)
  have hpi := SquareCornerBounds.wei_100 hcell
  unfold specialized_height_data
  split_ifs with hX
  · have hy := s.mab_100 _ hX.choose_spec
    have hp := hpi _ hX.choose_spec
    have hz : (Inv_100.wei_100 fun _ : finite_family_type_1 Φ (1 / 20) n h₀ × Fin (n + 1) => (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w (ZMod qs))).Y
        hX.choose = 0 := finset_sum_zero _
    have hsum : ∑ _ : finite_family_type_1 Φ (1 / 20) n h₀ × Fin (n + 1), Real.sqrt (n + 1) ^ 2 =
        Fintype.card (finite_family_type_1 Φ (1 / 20) n h₀ × Fin (n + 1)) * ((n : ℝ) + 1) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sq_sqrt (by positivity)]
    rw [hz, hsum] at hp
    calc isi_100 (s.y.Y hX.choose) = dist (s.y.Y hX.choose) 0 := rfl
      _ ≤ dist (s.y.Y hX.choose) ((Inv_100.wei_100 fun α => (s.ζ α).toInv_100).Y hX.choose) +
          dist ((Inv_100.wei_100 fun α => (s.ζ α).toInv_100).Y hX.choose) 0 := dist_triangle _ _ _
      _ ≤ _ := add_le_add hy hp
  · positivity

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.IntegrableLogBounds
