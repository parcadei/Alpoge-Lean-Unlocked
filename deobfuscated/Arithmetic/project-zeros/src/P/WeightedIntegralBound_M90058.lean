module
public import P.GaloisCountingBounds_M46463
public import P.RealSliceIndexUnique_M15119

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.ArithmeticVolume

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def root_weight_set (E : BlowupSequenceOpenCover L) (a₀ : ℝ) (j : ℕ) : Set ℝ :=
  Set.Ico (Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant))) (Real.log (a₀ / E.measure_scale_2 j))

def witt_root_interval (E : BlowupSequenceOpenCover L) (a₀ : ℝ) (j : ℕ) : Set ℝ :=
  Set.Ico (Real.log (a₀ / E.measure_scale_2 j) - (E.N₁ : ℝ) * E.g.η) (Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)))

open Classical in
def witt_root_indices (E : BlowupSequenceOpenCover L) (a₀ : ℝ) (s : Finset ℝ) : Finset ℕ :=
  (Finset.range E.preserves_product_and_polynomial).filter fun j => ∃ v ∈ s,
    Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)) ≤ v ∧ v ≤ Real.log (a₀ / E.measure_scale_2 j)

theorem card_log_image_le (E : BlowupSequenceOpenCover L) {a₀ : ℝ} (ha : 0 < a₀) (s : Finset ℝ) : (witt_root_indices E a₀ s).card ≤ s.card := by
  classical
  refine Finset.card_le_card_of_injOn (fun j => if hj : ∃ v ∈ s,
      Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)) ≤ v ∧ v ≤ Real.log (a₀ / E.measure_scale_2 j) then hj.choose else 0)
    ?_ ?_
  · intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    simp only [dif_pos hj']
    exact hj'.choose_spec.1
  · intro j hj j' hj' he
    have h1 := (Finset.mem_filter.1 hj).2
    have h2 := (Finset.mem_filter.1 hj').2
    simp only [dif_pos h1, dif_pos h2] at he
    have s1 := h1.choose_spec.2
    have s2 := h2.choose_spec.2
    rw [he] at s1
    exact ArithmeticDistributions.log_slice_overlap_unique E ha s1.1 s1.2 s2.1 s2.2

theorem interval_integrable_of_measurable_bounded_1 {F : ℝ → ℝ} {l M : ℝ} (hl : 0 ≤ l) (hF : Measurable F)
    (hM : ∀ u ∈ Set.Ioc 0 l, |F u| ≤ M) : IntervalIntegrable F MeasureTheory.volume 0 l := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl]
  refine MeasureTheory.Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne hF.aestronglyMeasurable ?_
  exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2
    (Filter.Eventually.of_forall fun u hu => by rw [Real.norm_eq_abs]; exact hM u hu)

theorem interval_integrable_sum_indicator {ι : Type} (t : Finset ι) (A : ι → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (c : ι → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    IntervalIntegrable (fun u => ∑ i ∈ t, (A i).indicator (fun _ => c i) u) MeasureTheory.volume 0 l := by
  refine interval_integrable_of_measurable_bounded_1 (M := ∑ i ∈ t, |c i|) hl
    (Finset.measurable_sum t fun i _ => measurable_const.indicator (hA i)) fun u _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hu : u ∈ A i <;> simp [Set.indicator_apply, hu]

theorem integral_indicator_const_le {a b c l : ℝ} (hl : 0 ≤ l) (hab : a ≤ b) (hc : 0 ≤ c) :
    ∫ u in (0 : ℝ)..l, (Set.Ico a b).indicator (fun _ => c) u ≤ c * (b - a) := by
  rw [intervalIntegral.integral_of_le hl, MeasureTheory.integral_indicator measurableSet_Ico,
    MeasureTheory.setIntegral_const]
  have hmeas : (MeasureTheory.volume.restrict (Set.Ioc 0 l)) (Set.Ico a b) ≤ ENNReal.ofReal (b - a) := by
    rw [MeasureTheory.Measure.restrict_apply measurableSet_Ico]
    exact (MeasureTheory.measure_mono Set.inter_subset_left).trans Real.volume_Ico.le
  have h1 := ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 hab) hmeas
  calc _ = ((MeasureTheory.volume.restrict (Set.Ioc 0 l)) (Set.Ico a b)).toReal * c := rfl
    _ ≤ (b - a) * c := mul_le_mul_of_nonneg_right h1 hc
    _ = c * (b - a) := mul_comm _ _

theorem integral_sum_indicator_ico_le {ι : Type} (t : Finset ι) (a b c : ι → ℝ) (hab : ∀ i, a i ≤ b i)
    (hc : ∀ i, 0 ≤ c i) {l : ℝ} (hl : 0 ≤ l) :
    ∫ u in (0 : ℝ)..l, ∑ i ∈ t, (Set.Ico (a i) (b i)).indicator (fun _ => c i) u ≤ ∑ i ∈ t, c i * (b i - a i) := by
  rw [intervalIntegral.integral_finset_sum fun i _ => interval_integrable_of_measurable_bounded_1 (M := |c i|) hl
    (measurable_const.indicator measurableSet_Ico) fun u _ => by
      by_cases hu : u ∈ Set.Ico (a i) (b i) <;> simp [Set.indicator_apply, hu]]
  exact Finset.sum_le_sum fun i _ => integral_indicator_const_le hl (hab i) (hc i)

set_option maxHeartbeats 400000 in
theorem galois_parameter_step_bound {E : BlowupSequenceOpenCover L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (h : E.GaloisCountingBounds a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) {r : ℝ} (hnr : (n : ℝ) ≤ r) {s : Finset ℝ}
    (hs : ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u') {u : ℝ} (hu : 0 ≤ u) :
    a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤
      ∑ j ∈ Finset.range E.preserves_product_and_polynomial, (root_weight_set E a₀ j).indicator (fun _ => E.measure_scale_2 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ witt_root_indices E a₀ s, (root_weight_set E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.preserves_product_and_polynomial, (witt_root_interval E a₀ j).indicator (fun _ => r * n * a₀) u +
        r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by
  classical
  have ha := h.initial_coeff_pos
  have eq_zero_of_rat_mul_integral : 0 ≤ S k τ u := h.nonneg k τ u
  have pairing_neg_left : S k τ u ≤ n :=
    le_trans (Finset.single_le_sum (fun k' _ => h.nonneg k' τ u) (Finset.mem_univ k)) (h.sum_le τ u)
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr0 : 0 ≤ r := form_nonneg_of_mem.trans hnr
  have h_le_170 : 0 ≤ r * S k τ u - S k τ u ^ 2 / 2 := by
    have : S k τ u / 2 ≤ r := by linarith
    linarith [mul_nonneg eq_zero_of_rat_mul_integral (sub_nonneg.2 this)]
  have h_loc_12324 : r * S k τ u - S k τ u ^ 2 / 2 ≤ r * n := by
    linarith [mul_le_mul_of_nonneg_left pairing_neg_left hr0, sq_nonneg (S k τ u)]
  have he0 : 0 < Real.exp (-u) := Real.exp_pos _
  have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.two_le_threshold
  have hη := E.g.inv_sq_pos
  have hβ := E.g.beta_condition
  have homogeneous_pred : 0 < (E.N₁ : ℝ) * E.g.η := mul_pos (by linarith) hη
  have h_le_3580 : 0 ≤ r * n * a₀ := by positivity
  have hei_109 : ∀ j, 0 < E.measure_scale_2 j := fun j => mul_pos hβ (Real.exp_pos _)
  have hψ : ∀ j, 0 ≤ E.measure_scale_2 j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    intro j
    have hF : (E.flat a₀ (S k) τ j : ℝ) ≤ n := by exact_mod_cast BlowupSequenceOpenCover.normalized_action_compare h k τ j
    have hF0 : (0 : ℝ) ≤ E.flat a₀ (S k) τ j := Nat.cast_nonneg _
    refine mul_nonneg (hei_109 j).le ?_
    linarith [mul_nonneg hF0 (show (0 : ℝ) ≤ r - ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2 by linarith)]
  have T1 : 0 ≤ ∑ j ∈ Finset.range E.preserves_product_and_polynomial, (root_weight_set E a₀ j).indicator (fun _ => E.measure_scale_2 j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => hψ j) _
  have adjoint_translation_formula : 0 ≤ ∑ j ∈ witt_root_indices E a₀ s, (root_weight_set E a₀ j).indicator (fun _ => r * n * a₀) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => h_le_3580) _
  have AdjointGeneratingTriple : 0 ≤ ∑ j ∈ Finset.range E.preserves_product_and_polynomial, (witt_root_interval E a₀ j).indicator (fun _ => r * n * a₀) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => h_le_3580) _
  have multivariate_polynomial_condition_29 : 0 ≤ r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by positivity
  have hL : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ r * n * a₀ :=
    calc a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ a₀ * ((r * n) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h_loc_12324 he1 he0.le (by positivity)) ha.le
      _ = r * n * a₀ := by ring
  by_cases h0 : S k τ u = 0
  · have : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) = 0 := by rw [h0]; ring
    linarith
  obtain ⟨h_lt_641, h_arg_10007⟩ := h.supp k τ u h0
  have hμ0 : 0 < a₀ * Real.exp (-u) := mul_pos ha he0
  have h_loc_9494 : a₀ * Real.exp (-u) ≤ a₀ := mul_le_of_le_one_right ha.le he1
  have h_loc_5018 : Real.log (a₀ / (a₀ * Real.exp (-u))) = u := by
    rw [show a₀ / (a₀ * Real.exp (-u)) = Real.exp u by rw [Real.exp_neg]; field_simp, Real.log_exp]
  have hhi : ∀ j, Real.log (a₀ / E.measure_scale_2 j) = Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η :=
    ArithmeticDistributions.log_div_measure_scale E ha
  have hlo : ∀ j, Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)) =
      Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η - E.arithmetic_measure_constant := ArithmeticDistributions.log_scaled_ratio_eq_sub E ha
  have h_le_4430 : Real.log (a₀ * Real.exp (-u)) = Real.log a₀ - u := by
    rw [Real.log_mul ha.ne' he0.ne', Real.log_exp]; ring
  have h1 : Real.log E.g.β < Real.log a₀ - u := h_le_4430 ▸ Real.log_lt_log hβ h_lt_641
  have h3 : a₀ * Real.exp (-u) ≤ E.measure_scale_2 E.preserves_product_and_polynomial := h_arg_10007.trans (ArithmeticDistributions.measure_scale_mono_2 E (Nat.sub_le _ _))
  have h5 : Real.log (E.measure_scale_2 E.preserves_product_and_polynomial) = Real.log E.g.β + E.preserves_product_and_polynomial * E.N₁ * E.g.η := by
    unfold BlowupSequenceOpenCover.measure_scale_2
    rw [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h4 : Real.log a₀ - u ≤ Real.log E.g.β + E.preserves_product_and_polynomial * E.N₁ * E.g.η := h_le_4430 ▸ h5 ▸ Real.log_le_log hμ0 h3
  have exc_101 : 0 < (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) := div_pos (by linarith) homogeneous_pred
  have backward_orbit_weight_2 : (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) ≤ E.preserves_product_and_polynomial := by
    rw [div_le_iff₀ homogeneous_pred]; linarith
  have hc1 : 1 ≤ ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ :=
    Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 exc_101).ne'
  obtain ⟨j, hj⟩ : ∃ j, j = ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ - 1 := ⟨_, rfl⟩
  have h_loc_6798 : (j : ℝ) < (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) := by
    have := Nat.ceil_lt_add_one exc_101.le
    rw [hj, Nat.cast_sub hc1]; push_cast; linarith
  have integral_polynomial_relation_holds : (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) ≤ (j : ℝ) + 1 := by
    rw [hj, Nat.cast_sub hc1]; push_cast; linarith [Nat.le_ceil ((Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η))]
  have h_loc_17870 : j < E.preserves_product_and_polynomial := by
    have : ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ ≤ E.preserves_product_and_polynomial := Nat.ceil_le.2 backward_orbit_weight_2
    omega
  have hu1 : u < Real.log (a₀ / E.measure_scale_2 j) := by
    have := (lt_div_iff₀ homogeneous_pred).1 h_loc_6798
    rw [hhi]; linarith
  have hu2 : Real.log (a₀ / E.measure_scale_2 j) - (E.N₁ : ℝ) * E.g.η ≤ u := by
    have := (div_le_iff₀ homogeneous_pred).1 integral_polynomial_relation_holds
    rw [hhi]; linarith
  by_cases hlj : Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)) ≤ u
  · have hPc : u ∈ root_weight_set E a₀ j := ⟨hlj, hu1⟩
    have h_le_5681 := hei_109 j
    have h_loc_22870 : E.measure_scale_2 j < a₀ * Real.exp (-u) := by
      have abv_100 := (Real.lt_log_iff_exp_lt (div_pos ha h_le_5681)).1 hu1
      rw [lt_div_iff₀ h_le_5681] at abv_100
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos u)]
      linarith
    have h_le_661 : a₀ * Real.exp (-u) ≤ E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant := by
      have abv_100 := (Real.log_le_iff_le_exp (div_pos ha (by positivity))).1 hlj
      rw [div_le_iff₀ (by positivity)] at abv_100
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
      linarith
    have h_mem_67 : a₀ * Real.exp (-u) ∈ E.real_slice j := by
      rw [ArithmeticDistributions.real_slice_index_unique_1 E j]
      exact ⟨h_loc_22870, h_le_661⟩
    by_cases hb : j ∈ witt_root_indices E a₀ s
    · have h7 : r * n * a₀ ≤ ∑ j ∈ witt_root_indices E a₀ s, (root_weight_set E a₀ j).indicator (fun _ => r * n * a₀) u := by
        have := Finset.single_le_sum (f := fun j' => (root_weight_set E a₀ j').indicator (fun _ => r * n * a₀) u)
          (fun j' _ => Set.indicator_nonneg (fun _ _ => h_le_3580) _) hb
        rwa [Set.indicator_of_mem hPc] at this
      linarith
    · have wed_100 : ∀ v ∈ s, v < Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)) ∨ Real.log (a₀ / E.measure_scale_2 j) < v := by
        intro v hvs
        by_contra hc
        push_neg at hc
        exact hb (Finset.mem_filter.2 ⟨Finset.mem_range.2 h_loc_17870, v, hvs, hc.1, hc.2⟩)
      have hconst := ArithmeticDistributions.log_slice_dichotomy E ha (hs k) wed_100 h_mem_67
      have hF : (E.flat a₀ (S k) τ j : ℝ) = S k τ (Real.log (a₀ / (a₀ * Real.exp (-u)))) :=
        ArithmeticDistributions.slice_indicator_of_constant (fun τ' u' => h.nat k τ' u') h_mem_67 hconst
      rw [h_loc_5018] at hF
      have hlen0 : 0 ≤ E.arithmetic_measure_constant := by unfold BlowupSequenceOpenCover.arithmetic_measure_constant; exact mul_nonneg (by linarith) hη.le
      have h_le_2794 : E.arithmetic_measure_constant ≤ (E.N₁ : ℝ) * E.g.η := by unfold BlowupSequenceOpenCover.arithmetic_measure_constant; linarith
      have weight_difference_bound : a₀ * Real.exp (-u) - E.measure_scale_2 j ≤ a₀ * ((E.N₁ : ℝ) * E.g.η) := by
        have hq : 0 < a₀ * Real.exp (-u) / E.measure_scale_2 j := div_pos hμ0 h_le_5681
        have g1 := Real.one_sub_inv_le_log_of_pos hq
        have g2 : Real.log (a₀ * Real.exp (-u) / E.measure_scale_2 j) ≤ E.arithmetic_measure_constant := by
          rw [Real.log_le_iff_le_exp hq, div_le_iff₀ h_le_5681]
          linarith
        rw [inv_div] at g1
        have lift_compatibility_of_intertwining : a₀ * Real.exp (-u) - E.measure_scale_2 j = a₀ * Real.exp (-u) * (1 - E.measure_scale_2 j / (a₀ * Real.exp (-u))) := by
          field_simp
        rw [lift_compatibility_of_intertwining]
        calc a₀ * Real.exp (-u) * (1 - E.measure_scale_2 j / (a₀ * Real.exp (-u))) ≤ a₀ * Real.exp (-u) * E.arithmetic_measure_constant :=
              mul_le_mul_of_nonneg_left (by linarith) hμ0.le
          _ ≤ a₀ * ((E.N₁ : ℝ) * E.g.η) := mul_le_mul h_loc_9494 h_le_2794 hlen0 ha.le
      have h_loc_9582 : E.measure_scale_2 j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
          ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) ≤ ∑ j ∈ Finset.range E.preserves_product_and_polynomial, (root_weight_set E a₀ j).indicator (fun _ =>
          E.measure_scale_2 j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
            ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u := by
        have := Finset.single_le_sum (f := fun j' => (root_weight_set E a₀ j').indicator (fun _ => E.measure_scale_2 j' *
          (r * (E.flat a₀ (S k) τ j' : ℝ) - (E.flat a₀ (S k) τ j' : ℝ) * ((E.flat a₀ (S k) τ j' : ℝ) - 1) / 2)) u)
          (fun j' _ => Set.indicator_nonneg (fun _ _ => hψ j') _) (Finset.mem_range.2 h_loc_17870)
        rwa [Set.indicator_of_mem hPc] at this
      rw [hF] at h_loc_9582
      have h_loc_102 : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) =
          E.measure_scale_2 j * (r * S k τ u - S k τ u ^ 2 / 2) +
            (a₀ * Real.exp (-u) - E.measure_scale_2 j) * (r * S k τ u - S k τ u ^ 2 / 2) := by ring
      have hlo_156 : (a₀ * Real.exp (-u) - E.measure_scale_2 j) * (r * S k τ u - S k τ u ^ 2 / 2) ≤
          a₀ * ((E.N₁ : ℝ) * E.g.η) * (r * n) := mul_le_mul weight_difference_bound h_loc_12324 h_le_170 (by positivity)
      have h_loc_5274 : E.measure_scale_2 j * (r * S k τ u - S k τ u ^ 2 / 2) ≤
          E.measure_scale_2 j * (r * S k τ u - S k τ u * (S k τ u - 1) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) h_le_5681.le
      have h12 : a₀ * ((E.N₁ : ℝ) * E.g.η) * (r * n) ≤ r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by
        have : 0 ≤ r * n * a₀ * ((E.N₁ : ℝ) * E.g.η) := by positivity
        linarith
      linarith
  · have hG : u ∈ witt_root_interval E a₀ j := by
      simp only [witt_root_interval, Set.mem_Ico]
      exact ⟨hu2, not_le.1 hlj⟩
    have h7 : r * n * a₀ ≤ ∑ j ∈ Finset.range E.preserves_product_and_polynomial, (witt_root_interval E a₀ j).indicator (fun _ => r * n * a₀) u := by
      have := Finset.single_le_sum (f := fun j' => (witt_root_interval E a₀ j').indicator (fun _ => r * n * a₀) u)
        (fun j' _ => Set.indicator_nonneg (fun _ _ => h_le_3580) _) (Finset.mem_range.2 h_loc_17870)
      rwa [Set.indicator_of_mem hG] at this
    linarith

theorem weighted_integral_bound {E : BlowupSequenceOpenCover L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (h : E.GaloisCountingBounds a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) {r l : ℝ} (hnr : (n : ℝ) ≤ r) (hl : 0 ≤ l)
    (hmeas : Measurable (S k τ)) :
    a₀ * ∫ u in (0 : ℝ)..l, (r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u) ≤
      ∑ j ∈ Finset.range E.preserves_product_and_polynomial, E.arithmetic_measure_constant * E.measure_scale_2 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) +
        r * n * a₀ * (2 * (E.N₁ * E.g.η) * l + J * E.arithmetic_measure_constant + E.preserves_product_and_polynomial * E.g.η) := by
  classical
  obtain ⟨s, h_le_3003, hs⟩ := h.exists_uniform_witnesses τ
  have ha := h.initial_coeff_pos
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr0 : 0 ≤ r := form_nonneg_of_mem.trans hnr
  have h_le_3580 : 0 ≤ r * n * a₀ := by positivity
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.two_le_threshold
  have hη := E.g.inv_sq_pos
  have hlen0 : 0 ≤ E.arithmetic_measure_constant := by unfold BlowupSequenceOpenCover.arithmetic_measure_constant; exact mul_nonneg (by linarith) hη.le
  have hB : ((witt_root_indices E a₀ s).card : ℝ) ≤ J := by exact_mod_cast (card_log_image_le E ha s).trans h_le_3003
  have hlo : ∀ j, Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)) = Real.log (a₀ / E.measure_scale_2 j) - E.arithmetic_measure_constant := by
    intro j
    rw [ArithmeticDistributions.log_scaled_ratio_eq_sub E ha, ArithmeticDistributions.log_div_measure_scale E ha]
  have hψ : ∀ j, 0 ≤ E.measure_scale_2 j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    intro j
    have hF : (E.flat a₀ (S k) τ j : ℝ) ≤ n := by exact_mod_cast BlowupSequenceOpenCover.normalized_action_compare h k τ j
    have hF0 : (0 : ℝ) ≤ E.flat a₀ (S k) τ j := Nat.cast_nonneg _
    refine mul_nonneg (mul_pos E.g.beta_condition (Real.exp_pos _)).le ?_
    linarith [mul_nonneg hF0 (show (0 : ℝ) ≤ r - ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2 by linarith)]
  have hint : IntervalIntegrable (fun u => a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)))
      MeasureTheory.volume 0 l := by
    refine interval_integrable_of_measurable_bounded_1 (M := a₀ * (r * n)) hl (by fun_prop) fun u hu => ?_
    have eq_zero_of_rat_mul_integral : 0 ≤ S k τ u := h.nonneg k τ u
    have pairing_neg_left : S k τ u ≤ n :=
      le_trans (Finset.single_le_sum (fun k' _ => h.nonneg k' τ u) (Finset.mem_univ k)) (h.sum_le τ u)
    have h_le_170 : 0 ≤ r * S k τ u - S k τ u ^ 2 / 2 := by
      have : S k τ u / 2 ≤ r := by linarith
      linarith [mul_nonneg eq_zero_of_rat_mul_integral (sub_nonneg.2 this)]
    have h_loc_12324 : r * S k τ u - S k τ u ^ 2 / 2 ≤ r * n := by
      linarith [mul_le_mul_of_nonneg_left pairing_neg_left hr0, sq_nonneg (S k τ u)]
    have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hu.1])
    rw [abs_of_nonneg (by positivity)]
    calc a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ a₀ * ((r * n) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h_loc_12324 he1 (Real.exp_pos _).le (by positivity)) ha.le
      _ = a₀ * (r * n) := by ring
  have ist_101 := interval_integrable_sum_indicator (Finset.range E.preserves_product_and_polynomial) (root_weight_set E a₀) (fun _ => measurableSet_Ico)
    (fun j => E.measure_scale_2 j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
      ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) hl
  have ite_101 := interval_integrable_sum_indicator (witt_root_indices E a₀ s) (root_weight_set E a₀) (fun _ => measurableSet_Ico)
    (fun _ => r * n * a₀) hl
  have ite_102 := interval_integrable_sum_indicator (Finset.range E.preserves_product_and_polynomial) (witt_root_interval E a₀) (fun _ => measurableSet_Ico)
    (fun _ => r * n * a₀) hl
  have fou_104 : IntervalIntegrable (fun _ : ℝ => r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η))) MeasureTheory.volume 0 l :=
    intervalIntegrable_const
  have one_le_secondary_scale : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.preserves_product_and_polynomial, (root_weight_set E a₀ j).indicator (fun _ => E.measure_scale_2 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ witt_root_indices E a₀ s, (root_weight_set E a₀ j).indicator (fun _ => r * n * a₀) u) MeasureTheory.volume 0 l := ist_101.add ite_101
  have h_integrable_20 : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.preserves_product_and_polynomial, (root_weight_set E a₀ j).indicator (fun _ => E.measure_scale_2 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ witt_root_indices E a₀ s, (root_weight_set E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.preserves_product_and_polynomial, (witt_root_interval E a₀ j).indicator (fun _ => r * n * a₀) u) MeasureTheory.volume 0 l :=
    one_le_secondary_scale.add ite_102
  have h_integrable_30 : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.preserves_product_and_polynomial, (root_weight_set E a₀ j).indicator (fun _ => E.measure_scale_2 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ witt_root_indices E a₀ s, (root_weight_set E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.preserves_product_and_polynomial, (witt_root_interval E a₀ j).indicator (fun _ => r * n * a₀) u +
        r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η))) MeasureTheory.volume 0 l := h_integrable_20.add fou_104
  have complex_sequence_estimate : ∫ u in (0 : ℝ)..l, ∑ j ∈ Finset.range E.preserves_product_and_polynomial, (root_weight_set E a₀ j).indicator (fun _ => E.measure_scale_2 j *
               (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u ≤
      ∑ j ∈ Finset.range E.preserves_product_and_polynomial, E.arithmetic_measure_constant * E.measure_scale_2 j * (r * (E.flat a₀ (S k) τ j : ℝ) -
        (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    refine (integral_sum_indicator_ico_le (Finset.range E.preserves_product_and_polynomial) (fun j => Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)))
      (fun j => Real.log (a₀ / E.measure_scale_2 j)) (fun j => E.measure_scale_2 j * (r * (E.flat a₀ (S k) τ j : ℝ) -
        (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2))
      (fun j => by simp only [hlo]; linarith) hψ hl).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hlo]
    ring
  have mutual_dependence_and_separation_1 : ∫ u in (0 : ℝ)..l, ∑ j ∈ witt_root_indices E a₀ s, (root_weight_set E a₀ j).indicator (fun _ => r * n * a₀) u ≤
      J * (r * n * a₀ * E.arithmetic_measure_constant) := by
    refine (integral_sum_indicator_ico_le (witt_root_indices E a₀ s) (fun j => Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)))
      (fun j => Real.log (a₀ / E.measure_scale_2 j)) (fun _ => r * n * a₀) (fun j => by simp only [hlo]; linarith)
      (fun _ => h_le_3580) hl).trans ?_
    rw [Finset.sum_congr rfl fun j _ => show r * n * a₀ * (Real.log (a₀ / E.measure_scale_2 j) -
      Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant))) = r * n * a₀ * E.arithmetic_measure_constant by rw [hlo]; ring,
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hB (by positivity)
  have continuous_derivative_bound_3 : ∫ u in (0 : ℝ)..l, ∑ j ∈ Finset.range E.preserves_product_and_polynomial, (witt_root_interval E a₀ j).indicator (fun _ => r * n * a₀) u ≤
      E.preserves_product_and_polynomial * (r * n * a₀ * E.g.η) := by
    refine (integral_sum_indicator_ico_le (Finset.range E.preserves_product_and_polynomial) (fun j => Real.log (a₀ / E.measure_scale_2 j) - (E.N₁ : ℝ) * E.g.η)
      (fun j => Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant))) (fun _ => r * n * a₀)
      (fun j => by simp only [hlo]; unfold BlowupSequenceOpenCover.arithmetic_measure_constant; linarith) (fun _ => h_le_3580) hl).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun j _ => show r * n * a₀ * (Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)) -
      (Real.log (a₀ / E.measure_scale_2 j) - (E.N₁ : ℝ) * E.g.η)) = r * n * a₀ * E.g.η by
        rw [hlo]; unfold BlowupSequenceOpenCover.arithmetic_measure_constant; ring,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmono := intervalIntegral.integral_mono_on hl hint h_integrable_30 fun u hu => galois_parameter_step_bound h k τ hnr hs hu.1
  rw [intervalIntegral.integral_add h_integrable_20 fou_104, intervalIntegral.integral_add one_le_secondary_scale ite_102,
    intervalIntegral.integral_add ist_101 ite_101, intervalIntegral.integral_const] at hmono
  rw [← intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul, sub_zero] at hmono
  linarith [hmono, complex_sequence_estimate, mutual_dependence_and_separation_1, continuous_derivative_bound_3]

end ExtendedRiemannHypothesis_1.ArithmeticVolume

end
