module

public import P.NumberFieldCoordinateConditions_M48638

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.FiniteMeasureIntegration

open Ari_102 Ari_102.FiniteIntegration MetricCone

variable {K : Type} [Field K] (A : NormalizedMeasureAction K) {I : Finset prime_measure_index} (Y : ℕ → RelationTerm prime_measure_index) (n : ℕ)

def weighted_relation_terms (w : Fin (n + 1) → ℝ) : List (RelationTerm prime_measure_index × ℝ) :=
  List.ofFn fun k => (Y (Fin.rev k : ℕ), w k)

variable {Y n}

theorem is_chain_range_of_antitone (anti : Antitone Y) : IsChain (· ≤ ·) (Set.range Y) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  rcases le_total i j with h | h
  · exact Or.inr (anti h)
  · exact Or.inl (anti h)

theorem fst_mem_range_of_mem_list (w : Fin (n + 1) → ℝ) : ∀ p ∈ weighted_relation_terms Y n w, p.1 ∈ Set.range Y := by
  intro p hp
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
  exact ⟨_, rfl⟩

theorem prime_power_window_of_monotone (hon : ∀ i, (Y i).power_series_evaluation_condition I) (anti : Antitone Y) {w : Fin (n + 1) → ℝ}
    (hw : ∀ k, 0 ≤ w k) : Num_100 I (weighted_relation_terms Y n w) := by
  refine ⟨List.pairwise_ofFn.2 fun i j hij => anti ?_, fun p hp => ?_⟩
  · exact Fin.le_def.1 (Fin.rev_lt_rev.2 hij).le
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
    exact ⟨hon _, hw k⟩

theorem reversed_weight_sum_apply (w : Fin (n + 1) → ℝ) (r : ℝ) :
    weighted_relation_sum_1 I (weighted_relation_terms Y n w) r = ∑ k, if r ≤ exists_uniform_residue_bound I (Y (Fin.rev k : ℕ)) then w k else 0 := by
  rw [weighted_relation_sum_1, weighted_relation_terms, List.map_ofFn, List.sum_ofFn]
  rfl

theorem weighted_list_sum_add (w v : Fin (n + 1) → ℝ) (r : ℝ) :
    weighted_relation_sum_1 I (weighted_relation_terms Y n (w + v)) r = weighted_relation_sum_1 I (weighted_relation_terms Y n w) r + weighted_relation_sum_1 I (weighted_relation_terms Y n v) r := by
  rw [reversed_weight_sum_apply, reversed_weight_sum_apply, reversed_weight_sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem weighted_list_sum_smul (c : ℝ) (w : Fin (n + 1) → ℝ) (r : ℝ) :
    weighted_relation_sum_1 I (weighted_relation_terms Y n fun k => c * w k) r = c * weighted_relation_sum_1 I (weighted_relation_terms Y n w) r := by
  rw [reversed_weight_sum_apply, reversed_weight_sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem window_weight_nonneg {w : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (r : ℝ) :
    0 ≤ weighted_relation_sum_1 I (weighted_relation_terms Y n w) r := by
  rw [reversed_weight_sum_apply]
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> simp [hw k]

theorem level_sum_le_total {w : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (r : ℝ) :
    weighted_relation_sum_1 I (weighted_relation_terms Y n w) r ≤ ∑ k, w k := by
  rw [reversed_weight_sum_apply]
  exact Finset.sum_le_sum fun k _ => by split_ifs <;> simp [hw k]

theorem measurable_level_sum (w : Fin (n + 1) → ℝ) :
    Measurable fun r => weighted_relation_sum_1 I (weighted_relation_terms Y n w) r := by
  simp_rw [reversed_weight_sum_apply]
  exact Finset.measurable_sum _ fun k _ => Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem integrable_on_level_product {w v : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (wed_100 : ∀ k, 0 ≤ v k) (L : ℝ) :
    IntegrableOn (fun r => weighted_relation_sum_1 I (weighted_relation_terms Y n w) r * weighted_relation_sum_1 I (weighted_relation_terms Y n v) r) (Ioc 0 L) := by
  refine Measure.integrableOn_of_bounded (M := (∑ k, w k) * ∑ k, v k) measure_Ioc_lt_top.ne
    ((measurable_level_sum w).mul (measurable_level_sum v)).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (window_weight_nonneg hw r) (window_weight_nonneg wed_100 r))]
  exact mul_le_mul (level_sum_le_total hw r) (level_sum_le_total wed_100 r) (window_weight_nonneg wed_100 r)
    (Finset.sum_nonneg fun k _ => hw k)

variable (Y n)

def weighted_measure_element (w : Fin (n + 1) → ℝ) : A.M.F := A.F (concatenate_intervals (weighted_relation_terms Y n w))

variable {Y n}

theorem residue_tuple_list_condition (hon : ∀ i, (Y i).power_series_evaluation_condition I) (anti : Antitone Y) {w v : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k)
    (wed_100 : ∀ k, 0 ≤ v k) : matrix_family_bilinear_form (weighted_measure_element A Y n w) (weighted_measure_element A Y n v) =
      ∫ r in Ioc 0 (exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I)), weighted_relation_sum_1 I (weighted_relation_terms Y n w) r * weighted_relation_sum_1 I (weighted_relation_terms Y n v) r :=
  prime_window_measure_comparison A (is_chain_range_of_antitone anti) (prime_power_window_of_monotone hon anti hw) (prime_power_window_of_monotone hon anti wed_100) (fst_mem_range_of_mem_list w)
    (fst_mem_range_of_mem_list v)

theorem weighted_pairing_add_right (hon : ∀ i, (Y i).power_series_evaluation_condition I) (anti : Antitone Y) {u w v : Fin (n + 1) → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hw : ∀ k, 0 ≤ w k) (wed_100 : ∀ k, 0 ≤ v k) :
    matrix_family_bilinear_form (weighted_measure_element A Y n u) (weighted_measure_element A Y n (w + v)) = matrix_family_bilinear_form (weighted_measure_element A Y n u) (weighted_measure_element A Y n w) + matrix_family_bilinear_form (weighted_measure_element A Y n u) (weighted_measure_element A Y n v) := by
  have hwv : ∀ k, 0 ≤ (w + v) k := fun k => add_nonneg (hw k) (wed_100 k)
  rw [residue_tuple_list_condition A hon anti hu hwv, residue_tuple_list_condition A hon anti hu hw, residue_tuple_list_condition A hon anti hu wed_100,
    ← integral_add (integrable_on_level_product hu hw _) (integrable_on_level_product hu wed_100 _)]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  simp only [weighted_list_sum_add, mul_add]

theorem weighted_pairing_smul_right (hon : ∀ i, (Y i).power_series_evaluation_condition I) (anti : Antitone Y) {u w : Fin (n + 1) → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hw : ∀ k, 0 ≤ w k) (c : ℝ≥0) :
    matrix_family_bilinear_form (weighted_measure_element A Y n u) (weighted_measure_element A Y n fun k => c * w k) = c * matrix_family_bilinear_form (weighted_measure_element A Y n u) (weighted_measure_element A Y n w) := by
  have h_loc_8932 : ∀ k, 0 ≤ c * w k := fun k => mul_nonneg c.2 (hw k)
  rw [residue_tuple_list_condition A hon anti hu h_loc_8932, residue_tuple_list_condition A hon anti hu hw, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  simp only [weighted_list_sum_smul]
  ring

theorem cone_norm_nonneg {X : Type*} [MetricSpace X] [MetricCone X] (x : X) : 0 ≤ isi_100 x := by
  unfold isi_100; exact dist_nonneg

theorem bilinear_form_zero_left_1 {X : Type*} [MetricSpace X] [MetricCone X] (p : X) : matrix_family_bilinear_form 0 p = 0 := by
  rw [matrix_family_pairing_comm, bilinear_form_zero_right_3]

theorem exists_common_additive_pairing_cone (hon : ∀ i, (Y i).power_series_evaluation_condition I) (anti : Antitone Y) (trace_span_of_paired_scalars : ∀ i, n ≤ i → Y i = Y n) :
    ∃ 𝒦 : Set A.M.F, AdditivePairingCone 𝒦 ∧ ∀ i, A.F (configuration_space.F (Y i)) ∈ 𝒦 := by
  have prime_sum_eq_zeta : ∀ {w v : Fin (n + 1) → ℝ}, (∀ k, 0 ≤ w k) → (∀ k, 0 ≤ v k) →
      weighted_measure_element A Y n w ⊞₂ weighted_measure_element A Y n v = weighted_measure_element A Y n (w + v) := by
    intro w v hw wed_100
    have hwv : ∀ k, 0 ≤ (w + v) k := fun k => add_nonneg (hw k) (wed_100 k)
    have h_loc_14490 := weighted_pairing_add_right A hon anti hwv hw wed_100
    have h_loc_17883 := weighted_pairing_add_right A hon anti hw hw wed_100
    have h_loc_16899 := weighted_pairing_add_right A hon anti wed_100 hw wed_100
    have c₁ := matrix_family_pairing_comm (weighted_measure_element A Y n (w + v)) (weighted_measure_element A Y n w)
    have c₂ := matrix_family_pairing_comm (weighted_measure_element A Y n (w + v)) (weighted_measure_element A Y n v)
    have c₃ := matrix_family_pairing_comm (weighted_measure_element A Y n v) (weighted_measure_element A Y n w)
    have hsq : isi_100 (weighted_measure_element A Y n w ⊞₂ weighted_measure_element A Y n v) ^ 2 =
        matrix_family_bilinear_form (weighted_measure_element A Y n (w + v)) (weighted_measure_element A Y n w) + matrix_family_bilinear_form (weighted_measure_element A Y n (w + v)) (weighted_measure_element A Y n v) := by
      rw [norm_add_sq_1, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq]
      linarith
    have hn : isi_100 (weighted_measure_element A Y n (w + v)) ^ 2 = isi_100 (weighted_measure_element A Y n w ⊞₂ weighted_measure_element A Y n v) ^ 2 := by
      rw [← pairing_self_eq_norm_sq, h_loc_14490, hsq]
    exact (add_of_eventual_residue_model ((sq_eq_sq₀ (cone_norm_nonneg _) (cone_norm_nonneg _)).1 hn).le hsq.le).symm
  refine ⟨{y | ∃ w : Fin (n + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ y = weighted_measure_element A Y n w}, ⟨?_, ?_, ?_, ?_⟩, fun i => ?_⟩
  · refine ⟨0, fun _ => le_rfl, eq_of_sq_le_of_pairing_le ?_ ?_⟩
    · rw [bilinear_form_zero_left_1, bilinear_form_zero_left_1]
    · rw [bilinear_form_zero_left_1, residue_tuple_list_condition A hon anti (w := 0) (v := 0) (fun _ => le_rfl) (fun _ => le_rfl)]
      simp [reversed_weight_sum_apply]
  · rintro a _ ⟨w, hw, rfl⟩
    have haw : ∀ k, 0 ≤ (a : ℝ) * w k := fun k => mul_nonneg a.2 (hw k)
    refine ⟨fun k => a * w k, haw, eq_of_sq_le_of_pairing_le ?_ ?_⟩
    · rw [bilinear_form_smul_left, matrix_family_pairing_comm, bilinear_form_smul_left, bilinear_form_smul_left, weighted_pairing_smul_right A hon anti hw hw a]
    · rw [weighted_pairing_smul_right A hon anti haw hw a, matrix_family_pairing_comm, weighted_pairing_smul_right A hon anti hw hw a, bilinear_form_smul_left,
        weighted_pairing_smul_right A hon anti hw hw a]
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨v, wed_100, rfl⟩
    exact ⟨w + v, fun k => add_nonneg (hw k) (wed_100 k), prime_sum_eq_zeta hw wed_100⟩
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨v, wed_100, rfl⟩ _ ⟨u, hu, rfl⟩
    rw [prime_sum_eq_zeta hw wed_100]
    exact weighted_pairing_add_right A hon anti hu hw wed_100
  · have hj : min i n < n + 1 := Nat.lt_succ_of_le (min_le_right i n)
    set k : Fin (n + 1) := Fin.rev ⟨min i n, hj⟩ with hk
    have h_loc_6230 : Y (Fin.rev k : ℕ) = Y i := by
      rw [hk, Fin.rev_rev]
      rcases le_total i n with h | h
      · simp [min_eq_left h]
      · simp only [min_eq_right h]
        exact (trace_span_of_paired_scalars i h).symm
    have he : ∀ k', 0 ≤ (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) k' := fun k' => by
      rw [Pi.single_apply]; split_ifs <;> norm_num
    refine ⟨Pi.single k 1, he, ?_⟩
    have hl : ∀ r, weighted_relation_sum_1 I [(Y i, 1)] r = weighted_relation_sum_1 I (weighted_relation_terms Y n (Pi.single k 1)) r := by
      intro r
      rw [reversed_weight_sum_apply, Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp), h_loc_6230]
      simp [weighted_relation_sum_1]
    have hg : Num_100 I [(Y i, 1)] := ⟨List.pairwise_singleton _ _, by simp [hon i]⟩
    have hm : ∀ p ∈ [(Y i, (1 : ℝ))], p.1 ∈ Set.range Y := by simp
    have hS := is_chain_range_of_antitone anti
    have hg' := prime_power_window_of_monotone hon anti he
    rw [configuration_eq_concatenate_singleton]
    unfold weighted_measure_element
    apply eq_of_sq_le_of_pairing_le
    · rw [prime_window_measure_comparison A hS hg hg hm hm, prime_window_measure_comparison A hS hg hg' hm (fst_mem_range_of_mem_list _)]
      simp_rw [hl]
    · rw [prime_window_measure_comparison A hS hg' hg' (fst_mem_range_of_mem_list _) (fst_mem_range_of_mem_list _), prime_window_measure_comparison A hS hg hg' hm (fst_mem_range_of_mem_list _)]
      simp_rw [hl]

end ExtendedRiemannHypothesis_1.complex_period_condition.FiniteMeasureIntegration
