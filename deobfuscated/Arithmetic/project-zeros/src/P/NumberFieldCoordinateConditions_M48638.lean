module

public import P.MonotoneSetoidComap_M89919
public import P.ComapTrivialOrDiscrete_M89046
public import P.MatrixFamilyPairingComm_M10674
public import P.ArithmeticAction_M35644

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.FiniteMeasureIntegration

open Ari_102 Ari_102.FiniteIntegration MetricCone

def concatenate_intervals : List (RelationTerm prime_measure_index × ℝ) → configuration_space prime_measure_index
  | [] => mat_100 fun _ => ⊤
  | p :: l => mat_100 fun t => if t ≤ p.2 then p.1 else concatenate_intervals l (t - p.2)

def Num_100 (I : Finset prime_measure_index) (l : List (RelationTerm prime_measure_index × ℝ)) : Prop :=
  l.Pairwise (fun p q => p.1 ≤ q.1) ∧ ∀ p ∈ l, p.1.power_series_evaluation_condition I ∧ 0 ≤ p.2

def weighted_relation_sum_1 (I : Finset prime_measure_index) (l : List (RelationTerm prime_measure_index × ℝ)) (r : ℝ) : ℝ :=
  (l.map fun p => if r ≤ exists_uniform_residue_bound I p.1 then p.2 else 0).sum

theorem concatenate_nil {t : ℝ} (ht : 0 < t) : concatenate_intervals [] t = ⊤ := by
  simp [concatenate_intervals, mat_100, not_le.2 ht]

theorem concatenate_intervals_cons (Y : RelationTerm prime_measure_index) (a : ℝ) (l : List (RelationTerm prime_measure_index × ℝ)) {t : ℝ} (ht : 0 < t) :
    concatenate_intervals ((Y, a) :: l) t = if t ≤ a then Y else concatenate_intervals l (t - a) := by
  simp [concatenate_intervals, mat_100, not_le.2 ht]

theorem concatenate_intervals_nonpos (l : List (RelationTerm prime_measure_index × ℝ)) {t : ℝ} (ht : t ≤ 0) : concatenate_intervals l t = ⊥ := by
  cases l <;> simp [concatenate_intervals, mat_100, ht]

theorem concatenate_eq_top_or_mem (l : List (RelationTerm prime_measure_index × ℝ)) {t : ℝ} (ht : 0 < t) :
    concatenate_intervals l t = ⊤ ∨ ∃ p ∈ l, concatenate_intervals l t = p.1 := by
  induction l generalizing t with
  | nil => exact Or.inl (concatenate_nil ht)
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    rw [concatenate_intervals_cons Y a l ht]
    split_ifs with h
    · exact Or.inr ⟨(Y, a), List.mem_cons_self, rfl⟩
    · rcases ih (t := t - a) (by linarith [not_le.1 h]) with h' | ⟨q, hq, e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem Num_100.chart_comparison_of_graded_generators {I : Finset prime_measure_index} {p : RelationTerm prime_measure_index × ℝ} {l : List (RelationTerm prime_measure_index × ℝ)} (h : Num_100 I (p :: l)) :
    Num_100 I l :=
  ⟨(List.pairwise_cons.1 h.1).2, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩

theorem concatenate_chain_filtration {I : Finset prime_measure_index} {l : List (RelationTerm prime_measure_index × ℝ)} (h : Num_100 I l) :
    (concatenate_intervals l).ProjectiveKobayashiChain ∧ (concatenate_intervals l).FiniteLeftContinuousFiltration I := by
  induction l with
  | nil =>
    refine kobayashi_chain_properties monotone_const ?_ (fun _ => ⟨1, one_pos, fun _ _ => rfl⟩) ⟨0, rfl⟩
      (fun _ _ => show exists_integral_tuple_of_valuation_bound I ≤ ⊤ from le_top)
    rw [Set.range_const]
    exact Set.finite_singleton _
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    obtain ⟨hc, hon⟩ := ih h.chart_comparison_of_graded_generators
    have hY : Y.power_series_evaluation_condition I := (h.2 (Y, a) List.mem_cons_self).1
    have hle : ∀ q ∈ l, Y ≤ q.1 := (List.pairwise_cons.1 h.1).1
    have com_102 : ∀ s, 0 < s → Y ≤ concatenate_intervals l s := fun s hs => by
      rcases concatenate_eq_top_or_mem l hs with e | ⟨q, hq, e⟩
      · rw [e]; exact le_top
      · rw [e]; exact hle q hq
    refine kobayashi_chain_properties (φ := fun t => if t ≤ a then Y else concatenate_intervals l (t - a)) ?_ ?_ ?_ ?_ ?_
    · intro t₁ t₂ h₁₂
      simp only
      split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · exact com_102 _ (by linarith [not_le.1 h₂])
      · exact absurd (h₁₂.trans h₂) h₁
      · exact hon.mono (by linarith)
    · refine ((Set.finite_singleton Y).union hon.finite).subset ?_
      rintro _ ⟨t, rfl⟩
      simp only
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr ⟨_, rfl⟩
    · intro t
      by_cases ht : t ≤ a
      · exact ⟨1, one_pos, fun s hs => by simp only [ht, hs.2.trans ht, ite_true]⟩
      · obtain ⟨ε, hε, hε'⟩ := hon.left (t - a)
        refine ⟨min ε (t - a), lt_min hε (by linarith [not_le.1 ht]), fun s hs => ?_⟩
        have hm := min_le_right ε (t - a)
        have hm' := min_le_left ε (t - a)
        have hs₁ : ¬ s ≤ a := by linarith [hs.1]
        simp only [hs₁, ht, ite_false]
        exact hε' _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · obtain ⟨t₀, ht₀⟩ := hon.high
      refine ⟨a + max t₀ 1, ?_⟩
      have h₁ : ¬ a + max t₀ 1 ≤ a := by linarith [le_max_right t₀ 1]
      simp only [h₁, ite_false, add_sub_cancel_left]
      exact top_unique (ht₀ ▸ hon.mono (le_max_left t₀ 1))
    · intro t ht
      by_cases h₁ : t ≤ a
      · simp only [h₁, ite_true]; exact hY
      · simp only [h₁, ite_false]; exact hon.pos _ (by linarith [not_le.1 h₁])

theorem shift_concatenate_cons (Y : RelationTerm prime_measure_index) {a : ℝ} (ha : 0 < a) (l : List (RelationTerm prime_measure_index × ℝ)) :
    com_108 a (concatenate_intervals ((Y, a) :: l)) = concatenate_intervals l := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [com_108, mat_100, ht, ite_true]; exact (concatenate_intervals_nonpos l ht).symm
  · simp only [com_108, mat_100, ht, ite_false]
    rw [concatenate_intervals_cons Y a l (by linarith [not_le.1 ht])]
    simp only [show ¬ t + a ≤ a by linarith [not_le.1 ht], ite_false, add_sub_cancel_right]

theorem concatenate_zero_cons (Y : RelationTerm prime_measure_index) (l : List (RelationTerm prime_measure_index × ℝ)) : concatenate_intervals ((Y, 0) :: l) = concatenate_intervals l := by
  funext t
  by_cases ht : t ≤ 0
  · rw [concatenate_intervals_nonpos _ ht, concatenate_intervals_nonpos _ ht]
  · rw [concatenate_intervals_cons Y 0 l (not_le.1 ht)]
    simp only [ht, ite_false, sub_zero]

theorem configuration_eq_concatenate_singleton (Y : RelationTerm prime_measure_index) : configuration_space.F Y = concatenate_intervals [(Y, 1)] := by
  funext t
  by_cases ht : t ≤ 0
  · rw [concatenate_intervals_nonpos _ ht]; simp [configuration_space.F, ht]
  · rw [concatenate_intervals_cons Y 1 [] (not_le.1 ht)]
    by_cases h₁ : t ≤ 1
    · simp [configuration_space.F, ht, h₁]
    · simp only [configuration_space.F, ht, h₁, ite_false]
      exact (concatenate_nil (by linarith [not_le.1 h₁])).symm

theorem homogeneous_scale_apply (I : Finset prime_measure_index) (Y : RelationTerm prime_measure_index) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    sSup (exists_field_extension_of_integral I ((configuration_space.F Y).eval_weighted_homogeneous_scale a) r) = if r ≤ exists_uniform_residue_bound I Y then a else 0 := by
  split_ifs with hY
  · have e : exists_field_extension_of_integral I ((configuration_space.F Y).eval_weighted_homogeneous_scale a) r = Ioc 0 a := by
      ext t
      simp only [exists_field_extension_of_integral, mem_ofPred_eq, mem_Ioc]
      constructor
      · rintro ⟨ht, hr'⟩
        refine ⟨ht, ?_⟩
        by_contra global_bound_of_local_estimates
        rw [step_filtration_apply Y ha ht, ite_eq_right global_bound_of_local_estimates, residue_bound_top_1] at hr'
        linarith
      · rintro ⟨ht, global_bound_of_local_estimates⟩
        exact ⟨ht, by rw [step_filtration_apply Y ha ht, ite_eq_left global_bound_of_local_estimates]; exact hY⟩
    rw [e, csSup_Ioc ha]
  · have e : exists_field_extension_of_integral I ((configuration_space.F Y).eval_weighted_homogeneous_scale a) r = ∅ := by
      ext t
      simp only [exists_field_extension_of_integral, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro ht
      rw [step_filtration_apply Y ha ht]
      split_ifs
      · exact lt_of_not_ge hY
      · rw [residue_bound_top_1]; exact hr
    rw [e, Real.sSup_empty]

theorem supremum_concatenated_intervals {I : Finset prime_measure_index} {l : List (RelationTerm prime_measure_index × ℝ)} (h : Num_100 I l) {r : ℝ} (hr : 0 < r) :
    sSup (exists_field_extension_of_integral I (concatenate_intervals l) r) = weighted_relation_sum_1 I l r := by
  induction l with
  | nil =>
    have e : exists_field_extension_of_integral I (concatenate_intervals []) r = ∅ := by
      ext t
      simp only [exists_field_extension_of_integral, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro ht
      rw [concatenate_nil ht, residue_bound_top_1]; exact hr
    simp [e, weighted_relation_sum_1]
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    have ha : 0 ≤ a := (h.2 (Y, a) List.mem_cons_self).2
    have hl : weighted_relation_sum_1 I ((Y, a) :: l) r = (if r ≤ exists_uniform_residue_bound I Y then a else 0) + weighted_relation_sum_1 I l r := by
      simp [weighted_relation_sum_1]
    rw [hl]
    rcases ha.eq_or_lt with h₀ | hpos
    · subst h₀
      rw [concatenate_zero_cons, ih h.chart_comparison_of_graded_generators]
      simp
    · have h_loc_20638 : concatenate_intervals ((Y, a) :: l) a = Y := by
        rw [concatenate_intervals_cons Y a l hpos, ite_eq_left le_rfl]
      have first : ∀ t, 0 < t → t ≤ a → concatenate_intervals ((Y, a) :: l) t = concatenate_intervals ((Y, a) :: l) a := by
        intro t ht global_bound_of_local_estimates
        rw [h_loc_20638, concatenate_intervals_cons Y a l ht, ite_eq_left global_bound_of_local_estimates]
      rw [filtration_integral_supremum_estimate (concatenate_chain_filtration h).2 hpos first hr, h_loc_20638, shift_concatenate_cons Y hpos, ih h.chart_comparison_of_graded_generators,
        homogeneous_scale_apply I Y hpos hr]

theorem uniform_residue_bound_witness {I : Finset prime_measure_index} {l : List (RelationTerm prime_measure_index × ℝ)} (h : Num_100 I l) :
    ∀ t, 0 < t → exists_uniform_residue_bound I (concatenate_intervals l t) ≤ exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I) :=
  fun t ht => residue_bound_antitone I ((concatenate_chain_filtration h).2.pos t ht)

theorem concatenate_support_comparison {I : Finset prime_measure_index} {S : Set (RelationTerm prime_measure_index)} (hS : IsChain (· ≤ ·) S)
    {l l' : List (RelationTerm prime_measure_index × ℝ)} (h : Num_100 I l) (h' : Num_100 I l') (h_mem_1551 : ∀ p ∈ l, p.1 ∈ S)
    (h_arg_1337 : ∀ p ∈ l', p.1 ∈ S) : configuration_space.agree_on_finset I (concatenate_intervals l) (concatenate_intervals l') := by
  obtain ⟨hc, hon⟩ := concatenate_chain_filtration h
  obtain ⟨hc', h_loc_11025⟩ := concatenate_chain_filtration h'
  refine ⟨hon, h_loc_11025, fun s t => ?_⟩
  by_cases hs : s ≤ 0
  · left; rw [annulus_bound_eq_integral_tuple hc hs]; exact le_sup_right
  by_cases ht : t ≤ 0
  · right; rw [annulus_bound_eq_integral_tuple hc' ht]; exact le_sup_right
  rw [filtration_eq_of_pos hon (not_le.1 hs), filtration_eq_of_pos h_loc_11025 (not_le.1 ht)]
  rcases concatenate_eq_top_or_mem l (not_le.1 hs) with e | ⟨p, hp, e⟩
  · right; rw [e]; exact le_top
  rcases concatenate_eq_top_or_mem l' (not_le.1 ht) with e' | ⟨q, hq, e'⟩
  · left; rw [e']; exact le_top
  rw [e, e']
  exact hS.total (h_mem_1551 p hp) (h_arg_1337 q hq)

theorem prime_window_measure_comparison {K : Type} [Field K] (A : NormalizedMeasureAction K) {I : Finset prime_measure_index} {S : Set (RelationTerm prime_measure_index)}
    (hS : IsChain (· ≤ ·) S) {l l' : List (RelationTerm prime_measure_index × ℝ)} (h : Num_100 I l) (h' : Num_100 I l')
    (h_mem_1551 : ∀ p ∈ l, p.1 ∈ S) (h_arg_1337 : ∀ p ∈ l', p.1 ∈ S) :
    matrix_family_bilinear_form (A.F (concatenate_intervals l)) (A.F (concatenate_intervals l')) = ∫ r in Ioc 0 (exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I)), weighted_relation_sum_1 I l r * weighted_relation_sum_1 I l' r := by
  rw [A.pairing_eq_configuration_sum (concatenate_support_comparison hS h h' h_mem_1551 h_arg_1337),
    pairing_eq_integral_sup (concatenate_chain_filtration h).1 (concatenate_chain_filtration h).2 (concatenate_chain_filtration h').1 (concatenate_chain_filtration h').2 (uniform_residue_bound_witness h)]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  rw [supremum_concatenated_intervals h hr.1, supremum_concatenated_intervals h' hr.1]

theorem pairing_self_eq_norm_sq {X : Type*} [MetricSpace X] [MetricCone X] (p : X) : matrix_family_bilinear_form p p = isi_100 p ^ 2 := by
  simp only [matrix_family_bilinear_form, dist_self]; ring

theorem bilinear_form_zero_right_3 {X : Type*} [MetricSpace X] [MetricCone X] (p : X) : matrix_family_bilinear_form p 0 = 0 := by
  simp only [matrix_family_bilinear_form, isi_100, dist_self]; ring

theorem eq_of_sq_le_of_pairing_le {X : Type*} [MetricSpace X] [MetricCone X] {p q : X} (h₁ : matrix_family_bilinear_form p p = matrix_family_bilinear_form p q)
    (h₂ : matrix_family_bilinear_form q q = matrix_family_bilinear_form p q) : p = q := by
  have e : dist p q ^ 2 = matrix_family_bilinear_form p p + matrix_family_bilinear_form q q - 2 * matrix_family_bilinear_form p q := by
    rw [pairing_self_eq_norm_sq, pairing_self_eq_norm_sq]; simp only [matrix_family_bilinear_form]; ring
  rw [h₁, h₂] at e
  have : dist p q = 0 := by nlinarith [dist_nonneg (x := p) (y := q)]
  exact dist_eq_zero.1 this

end ExtendedRiemannHypothesis_1.complex_period_condition.FiniteMeasureIntegration
