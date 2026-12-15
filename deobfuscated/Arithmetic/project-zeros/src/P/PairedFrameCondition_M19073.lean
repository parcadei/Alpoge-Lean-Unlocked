module

public import P.IsProbabilityMeasureOfOneLe_M74467

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.FinitePrimeMeasures
open UltrafilterScale

theorem is_big_o_of_nonneg_of_eventually_le {ι : Type} {l : Filter ι} {f a g : ι → ℝ} (ha : a =O[l] g) (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ᶠ i in l, f i ≤ a i) : f =O[l] g := by
  have period_pairing_add_left_1 : f =O[l] a := by
    refine IsBigO.of_bound' ?_
    filter_upwards [h] with i hi
    rw [Real.norm_of_nonneg (h0 i)]
    exact le_trans hi (le_abs_self _)
  exact period_pairing_add_left_1.trans ha

variable {R : UltrafilterScale} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem admissible_error_const_div (C : ℝ) : R.admissible_error_sequence fun i => C / R.J i := by
  have := (isBigO_refl (fun i => 1 / R.J i) (R.U : Filter ℕ)).const_mul_left C
  simpa only [mul_one_div, admissible_error_sequence] using this

theorem eventually_index_pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i :=
  Filter.Tendsto.eventually_gt_atTop index_tendsto_at_top 0

theorem admissible_error_of_exp_bound {z : ℕ → ℝ} {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i ≤ Real.exp (z i)) :
    R.admissible_error_sequence fun i => 2 * u i / Real.exp (z i) := by
  apply is_big_o_of_nonneg_of_eventually_le (admissible_error_const_div 2) (fun i => by positivity)
  filter_upwards [hu, eventually_index_pos] with i hi blo_104
  rw [div_le_div_iff₀ (Real.exp_pos _) blo_104]
  nlinarith

theorem realization_map_comp {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] {Z : characteristic_locus → α}
    (l : Loc Z) (f : α → β) : (IntegralFieldRealization.map Z).map f = IntegralFieldRealization.map fun ω => f (Z ω) := by
  rw [Measure.map_map Measurable.of_discrete (measurable_of_loc l)]
  rfl

theorem valuation_bound_of_probability {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] {Z : characteristic_locus → α} (l : Loc Z) (f : α → β) (p : Measure α) [IsProbabilityMeasure p] :
    valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => f (Z ω)) (p.map f) ≤ valuation_bound_weighted_family (IntegralFieldRealization.map Z) p := by
  have := weight_distance_map_le (IntegralFieldRealization.map Z) p f
  rwa [realization_map_comp l] at this

theorem product_measure_weight_map {Z : characteristic_locus → ℤ} (l : Loc Z) (p : Measure ℤ) [IsProbabilityMeasure p] :
    valuation_bound_weighted_family (IntegralFieldRealization.map fun ω (_ : Unit) => Z ω) (Measure.pi fun _ => p) = valuation_bound_weighted_family (IntegralFieldRealization.map Z) p := by
  have e := measurePreserving_funUnique p Unit
  apply le_antisymm
  · have h := valuation_bound_of_probability l (MeasurableEquiv.funUnique Unit ℤ).symm p
    rw [e.symm.map_eq] at h
    exact h
  · have h := valuation_bound_of_probability (l.comp fun x (_ : Unit) => x) (MeasurableEquiv.funUnique Unit ℤ) (Measure.pi fun _ => p)
    rw [e.map_eq] at h
    exact h

theorem approx_uniform_iff {Z : prime_residue_family} {z} : R.locus_weight_bound Z z ↔
    (∀ i, Loc (Z i)) ∧ R.max_valuation_eq_pow_mul_max_valuation z ∧ R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map (Z i)) (exists_threshold_for_log_bound (z i)) := by
  refine ⟨fun ⟨l, hz, h⟩ => ⟨l (), hz (), ?_⟩, fun ⟨l, hz, h⟩ => ⟨fun _ => l, fun _ => hz, ?_⟩⟩
  · simpa only [product_measure_weight_map (l () _)] using h
  · simpa only [product_measure_weight_map (l _)] using h

def PairedFrameCondition (R : UltrafilterScale) (Z : prime_residue_family) (z : ℕ → ℝ) (V : τ → prime_residue_family) : Prop :=
  R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z i ω, fun β => V β i ω)) ((exists_threshold_for_log_bound (z i)).prod (IntegralFieldRealization.map fun ω β => V β i ω))

theorem paired_frame_of_residue_condition {Z : prime_residue_family} {z} {V : τ → prime_residue_family} (h : R.locus_weight_bound Z z) (hi : R.joint_vs_product_residue_error Z V) : PairedFrameCondition R Z z V := by
  have hs := (approx_uniform_iff.1 h).2.2
  apply is_big_o_of_nonneg_of_eventually_le (hi.add hs) (fun _ => measure_weight_nonneg_1 _ _) (Eventually.of_forall fun i => ?_)
  set local_section_family_1 := IntegralFieldRealization.map fun ω β => V β i ω
  have step := valuation_bound_triangle (IntegralFieldRealization.map fun ω => (Z i ω, fun β => V β i ω)) ((IntegralFieldRealization.map (Z i)).prod local_section_family_1)
    ((exists_threshold_for_log_bound (z i)).prod local_section_family_1)
  have height_bound_prod : valuation_bound_weighted_family ((IntegralFieldRealization.map (Z i)).prod local_section_family_1) ((exists_threshold_for_log_bound (z i)).prod local_section_family_1) ≤ valuation_bound_weighted_family (IntegralFieldRealization.map (Z i)) (exists_threshold_for_log_bound (z i)) := by
    simpa using measure_distance_prod_le (IntegralFieldRealization.map (Z i)) (exists_threshold_for_log_bound (z i)) local_section_family_1 local_section_family_1
  exact step.trans (add_le_add le_rfl height_bound_prod)

theorem PairedFrameCondition.locus_and_residue_of_valuation {Z : prime_residue_family} {z} {V : τ → prime_residue_family} (h : PairedFrameCondition R Z z V) (l : ∀ i, Loc (Z i))
    (l' : ∀ β i, Loc (V β i)) (hz : R.max_valuation_eq_pow_mul_max_valuation z) : R.locus_weight_bound Z z ∧ R.joint_vs_product_residue_error Z V := by
  have int_109 : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map (Z i)) (exists_threshold_for_log_bound (z i)) := by
    apply is_big_o_of_nonneg_of_eventually_le h (fun _ => measure_weight_nonneg_1 _ _) (Eventually.of_forall fun i => ?_)
    have hf := valuation_bound_of_probability ((l i).exi_114 (PrimeLocalAnalysis.Loc.wei_100 fun β => l' β i)) Prod.fst
      ((exists_threshold_for_log_bound (z i)).prod (IntegralFieldRealization.map fun ω β => V β i ω))
    rw [Measure.map_fst_prod, measure_univ, one_smul] at hf
    exact hf
  refine ⟨approx_uniform_iff.2 ⟨l, hz, int_109⟩, ?_⟩
  apply is_big_o_of_nonneg_of_eventually_le (h.add int_109) (fun _ => measure_weight_nonneg_1 _ _) (Eventually.of_forall fun i => ?_)
  set local_section_family_1 := IntegralFieldRealization.map fun ω β => V β i ω
  have step := valuation_bound_triangle (IntegralFieldRealization.map fun ω => (Z i ω, fun β => V β i ω)) ((exists_threshold_for_log_bound (z i)).prod local_section_family_1)
    ((IntegralFieldRealization.map (Z i)).prod local_section_family_1)
  have height_bound_prod : valuation_bound_weighted_family ((exists_threshold_for_log_bound (z i)).prod local_section_family_1) ((IntegralFieldRealization.map (Z i)).prod local_section_family_1) ≤ valuation_bound_weighted_family (IntegralFieldRealization.map (Z i)) (exists_threshold_for_log_bound (z i)) := by
    rw [measure_pair_bound_comm (IntegralFieldRealization.map (Z i))]
    simpa using measure_distance_prod_le (exists_threshold_for_log_bound (z i)) (IntegralFieldRealization.map (Z i)) local_section_family_1 local_section_family_1
  exact step.trans (add_le_add le_rfl height_bound_prod)

section Index
variable {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β]

theorem valuation_weight_le_joint {Z : characteristic_locus → ℤ} {V : characteristic_locus → β} (l : Loc Z) (l' : Loc V) (z : ℝ) (f : β → ℤ) (N : ℝ) :
    valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z ω + f (V ω), V ω)) ((exists_threshold_for_log_bound z).prod (IntegralFieldRealization.map V)) ≤
      valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z ω, V ω)) ((exists_threshold_for_log_bound z).prod (IntegralFieldRealization.map V)) +
        (2 * |N| / Real.exp z + IntegralFieldRealization.real {ω | N < |(f (V ω) : ℝ)|}) := by
  set g : ℤ × β → ℤ × β := fun c => (c.1 + f c.2, c.2)
  have h_loc_15793 := valuation_bound_of_probability (l.exi_114 l') g ((exists_threshold_for_log_bound z).prod (IntegralFieldRealization.map V))
  have h_loc_13279 : valuation_bound_weighted_family (((exists_threshold_for_log_bound z).prod (IntegralFieldRealization.map V)).map g) ((exists_threshold_for_log_bound z).prod (IntegralFieldRealization.map V)) ≤
      2 * |N| / Real.exp z + IntegralFieldRealization.real {ω | N < |(f (V ω) : ℝ)|} := by
    have height_bound_scaled_monomial : ∀ v ∉ {v | N < |(f v : ℝ)|}, valuation_bound_weighted_family ((exists_threshold_for_log_bound z).map fun x => x + f v) (exists_threshold_for_log_bound z) ≤ 2 * |N| / Real.exp z := by
      intro v wed_100
      have hN : |(f v : ℝ)| ≤ |N| := le_trans (not_lt.1 wed_100) (le_abs_self N)
      calc _ ≤ _ := translation_distance_le_exp_ratio z (f v)
        _ ≤ _ := by gcongr
    refine (probability_comparison_bound (exists_threshold_for_log_bound z) (exists_threshold_for_log_bound z) (IntegralFieldRealization.map V) (fun v x => x + f v) {v | N < |(f v : ℝ)|}
      (ε := 2 * |N| / Real.exp z) (by positivity) height_bound_scaled_monomial).trans (le_of_eq ?_)
    rw [map_measureReal_apply (measurable_of_loc l') MeasurableSet.of_discrete]
    rfl
  exact (valuation_bound_triangle _ _ _).trans (add_le_add h_loc_15793 h_loc_13279)

theorem local_probability_bound {α γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [Countable γ] {Z : characteristic_locus → α} {V : characteristic_locus → β} (l : Loc Z) (l' : Loc V)
    (p : Measure α) [IsProbabilityMeasure p] (p' : Measure γ) [IsProbabilityMeasure p'] (f : α → γ) :
    valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (f (Z ω), V ω)) (p'.prod (IntegralFieldRealization.map V)) ≤
      valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z ω, V ω)) (p.prod (IntegralFieldRealization.map V)) + valuation_bound_weighted_family (p.map f) p' := by
  have h_loc_15793 := valuation_bound_of_probability (l.exi_114 l') (Prod.map f id) (p.prod (IntegralFieldRealization.map V))
  have h_loc_13279 : valuation_bound_weighted_family ((p.prod (IntegralFieldRealization.map V)).map (Prod.map f id)) (p'.prod (IntegralFieldRealization.map V)) ≤ valuation_bound_weighted_family (p.map f) p' := by
    rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
    simpa using measure_distance_prod_le (p.map f) p' (IntegralFieldRealization.map V) (IntegralFieldRealization.map V)
  exact (valuation_bound_triangle _ _ _).trans (add_le_add h_loc_15793 h_loc_13279)

theorem quotient_remainder_weight_bound {W X : characteristic_locus → ℤ} {V : characteristic_locus → β} (has_lift : Loc W) (l : Loc X) (l' : Loc V) (x : ℝ) {Q : ℕ}
    (hQ : 1 ≤ Q) (hi : IndepFun W (fun ω => (X ω, V ω)) IntegralFieldRealization) :
    valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => ((W ω / (Q : ℤ), X ω % (Q : ℤ)), V ω)) ((integer_pair_measure x Q).prod (IntegralFieldRealization.map V)) ≤
      (valuation_bound_weighted_family (IntegralFieldRealization.map W) (exists_threshold_for_log_bound x) + 2 * Q / Real.exp x) +
        (valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (X ω, V ω)) ((exists_threshold_for_log_bound x).prod (IntegralFieldRealization.map V)) + 2 * Q / Real.exp x) := by
  have := is_probability_measure_of_one_le (u := Q) (by exact_mod_cast hQ)
  have lq : Loc fun ω => W ω / (Q : ℤ) := has_lift.comp (· / (Q : ℤ))
  have mul_mem_both : Loc fun ω => (X ω % (Q : ℤ), V ω) := (l.comp (· % (Q : ℤ))).exi_114 l'
  have hind : IndepFun (fun ω => W ω / (Q : ℤ)) (fun ω => (X ω % (Q : ℤ), V ω)) IntegralFieldRealization :=
    hi.comp (φ := (· / (Q : ℤ))) (ψ := Prod.map (· % (Q : ℤ)) id) Measurable.of_discrete Measurable.of_discrete
  have h_loc_20502 := valuation_bound_of_probability (lq.exi_114 mul_mem_both) MeasurableEquiv.prodAssoc.symm
    ((exists_threshold_for_log_bound (x - Real.log Q)).prod ((integer_measure Q).prod (IntegralFieldRealization.map V)))
  rw [← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map, Measure.prodAssoc_prod] at h_loc_20502
  apply h_loc_20502.trans
  rw [show IntegralFieldRealization.map (PrimeLocalAnalysis.exi_114 _ _) = _ from hind.map_prod_eq_prod_map_map (measurable_of_loc lq).aemeasurable
    (measurable_of_loc mul_mem_both).aemeasurable]
  apply (measure_distance_prod_le _ _ _ _).trans
  apply add_le_add
  · exact (valuation_bound_triangle _ _ _).trans (add_le_add (valuation_bound_of_probability has_lift (· / (Q : ℤ)) _) (threshold_div_bound x hQ))
  · exact (local_probability_bound l l' _ _ (· % (Q : ℤ))).trans (add_le_add le_rfl (residue_measure_error_le x hQ))
end Index

theorem prime_residue_bounds_pair_1 {X Y : prime_residue_family} {x y} (hX : R.locus_weight_bound X x) (hY : R.locus_weight_bound Y y) (h : R.joint_vs_product_residue_error X fun _ : Unit => Y) :
    R.prime_residue_bounds ![X, Y] ![x, y] := by
  have hc := (prime_residue_bounds.option hY hX h).comp ⟨![none, some ()], by decide⟩
  convert hc using 1 <;> funext a <;> fin_cases a <;> rfl

end Ari_102.number_field_zeta_condition.FinitePrimeMeasures
