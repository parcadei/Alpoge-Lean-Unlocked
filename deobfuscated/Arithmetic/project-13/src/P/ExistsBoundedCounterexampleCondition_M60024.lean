module

public import P.AlgebraicRelationOfCofiniteSpecializat_M02194
import P.MemBoxOfWeightGap_M66599

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

namespace Ari_102.number_field_zeta_condition

theorem measurable_of_loc {α : Type} [MeasurableSpace α] {f : characteristic_locus → α} (h : Loc f) : Measurable f := by
  obtain ⟨I, hI⟩ := h
  have : Nonempty α := ⟨f fun _ => 0⟩
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact Measurable.of_discrete.comp (Measurable.of_eval fun n => measurable_pi_apply n.1)

private theorem local_coordinate_projection (n : prime_measure_index) : Loc fun ω : characteristic_locus => ω n :=
  ⟨{n}, fun _ _ h => h n (by simp)⟩

theorem measurable_configuration_permutation (g : configuration_permutation_subgroup) : Measurable (g.1 : characteristic_locus → characteristic_locus) :=
  Measurable.of_eval fun n => measurable_of_loc ((local_coordinate_projection n).prime_power_lift_condition_reindex g⁻¹)

theorem realization_map_perm (g : configuration_permutation_subgroup) : IntegralFieldRealization.map g.1 = IntegralFieldRealization := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hl : Loc fun ω : characteristic_locus => ω ∈ (s : Set prime_measure_index).pi t :=
    ⟨s, fun ω ω' h => propext (forall₂_congr fun n hn => by rw [h n hn])⟩
  have hm : MeasurableSet ((s : Set prime_measure_index).pi t) := MeasurableSet.pi s.countable_toSet fun n _ => ht n
  have h : IntegralFieldRealization.real (g.1 ⁻¹' (s : Set prime_measure_index).pi t) = IntegralFieldRealization.real ((s : Set prime_measure_index).pi t) := PrimeLocalAnalysis.frame_matrix_reindex_eq g⁻¹ hl
  rw [Measure.map_apply (measurable_configuration_permutation g) hm,
    (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 h]
  exact Measure.infinitePi_pi _ fun n _ => ht n

instance (z : ℝ) : IsProbabilityMeasure (exists_threshold_for_log_bound z) := valuation_extension_hypothesis_4.is_probability_measure_threshold z

section valuation_extension_of_weighted_sequences
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
theorem measure_weight_nonneg_1 (p q : Measure α) : 0 ≤ valuation_bound_weighted_family p q := Real.iSup_nonneg fun _ => abs_nonneg _
theorem measure_pair_bound_comm (p q : Measure α) : valuation_bound_weighted_family p q = valuation_bound_weighted_family q p := by simp only [valuation_bound_weighted_family, abs_sub_comm]
@[simp] theorem weighted_family_self (p : Measure α) : valuation_bound_weighted_family p p = 0 := by simp [valuation_bound_weighted_family]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]
theorem abs_measure_sub_le_bound (A : Set α) : |p.real A - q.real A| ≤ valuation_bound_weighted_family p q := by
  refine le_ciSup (f := fun A : Set α => |p.real A - q.real A|) ⟨1, ?_⟩ A
  rintro _ ⟨A, rfl⟩
  have h₁ : p.real A ≤ 1 := measureReal_le_one
  have h₂ : q.real A ≤ 1 := measureReal_le_one
  have h₃ : 0 ≤ p.real A := measureReal_nonneg
  have h₄ : 0 ≤ q.real A := measureReal_nonneg
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem valuation_bound_triangle : valuation_bound_weighted_family p r ≤ valuation_bound_weighted_family p q + valuation_bound_weighted_family q r :=
  ciSup_le fun A => (abs_sub_le _ _ _).trans (add_le_add (abs_measure_sub_le_bound p q A) (abs_measure_sub_le_bound q r A))
theorem weight_distance_map_le (f : α → β) : valuation_bound_weighted_family (p.map f) (q.map f) ≤ valuation_bound_weighted_family p q := by
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  exact abs_measure_sub_le_bound p q _

private theorem measure_le_add_discrepancy (A : Set α) : p A ≤ q A + ENNReal.ofReal (valuation_bound_weighted_family p q) := by
  have h := (abs_sub_le_iff.1 (abs_measure_sub_le_bound p q A)).1
  rw [sub_le_iff_le_add'] at h
  have h₂ := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_add measureReal_nonneg (measure_weight_nonneg_1 p q), ofReal_measureReal, ofReal_measureReal] at h₂

private theorem product_measure_discrepancy_bound (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q']
    {A : Set (α × β)} (hA : MeasurableSet A) : (p.prod p').real A ≤ (q.prod q').real A + (valuation_bound_weighted_family p q + valuation_bound_weighted_family p' q') := by
  have h₁ : (p.prod p') A ≤ (q.prod p') A + ENNReal.ofReal (valuation_bound_weighted_family p q) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    refine (lintegral_mono fun y => measure_le_add_discrepancy p q _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₂ : (q.prod p') A ≤ (q.prod q') A + ENNReal.ofReal (valuation_bound_weighted_family p' q') := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    refine (lintegral_mono fun x => measure_le_add_discrepancy p' q' _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₃ := ENNReal.toReal_mono (by finiteness) (h₁.trans (add_le_add h₂ le_rfl))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (measure_weight_nonneg_1 _ _), ENNReal.toReal_ofReal (measure_weight_nonneg_1 _ _)] at h₃
  simp only [measureReal_def]
  linarith

theorem measure_distance_prod_le [Countable β] (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q'] :
    valuation_bound_weighted_family (p.prod p') (q.prod q') ≤ valuation_bound_weighted_family p q + valuation_bound_weighted_family p' q' := by
  refine ciSup_le fun A => ?_
  have hA : MeasurableSet A := by
    have e : A = ⋃ y, ((fun x => (x, y)) ⁻¹' A) ×ˢ {y} := by
      ext ⟨x, y⟩
      simp
    rw [e]
    exact MeasurableSet.iUnion fun y => MeasurableSet.of_discrete.prod MeasurableSet.of_discrete
  have h₁ := product_measure_discrepancy_bound p q p' q' hA
  have h₂ := product_measure_discrepancy_bound q p q' p' hA
  rw [measure_pair_bound_comm q p, measure_pair_bound_comm q' p'] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem product_measure_bound_le_sum [Countable α] {σ : Type} [Fintype σ] (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)] : valuation_bound_weighted_family (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, valuation_bound_weighted_family (μ a) (ν a) := by
  revert μ ν
  refine Fintype.induction_empty_option (P := fun σ _ => ∀ (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)], valuation_bound_weighted_family (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, valuation_bound_weighted_family (μ a) (ν a)) ?_ ?_ ?_ σ
  · intro σ τ _ e ih μ ν _ _
    let : Fintype σ := Fintype.ofEquiv τ e.symm
    have h := weight_distance_map_le (Measure.pi fun a => μ (e a)) (Measure.pi fun a => ν (e a))
      fun x b => x (e.symm.toEmbedding b)
    rw [valuation_extension_hypothesis_4.map_pi_embedding, valuation_extension_hypothesis_4.map_pi_embedding] at h
    simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at h
    exact h.trans ((ih _ _).trans_eq (e.sum_comp fun b => valuation_bound_weighted_family (μ b) (ν b)))
  · intro μ ν _ _
    simp [Subsingleton.elim μ ν]
  · intro σ _ ih μ ν _ _
    have e : ∀ ρ : Option σ → Measure α, ρ = fun o => o.elim (ρ none) fun a => ρ (some a) :=
      fun ρ => funext fun o => by cases o <;> rfl
    have h := weight_distance_map_le ((μ none).prod (Measure.pi fun a => μ (some a)))
      ((ν none).prod (Measure.pi fun a => ν (some a))) fun c (o : Option σ) => o.elim c.1 c.2
    rw [valuation_extension_hypothesis_4.map_option_product_measure, valuation_extension_hypothesis_4.map_option_product_measure, ← e, ← e] at h
    rw [Fintype.sum_option]
    exact h.trans ((measure_distance_prod_le _ _ _ _).trans (add_le_add le_rfl (ih _ _)))

theorem map_distance_le_disagreement {f g : characteristic_locus → α} (hf : Loc f) (hg : Loc g) :
    valuation_bound_weighted_family (IntegralFieldRealization.map f) (IntegralFieldRealization.map g) ≤ IntegralFieldRealization.real {ω | f ω ≠ g ω} := by
  have key : ∀ (f g : characteristic_locus → α) (A : Set α), IntegralFieldRealization.real (f ⁻¹' A) ≤ IntegralFieldRealization.real (g ⁻¹' A) + IntegralFieldRealization.real {ω | f ω ≠ g ω} := by
    intro f g A
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases h : f ω = g ω
    · exact Or.inl (show g ω ∈ A from h ▸ hω)
    · exact Or.inr h
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply (measurable_of_loc hf) MeasurableSet.of_discrete,
    map_measureReal_apply (measurable_of_loc hg) MeasurableSet.of_discrete]
  have h₁ := key f g A
  have h₂ := key g f A
  simp only [ne_comm (a := g _)] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
end valuation_extension_of_weighted_sequences

theorem measurable_of_locally_constant_coords {σ : Type} {Z : σ → characteristic_locus → ℤ} (h : ∀ α, Loc (Z α)) : Measurable fun ω α => Z α ω :=
  Measurable.of_eval fun α => measurable_of_loc (h α)

theorem measure_fun_ne_le_sum {σ : Type} [Fintype σ] (Z Z' : σ → characteristic_locus → ℤ) :
    IntegralFieldRealization.real {ω | (fun α => Z α ω) ≠ fun α => Z' α ω} ≤ ∑ α, IntegralFieldRealization.real {ω | Z α ω ≠ Z' α ω} := by
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_iUnion_fintype_le _)
  exact Set.mem_iUnion.2 (Function.ne_iff.1 hω)

theorem indep_fun_of_indep {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] [Countable α] [Countable β] {f : characteristic_locus → α} {g : characteristic_locus → β} (h : Indep f g) :
    ProbabilityTheory.IndepFun f g IntegralFieldRealization := by
  have hf := measurable_of_loc h.1
  have hg := measurable_of_loc h.2.1
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  refine Measure.ext_of_singleton fun c => ?_
  rw [← measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _), ← Set.singleton_prod_singleton,
    measureReal_prod_prod, map_measureReal_apply (hf.prodMk hg) MeasurableSet.of_discrete,
    map_measureReal_apply hf MeasurableSet.of_discrete, map_measureReal_apply hg MeasurableSet.of_discrete]
  exact h.2.2 c.1 c.2

open Classical in
private theorem map_integer_coordinates_eq_pi_2 {τ : Type} [Fintype τ] {w : τ → ℝ} {E : characteristic_locus → ∀ β, valuation_extension_hypothesis_4.box (w β)} (hE : siegel_uniformization_1 E) :
    IntegralFieldRealization.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => exists_threshold_for_log_bound (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := measurable_of_loc (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [valuation_extension_hypothesis_4.box_measure_singleton]
  by_cases hx : ∀ β, x β ∈ valuation_extension_hypothesis_4.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : IntegralFieldRealization.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

private theorem product_measure_independence {σ τ : Type} [Fintype σ] [Fintype τ] {Z : characteristic_locus → σ → ℤ} (h : Loc Z) (w : τ → ℝ) :
    ∃ W : τ → characteristic_locus → ℤ, (∀ β, Loc (W β)) ∧ (IntegralFieldRealization.map (fun ω β => W β ω) = Measure.pi fun β => exists_threshold_for_log_bound (w β)) ∧
      ProbabilityTheory.IndepFun (fun ω β => W β ω) Z IntegralFieldRealization := by
  classical
  have : Nonempty (∀ β, valuation_extension_hypothesis_4.box (w β)) := ⟨fun β => ⟨0, valuation_extension_hypothesis_4.zero_mem_box_1 _⟩⟩
  obtain ⟨E, hE, hi⟩ := PrimeLocalAnalysis.exists_independent_subset_rank_bound (∀ β, valuation_extension_hypothesis_4.box (w β)) h
  refine ⟨fun β ω => E ω β, fun β => hE.1.comp fun x => (x β : ℤ), map_integer_coordinates_eq_pi_2 hE, indep_fun_of_indep ?_⟩
  exact hi.mono (fun ω ω' e => by simp only [e]) fun _ _ e => e

theorem disagreement_measure_le_weight {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {f f' : characteristic_locus → α} (h : Loc f)
    (h' : Loc f') : ∃ g : configuration_permutation_subgroup, IntegralFieldRealization.real {ω | prime_power_lift_condition_reindex g f ω ≠ f' ω} ≤ valuation_bound_weighted_family (IntegralFieldRealization.map f) (IntegralFieldRealization.map f') := by
  obtain ⟨I, hI⟩ := h.exi_114 h'
  have d : DependsOn f (I : Set prime_measure_index) := fun _ _ e => congrArg Prod.fst (hI e)
  have d' : DependsOn f' (I : Set prime_measure_index) := fun _ _ e => congrArg Prod.snd (hI e)
  obtain ⟨g, -, hg⟩ := PrimeLocalAnalysis.exists_residue_coupling_1 d d' (ε := valuation_bound_weighted_family (IntegralFieldRealization.map f) (IntegralFieldRealization.map f')) fun A => by
    have := abs_measure_sub_le_bound (IntegralFieldRealization.map f) (IntegralFieldRealization.map f') A
    rw [map_measureReal_apply (measurable_of_loc h) MeasurableSet.of_discrete,
      map_measureReal_apply (measurable_of_loc h') MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans this
  exact ⟨g, hg⟩

namespace UltrafilterScale
variable {R : UltrafilterScale} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem index_tendsto_at_top : Tendsto R.J (R.U : Filter ℕ) atTop := R.blo_104.mono_left R.hU
theorem tendsto_ultrafilter_of_bounded {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ C) :
    Tendsto f (R.U : Filter ℕ) (𝓝 (R.uniform_bound_of_projective_generators f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (R.U.map f)
    (le_principal_iff.2 (h.mono fun i hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨x, hx⟩
theorem padic_limit_eq_of_congruent {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f (R.U : Filter ℕ) (𝓝 x)) : R.uniform_bound_of_projective_generators f = x := h.limUnder_eq

private theorem tendsto_vanishing_bound_and_bounds {z : ℕ → ℝ} {c : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.hom_100 z)) ∧ 0 ≤ R.hom_100 z ∧ R.hom_100 z ≤ c := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h0, h1, index_tendsto_at_top.eventually_gt_atTop 0] with i a b blo_104
    exact ⟨div_nonneg a blo_104.le, (div_le_iff₀ blo_104).2 b⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.hom_100 z)) :=
    tendsto_ultrafilter_of_bounded (C := c) (hb.mono fun i hi => (abs_of_nonneg hi.1).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb.mono fun _ hi => hi.1), le_of_tendsto ht (hb.mono fun _ hi => hi.2)⟩

theorem max_valuation_eq_pow_mul_max_valuation.nonneg_of_invariant_approximation {z} (h : R.max_valuation_eq_pow_mul_max_valuation z) : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i :=
  h.1.mono fun _ hi => (sq_nonneg _).trans hi
theorem max_valuation_eq_pow_mul_max_valuation.tendsto_of_controlled_product {z} (h : R.max_valuation_eq_pow_mul_max_valuation z) : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.hom_100 z)) :=
  (tendsto_vanishing_bound_and_bounds h.nonneg_of_invariant_approximation h.2.choose_spec.2).1
theorem max_valuation_eq_pow_mul_max_valuation.homogeneous_vanishing_bound_nonneg {z} (h : R.max_valuation_eq_pow_mul_max_valuation z) : 0 ≤ R.hom_100 z ∧ R.hom_100 z < 2 :=
  ⟨(tendsto_vanishing_bound_and_bounds h.nonneg_of_invariant_approximation h.2.choose_spec.2).2.1,
    (tendsto_vanishing_bound_and_bounds h.nonneg_of_invariant_approximation h.2.choose_spec.2).2.2.trans_lt h.2.choose_spec.1⟩
theorem valuation_and_vanishing_of_limit {z : ℕ → ℝ} {t : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), R.ultrafilter_scale_value i ≤ z i) (ht : t < 2)
    (h : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) : R.max_valuation_eq_pow_mul_max_valuation z ∧ R.hom_100 z = t := by
  refine ⟨⟨h0, (t + 2) / 2, by linarith, ?_⟩, padic_limit_eq_of_congruent h⟩
  filter_upwards [h.eventually (gt_mem_nhds (show t < (t + 2) / 2 by linarith)), index_tendsto_at_top.eventually_gt_atTop 0]
    with i hi blo_104
  exact ((div_lt_iff₀ blo_104).1 hi).le

private theorem finite_family_count_condition.eventually_le_exp_of_finite_count {u : prime_measure_index_1} (h : R.finite_family_count_condition u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [hC, index_tendsto_at_top.eventually_ge_atTop 0] with i hi blo_104
  exact hi.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C) blo_104))

theorem finite_family_count_condition.tendsto_log_ratio_and_nonneg {u : ℕ → ℕ} (h : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations u)) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.hom_100 fun i => Real.log (u i))) ∧ 0 ≤ R.hom_100 fun i => Real.log (u i) := by
  obtain ⟨C, analytic_geometry, hC⟩ := h.eventually_le_exp_of_finite_count
  have hb : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) ≤ C * R.J i := by
    filter_upwards [hC, index_tendsto_at_top.eventually_ge_atTop 0] with i hi blo_104
    rcases (u i).eq_zero_or_pos with h0 | h0
    · simpa [h0] using mul_nonneg analytic_geometry blo_104
    · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0)]
      simpa using hi
  have := tendsto_vanishing_bound_and_bounds (Eventually.of_forall fun i => Real.log_natCast_nonneg (u i)) hb
  exact ⟨this.1, this.2.1⟩
theorem finite_family_count_condition.add {u v : prime_measure_index_1} (h : R.finite_family_count_condition u) (h' : R.finite_family_count_condition v) : R.finite_family_count_condition (u + v) := by
  obtain ⟨C, analytic_geometry, hC⟩ := h.eventually_le_exp_of_finite_count
  obtain ⟨D, hD0, hD⟩ := h'.eventually_le_exp_of_finite_count
  refine ⟨C + D + 1, ?_⟩
  filter_upwards [hC, hD, index_tendsto_at_top.eventually_ge_atTop 1] with i hu wed_100 blo_104
  have h₁ : Real.exp (C * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₂ : Real.exp (D * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₃ : 2 ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
  have h₄ := abs_add_le (u i : ℝ) (v i)
  rw [Pi.add_apply, Int.cast_add, add_mul, one_mul, Real.exp_add]
  nlinarith [Real.exp_pos ((C + D) * R.J i)]
theorem finite_family_count_condition.mul {u v : prime_measure_index_1} (h : R.finite_family_count_condition u) (h' : R.finite_family_count_condition v) : R.finite_family_count_condition (u * v) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := h'
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD] with i hu wed_100
  rw [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add]
  gcongr
theorem finite_family_count_condition.exi_106 {u : prime_measure_index_1} (h : R.finite_family_count_condition u) : R.finite_family_count_condition (-u) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun i hi => by simpa using hi⟩
theorem finite_family_count_const (c : ℤ) : R.finite_family_count_condition fun _ => c := by
  refine ⟨1, ?_⟩
  filter_upwards [index_tendsto_at_top.eventually_ge_atTop |(c : ℝ)|] with i hi
  rw [one_mul]
  linarith [Real.add_one_le_exp (R.J i)]

theorem admissible_error_zero : R.admissible_error_sequence fun _ => 0 := isBigO_zero _ _
theorem admissible_error_sequence.add {δ δ' : ℕ → ℝ} (h : R.admissible_error_sequence δ) (h' : R.admissible_error_sequence δ') : R.admissible_error_sequence fun i => δ i + δ' i := IsBigO.add h h'
theorem admissible_error_sequence.expansion_const_mul {δ : ℕ → ℝ} (h : R.admissible_error_sequence δ) (c : ℝ) : R.admissible_error_sequence fun i => c * δ i := IsBigO.const_mul_left h c
theorem admissible_error_sequence.pol_100 {δ : σ → ℕ → ℝ} (h : ∀ α, R.admissible_error_sequence (δ α)) : R.admissible_error_sequence fun i => ∑ α, δ α i :=
  IsBigO.fun_sum fun α _ => h α
theorem admissible_error_sequence.mono' {δ δ' : ℕ → ℝ} (h : R.admissible_error_sequence δ') (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ δ i)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), δ i ≤ δ' i) : R.admissible_error_sequence δ := by
  refine (IsBigO.of_norm_eventuallyLE ?_).trans h
  filter_upwards [h0, hle] with i a b
  exact (Real.norm_of_nonneg a).trans_le b
theorem admissible_error_sequence.mono {δ δ' : ℕ → ℝ} (h : R.admissible_error_sequence δ') (h0 : ∀ i, 0 ≤ δ i) (hle : ∀ i, δ i ≤ δ' i) : R.admissible_error_sequence δ :=
  h.mono' (Eventually.of_forall h0) (Eventually.of_forall hle)
theorem admissible_error_sequence.congr' {δ δ' : ℕ → ℝ} (h : R.admissible_error_sequence δ) (e : ∀ᶠ i in (R.U : Filter ℕ), δ i = δ' i) : R.admissible_error_sequence δ' :=
  IsBigO.congr' h e EventuallyEq.rfl

theorem residue_family_compatible.exists_root_reflection_matrix (Z : prime_residue_family) : R.residue_family_compatible Z Z := by simpa [residue_family_compatible] using admissible_error_zero
theorem residue_family_compatible.symm {Z Z'} (h : R.residue_family_compatible Z Z') : R.residue_family_compatible Z' Z := by simpa only [residue_family_compatible, ne_comm] using h
theorem residue_family_compatible.comp {Z Z' : σ → prime_residue_family} (h : ∀ α, R.residue_family_compatible (Z α) (Z' α)) (f : ℕ → (σ → ℤ) → ℤ) :
    R.residue_family_compatible (fun i ω => f i fun α => Z α i ω) fun i ω => f i fun α => Z' α i ω :=
  (admissible_error_sequence.pol_100 h).mono (fun _ => measureReal_nonneg) fun i =>
    le_trans (measureReal_mono fun _ hω hc => hω (congrArg (f i) hc)) (measure_fun_ne_le_sum (Z · i) (Z' · i))

theorem residue_families_compatible.symm {Z Z' : σ → prime_residue_family} (h : R.residue_families_compatible Z Z') : R.residue_families_compatible Z' Z :=
  admissible_error_sequence.congr' h (Eventually.of_forall fun _ => measure_pair_bound_comm _ _)
theorem residue_families_compatible_of_pointwise {Z Z' : σ → prime_residue_family} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (h : ∀ α, R.residue_family_compatible (Z α) (Z' α)) : R.residue_families_compatible Z Z' :=
  (admissible_error_sequence.pol_100 h).mono (fun _ => measure_weight_nonneg_1 _ _) fun i =>
    (map_distance_le_disagreement (PrimeLocalAnalysis.Loc.wei_100 (l · i)) (PrimeLocalAnalysis.Loc.wei_100 (l' · i))).trans (measure_fun_ne_le_sum (Z · i) (Z' · i))
theorem residue_families_compatible_smul {Z : σ → prime_residue_family} (l : ∀ α i, Loc (Z α i)) (g : ProjectiveVarieties_1) : R.residue_families_compatible (fun α => g • Z α) Z := by
  refine admissible_error_zero.congr' (Eventually.of_forall fun i => ?_)
  have h := Measure.map_map (μ := IntegralFieldRealization) (measurable_of_locally_constant_coords (l · i)) (measurable_configuration_permutation (g i)⁻¹)
  rw [realization_map_perm] at h
  rw [h]
  exact (weighted_family_self _).symm

theorem prime_residue_bounds.residue_condition_of_compatible {Z Z' : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.residue_families_compatible Z Z') : R.prime_residue_bounds Z' z :=
  ⟨l', h.2.1, (admissible_error_sequence.add hl.symm h.2.2).mono (fun _ => measure_weight_nonneg_1 _ _) fun _ => valuation_bound_triangle _ _ _⟩
theorem prime_residue_bounds.residue_compatible_of_uniformization {Z Z' : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (h' : R.prime_residue_bounds Z' z) : R.residue_families_compatible Z Z' :=
  (admissible_error_sequence.add h.2.2 h'.2.2).mono (fun _ => measure_weight_nonneg_1 _ _) fun _ =>
    (valuation_bound_triangle _ _ _).trans_eq (congrArg _ (measure_pair_bound_comm _ _))
theorem prime_residue_bounds.smul {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (g : ProjectiveVarieties_1) : R.prime_residue_bounds (fun α => g • Z α) z :=
  h.residue_condition_of_compatible (fun α i => (h.1 α i).prime_power_lift_condition_reindex (g i)) (residue_families_compatible_smul h.1 g).symm

theorem prime_residue_bounds.product_measure_weight_bound {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) {β : Type} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (F : ℕ → (σ → ℤ) → β) :
    R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => F i fun α => Z α i ω) ((Measure.pi fun α => exists_threshold_for_log_bound (z α i)).map (F i)) := by
  refine admissible_error_sequence.mono h.2.2 (fun _ => measure_weight_nonneg_1 _ _) fun i => ?_
  have := weight_distance_map_le (IntegralFieldRealization.map fun ω α => Z α i ω) (Measure.pi fun α => exists_threshold_for_log_bound (z α i)) (F i)
  rwa [Measure.map_map Measurable.of_discrete (measurable_of_locally_constant_coords (h.1 · i))] at this

theorem prime_residue_bounds.comp {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (e : τ ↪ σ) : R.prime_residue_bounds (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), by
    simpa only [valuation_extension_hypothesis_4.map_pi_embedding, Function.comp_apply] using h.product_measure_weight_bound fun _ x β => x (e β)⟩
theorem prime_residue_bounds.specialization_add_smul {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (α : σ) : R.locus_weight_bound (Z α) (z α) :=
  h.comp ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩

theorem locus_weight_bound.weighted_family_map_1 {Z z} (h : R.locus_weight_bound Z z) : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map (Z i)) (exists_threshold_for_log_bound (z i)) := by
  simpa only [valuation_extension_hypothesis_4.map_pi_unit_eval] using prime_residue_bounds.product_measure_weight_bound h fun _ x => x ()

theorem locus_weight_bound_of_local {Z : prime_residue_family} {z} (l : ∀ i, Loc (Z i)) (hz : R.max_valuation_eq_pow_mul_max_valuation z)
    (h : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map (Z i)) (exists_threshold_for_log_bound (z i))) : R.locus_weight_bound Z z := by
  refine ⟨fun _ => l, fun _ => hz, h.mono (fun _ => measure_weight_nonneg_1 _ _) fun i => ?_⟩
  have := weight_distance_map_le (IntegralFieldRealization.map (Z i)) (exists_threshold_for_log_bound (z i)) fun x (_ : Unit) => x
  rwa [Measure.map_map Measurable.of_discrete (measurable_of_loc (l i)), valuation_extension_hypothesis_4.map_const_unit_eq_pi] at this

theorem locus_weight_bound.rank_preserving_evaluation_bound {Z z} (h : R.locus_weight_bound Z z) : R.rooted_direction_relation Z fun i => Real.exp (z i) := by
  refine h.weighted_family_map_1.mono (fun _ => measureReal_nonneg) fun i => ?_
  have := abs_measure_sub_le_bound (IntegralFieldRealization.map (Z i)) (exists_threshold_for_log_bound (z i)) {x | Real.exp (z i) < |(x : ℝ)|}
  rw [map_measureReal_apply (measurable_of_loc (h.1 () i)) MeasurableSet.of_discrete, measureReal_def (exists_threshold_for_log_bound _),
    valuation_extension_hypothesis_4.tail_mass_eq_zero, ENNReal.toReal_zero, sub_zero] at this
  exact (le_abs_self _).trans this

theorem prime_residue_bounds.residue_condition_of_avoiding_index {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (α : σ) (e : τ → σ) (he : ∀ β, e β ≠ α) :
    R.joint_vs_product_residue_error (Z α) (Z ∘ e) := by
  have h₀ := h.product_measure_weight_bound fun _ x => (x α, fun β => x (e β))
  have h₁ := h.product_measure_weight_bound fun _ x => x α
  have h₂ := h.product_measure_weight_bound fun _ x β => x (e β)
  refine (h₀.add (h₁.add h₂)).mono (fun _ => measure_weight_nonneg_1 _ _) fun i => (valuation_bound_triangle _ _ _).trans (add_le_add le_rfl ?_)
  rw [valuation_extension_hypothesis_4.map_pi_split_eq_prod _ α e he, measure_pair_bound_comm]
  exact measure_distance_prod_le _ _ _ _
theorem joint_vs_product_residue_error.comp {Z : prime_residue_family} {V : σ → prime_residue_family} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i)) (h : R.joint_vs_product_residue_error Z V)
    (f : τ → ℕ → (σ → ℤ) → ℤ) : R.joint_vs_product_residue_error Z fun β i ω => f β i fun α => V α i ω := by
  refine admissible_error_sequence.mono h (fun _ => measure_weight_nonneg_1 _ _) fun i => ?_
  have := weight_distance_map_le (IntegralFieldRealization.map fun ω => (Z i ω, fun α => V α i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map fun ω α => V α i ω))
    (Prod.map id fun x β => f β i x)
  rwa [Measure.map_map Measurable.of_discrete ((measurable_of_loc (l i)).prodMk (measurable_of_locally_constant_coords (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_of_locally_constant_coords (l' · i))] at this
theorem residue_family_of_realization {Z : prime_residue_family} {V : σ → prime_residue_family} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : ∀ i, ProbabilityTheory.IndepFun (Z i) (fun ω α => V α i ω) IntegralFieldRealization) : R.joint_vs_product_residue_error Z V := by
  refine admissible_error_zero.congr' (Eventually.of_forall fun i => ?_)
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (measurable_of_loc (l i)).aemeasurable
    (measurable_of_locally_constant_coords (l' · i)).aemeasurable).1 (h i), weighted_family_self]
theorem prime_residue_bounds.option {V : σ → prime_residue_family} {v} (h : R.prime_residue_bounds V v) {Z z} (int_109 : R.locus_weight_bound Z z) (hi : R.joint_vs_product_residue_error Z V) :
    R.prime_residue_bounds (fun o : Option σ => o.elim Z V) fun o => o.elim z v := by
  refine ⟨?_, ?_, (admissible_error_sequence.add hi (int_109.weighted_family_map_1.add h.2.2)).mono (fun _ => measure_weight_nonneg_1 _ _) fun i => ?_⟩
  · rintro (_ | α)
    exacts [int_109.1 (), h.1 α]
  · rintro (_ | α)
    exacts [int_109.2.1 (), h.2.1 α]
  have h₁ := weight_distance_map_le (IntegralFieldRealization.map fun ω => (Z i ω, fun α => V α i ω))
    ((exists_threshold_for_log_bound (z i)).prod (Measure.pi fun α => exists_threshold_for_log_bound (v α i))) fun c (o : Option σ) => o.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete ((measurable_of_loc (int_109.1 () i)).prodMk (measurable_of_locally_constant_coords (h.1 · i))),
    valuation_extension_hypothesis_4.map_option_product_measure] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((valuation_bound_triangle _ _ _).trans (add_le_add le_rfl (measure_distance_prod_le _ _ _ _))))
  congr 2
  · funext ω o
    cases o <;> rfl
  · funext o
    cases o <;> rfl

theorem exists_compatible_translate {Z Z' : σ → prime_residue_family} (h : ∀ α i, Loc (Z α i)) (h' : ∀ α i, Loc (Z' α i))
    (hl : R.residue_families_compatible Z Z') : ∃ g : ProjectiveVarieties_1, ∀ α, R.residue_family_compatible (g • Z α) (Z' α) := by
  choose g hg using fun i => disagreement_measure_le_weight (PrimeLocalAnalysis.Loc.wei_100 (h · i)) (PrimeLocalAnalysis.Loc.wei_100 (h' · i))
  refine ⟨g, fun α => admissible_error_sequence.mono hl (fun _ => measureReal_nonneg) fun i => le_trans ?_ (hg i)⟩
  exact measureReal_mono fun ω hω hc => hω (congrFun hc α)

private theorem exists_product_law_family {Z : σ → prime_residue_family} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.max_valuation_eq_pow_mul_max_valuation (w β)) :
    ∃ W : τ → prime_residue_family, R.prime_residue_bounds W w ∧ (∀ i, IntegralFieldRealization.map (fun ω β => W β i ω) = Measure.pi fun β => exists_threshold_for_log_bound (w β i)) ∧
      ∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) IntegralFieldRealization := by
  choose W hl h_loc_11455 hi using fun i => product_measure_independence (PrimeLocalAnalysis.Loc.wei_100 (h · i)) (w · i)
  refine ⟨fun β i => W i β, ⟨fun β i => hl i β, hw, ?_⟩, h_loc_11455, hi⟩
  simpa only [h_loc_11455, weighted_family_self] using admissible_error_zero

theorem scaled_box_comparison {Z : σ → prime_residue_family} (h : ∀ α i, Loc (Z α i)) {w : ℕ → ℝ} (hw : R.max_valuation_eq_pow_mul_max_valuation w) :
    ∃ W : prime_residue_family, R.locus_weight_bound W w ∧ ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω α => Z α i ω) IntegralFieldRealization := by
  obtain ⟨W, hW, -, hi⟩ := exists_product_law_family h (w := fun _ : Unit => w) fun _ => hw
  exact ⟨W (), hW.specialization_add_smul (), fun i => (hi i).comp (measurable_pi_apply ()) measurable_id⟩
theorem exists_residue_family_realization {Z : σ → prime_residue_family} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.max_valuation_eq_pow_mul_max_valuation (w β)) :
    ∃ W : τ → prime_residue_family, R.prime_residue_bounds W w ∧
      (∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) IntegralFieldRealization) ∧
      ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ) (y : ρ → ℕ → ℝ),
        R.prime_residue_bounds (fun γ i ω => f γ i fun α => Z α i ω) y →
        R.prime_residue_bounds (Sum.elim (fun γ i ω => f γ i fun α => Z α i ω) W) (Sum.elim y w) := by
  obtain ⟨W, hW, h_loc_11455, hi⟩ := exists_product_law_family h hw
  refine ⟨W, hW, hi, fun {ρ} _ f y hY => ⟨?_, ?_, hY.2.2.mono (fun _ => measure_weight_nonneg_1 _ _) fun i => ?_⟩⟩
  · rintro (γ | β)
    exacts [hY.1 γ, hW.1 β]
  · rintro (γ | β)
    exacts [hY.2.1 γ, hw β]
  have measure_normalization_constant := measurable_of_locally_constant_coords (hY.1 · i)
  have mem_sup_multiples_iff := measurable_of_locally_constant_coords (hW.1 · i)
  have hind : ProbabilityTheory.IndepFun (fun ω γ => f γ i fun α => Z α i ω) (fun ω β => W β i ω) IntegralFieldRealization :=
    (hi i).symm.comp (φ := fun x γ => f γ i x) Measurable.of_discrete measurable_id
  have h₁ := weight_distance_map_le (IntegralFieldRealization.map fun ω => (fun γ => f γ i fun α => Z α i ω, fun β => W β i ω))
    ((Measure.pi fun γ => exists_threshold_for_log_bound (y γ i)).prod (Measure.pi fun β => exists_threshold_for_log_bound (w β i))) fun c => Sum.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete (measure_normalization_constant.prodMk mem_sup_multiples_iff), valuation_extension_hypothesis_4.map_prod_pi_sum,
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map measure_normalization_constant.aemeasurable mem_sup_multiples_iff.aemeasurable).1 hind, h_loc_11455] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((measure_distance_prod_le _ _ _ _).trans_eq (by rw [weighted_family_self, add_zero])))
  congr 2
  · funext ω s
    cases s <;> rfl
  · funext s
    cases s <;> rfl

private def configuration_stabilizer (I : Finset prime_measure_index) : Subgroup configuration_permutation_subgroup where
  carrier := {k | ∀ ω, ∀ m ∈ I, k.1 ω m = ω m}
  one_mem' _ _ _ := rfl
  mul_mem' {_ k'} hk hk' ω m hm := (hk (k'.1 ω) m hm).trans (hk' ω m hm)
  inv_mem' {k} hk ω m hm := (hk (k.1.symm ω) m hm).symm.trans (congrFun (k.1.apply_symm_apply ω) m)

theorem projective_family_condition.exists_subgroup_of_finite_family {ι : Type} {H : ι → Set ProjectiveVarieties_1} (h : projective_family_condition H) (a : ι) :
    ∃ K : Subgroup ProjectiveVarieties_1, (K : Set ProjectiveVarieties_1) = H a := by
  obtain ⟨g, I, -, hH⟩ := h
  refine ⟨(Subgroup.pi Set.univ fun i => configuration_stabilizer (I a i)).comap (MulAut.conj g⁻¹).toMonoidHom, ?_⟩
  rw [hH]
  ext k
  simp only [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ, forall_const, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]
  rfl
end UltrafilterScale

end Ari_102.number_field_zeta_condition
