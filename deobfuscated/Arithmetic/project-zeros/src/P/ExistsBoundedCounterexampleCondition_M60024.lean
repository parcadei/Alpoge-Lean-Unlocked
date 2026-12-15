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
  simpa only [Function.comp_def, Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.apply_extension_projection hI] using
    (measurable_of_countable fun x => f (exists_countable_compatible_extension I x)).comp
        (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.measurable_finite_coordinate_projection I)
private theorem local_coordinate_projection (n : prime_measure_index) : Loc fun ω : characteristic_locus => ω n :=
  ⟨{n}, fun _ _ h => h n (by simp)⟩
theorem measurable_configuration_permutation (g : configuration_permutation_subgroup) : Measurable (g.1 : characteristic_locus → characteristic_locus) :=
  measurable_pi_iff.2 fun m => measurable_of_loc ((local_coordinate_projection m).prime_power_lift_condition_reindex g⁻¹)
theorem realization_map_perm (g : configuration_permutation_subgroup) : IntegralFieldRealization.map g.1 = IntegralFieldRealization := by
  refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (fun C hC => ?_) (by simp [Measure.map_apply (measurable_configuration_permutation g)])
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hC
  have := Ari_102.PrimeLocalAnalysis.frame_matrix_reindex_eq g⁻¹ (A := fun ω : characteristic_locus => ω ∈ cylinder s S)
    ⟨s, fun x y h => by simp only [mem_cylinder]; congr 1; exact funext fun i => h i i.2⟩
  rw [Measure.map_apply (measurable_configuration_permutation g) (hS.cylinder s)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this
instance (z : ℝ) : IsProbabilityMeasure (exists_threshold_for_log_bound z) := valuation_extension_hypothesis_4.is_probability_measure_threshold z

section valuation_extension_of_weighted_sequences
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β]
theorem measure_weight_nonneg_1 (p q : Measure α) : 0 ≤ valuation_bound_weighted_family p q :=
  Real.iSup_nonneg fun _ => abs_nonneg _
theorem measure_pair_bound_comm (p q : Measure α) : valuation_bound_weighted_family p q = valuation_bound_weighted_family q p :=
  congrArg iSup (funext fun _ => abs_sub_comm _ _)
@[simp] theorem weighted_family_self (p : Measure α) : valuation_bound_weighted_family p p = 0 := by
  simp [valuation_bound_weighted_family]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure
    r]
theorem abs_measure_sub_le_bound (A : Set α) : |p.real A - q.real A| ≤ valuation_bound_weighted_family p q :=
  le_ciSup (f := fun B => |p.real B - q.real B|) ⟨1, by
    rintro _ ⟨B, rfl⟩
    exact abs_sub_le_iff.2 ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
      (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩⟩ A
theorem valuation_bound_triangle : valuation_bound_weighted_family p r ≤ valuation_bound_weighted_family p q + valuation_bound_weighted_family q r :=
  ciSup_le fun A => (abs_sub_le _ _ _).trans (add_le_add (abs_measure_sub_le_bound p q A)
      (abs_measure_sub_le_bound q r A))
theorem weight_distance_map_le (f : α → β) : valuation_bound_weighted_family (p.map f) (q.map f) ≤ valuation_bound_weighted_family p q :=
  ciSup_le fun B => by
    rw [map_measureReal_apply .of_discrete .of_discrete,
        map_measureReal_apply .of_discrete .of_discrete]
    exact abs_measure_sub_le_bound p q _
private theorem measure_le_add_discrepancy (A : Set α) : p A ≤ q A + ENNReal.ofReal (valuation_bound_weighted_family p q) := by
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := q), ← ENNReal.ofReal_add measureReal_nonneg
      (measure_weight_nonneg_1 p q)]
  exact ENNReal.ofReal_le_ofReal (by linarith [(le_abs_self _).trans (abs_measure_sub_le_bound p q A)])
private theorem product_measure_discrepancy_bound (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q']
    {A : Set (α × β)} (hA : MeasurableSet A) : (p.prod p').real A ≤ (q.prod q').real A +
        (valuation_bound_weighted_family p q + valuation_bound_weighted_family p' q') := by
  have n := measure_weight_nonneg_1 p q
  have n' := measure_weight_nonneg_1 p' q'
  have s1 : p.prod p' A ≤ q.prod p' A + ENNReal.ofReal (valuation_bound_weighted_family p q) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    refine (lintegral_mono fun y => measure_le_add_discrepancy p q _).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have s2 : q.prod p' A ≤ q.prod q' A + ENNReal.ofReal (valuation_bound_weighted_family p' q') := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    refine (lintegral_mono fun x => measure_le_add_discrepancy p' q' _).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ofReal_measureReal,
    add_comm (ENNReal.ofReal (valuation_bound_weighted_family p q)), ← add_assoc]
  exact s1.trans (by gcongr)
theorem measure_distance_prod_le [Countable β] (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure
    q'] :
    valuation_bound_weighted_family (p.prod p') (q.prod q') ≤ valuation_bound_weighted_family p q + valuation_bound_weighted_family p' q' := by
  refine ciSup_le fun A => ?_
  have hA : MeasurableSet A := by
    rw [show A = ⋃ b : β, {a | (a, b) ∈ A} ×ˢ {b} by ext ⟨a, b⟩; simp]
    exact .iUnion fun b => MeasurableSet.of_discrete.prod .of_discrete
  have h1 := product_measure_discrepancy_bound p q p' q' hA
  have h2 := product_measure_discrepancy_bound q p q' p' hA
  rw [measure_pair_bound_comm q, measure_pair_bound_comm q'] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem product_measure_bound_le_sum [Countable α] {σ : Type} [Fintype σ] (μ ν : σ → Measure α) [∀ a,
    IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)] : valuation_bound_weighted_family (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, valuation_bound_weighted_family (μ a) (ν a) := by
  classical
  revert μ ν
  refine Fintype.induction_empty_option (P := fun σ _ => ∀ (μ ν : σ → Measure α)
    [∀ a, IsProbabilityMeasure (μ a)] [∀ a, IsProbabilityMeasure (ν a)],
    valuation_bound_weighted_family (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, valuation_bound_weighted_family (μ a) (ν a)) ?_ ?_ ?_ σ
  · intro σ' τ' _ e ih μ ν _ _
    letI := Fintype.ofEquiv τ' e.symm
    rw [← (measurePreserving_piCongrLeft (μ := μ) e).map_eq,
      ← (measurePreserving_piCongrLeft (μ := ν) e).map_eq,
      ← e.sum_comp fun a => valuation_bound_weighted_family (μ a) (ν a)]
    exact (weight_distance_map_le _ _ _).trans (ih (fun a => μ (e a)) fun a => ν (e a))
  · intro μ ν _ _
    simp [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  · intro σ' _ ih μ ν _ _
    have e : ∀ κ : Option σ' → Measure α, κ = fun o => o.elim (κ none) fun a => κ (some a) :=
      fun κ => funext fun o => by cases o <;> rfl
    conv_lhs => rw [e μ, e ν, ← valuation_extension_hypothesis_4.map_option_product_measure, ← valuation_extension_hypothesis_4.map_option_product_measure]
    rw [Fintype.sum_option]
    exact (weight_distance_map_le _ _ _).trans ((measure_distance_prod_le _ _ _ _).trans (add_le_add_right (ih _ _) _))
theorem map_distance_le_disagreement {f g : characteristic_locus → α} (hf : Loc f) (hg : Loc g) :
    valuation_bound_weighted_family (IntegralFieldRealization.map f) (IntegralFieldRealization.map g) ≤ IntegralFieldRealization.real {ω | f ω ≠ g ω} := by
  refine ciSup_le fun A => abs_sub_le_iff.2 ⟨?_, ?_⟩ <;>
    rw [map_measureReal_apply (measurable_of_loc hf) .of_discrete,
      map_measureReal_apply (measurable_of_loc hg) .of_discrete, sub_le_iff_le_add'] <;>
    exact (measureReal_mono fun ω h => by by_cases e : f ω = g ω <;> simp_all).trans
      (measureReal_union_le _ _)
end valuation_extension_of_weighted_sequences

theorem measurable_of_locally_constant_coords {σ : Type} {Z : σ → characteristic_locus → ℤ} (h : ∀ α, Loc
    (Z α)) : Measurable fun ω α => Z α ω :=
  measurable_pi_iff.2 fun α => measurable_of_loc (h α)
theorem measure_fun_ne_le_sum {σ : Type} [Fintype σ] (Z Z' : σ → characteristic_locus → ℤ) :
    IntegralFieldRealization.real {ω | (fun α => Z α ω) ≠ fun α => Z' α ω} ≤ ∑ α, IntegralFieldRealization.real {ω | Z α ω ≠ Z' α ω} :=
  (measureReal_mono fun ω hω => by simpa [funext_iff] using hω).trans
      (measureReal_iUnion_fintype_le _)
theorem indep_fun_of_indep {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] [Countable α] [Countable β] {f : characteristic_locus → α} {g : characteristic_locus → β}
        (h : Indep f g) :
    ProbabilityTheory.IndepFun f g IntegralFieldRealization := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.independent_expectation_mul h (· ∈ s) (· ∈ t)
  rwa [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
open Classical in
private theorem map_integer_coordinates_eq_pi_2 {τ : Type} [Fintype τ] {w : τ → ℝ} {E : characteristic_locus → ∀ β, valuation_extension_hypothesis_4.box
    (w β)} (hE : siegel_uniformization_1 E) :
    IntegralFieldRealization.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => exists_threshold_for_log_bound (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) :=
    measurable_pi_iff.2 fun β => measurable_of_loc (hE.1.comp fun e => (e β : ℤ))
  refine Measure.ext_iff_singleton.2 fun x => ?_
  rw [Measure.map_apply hm (measurableSet_singleton x), ← Set.univ_pi_singleton, Measure.pi_pi]
  by_cases hx : ∀ β, x β ∈ valuation_extension_hypothesis_4.box (w β)
  · have e := hE.2 fun β => ⟨x β, hx β⟩
    have : (fun ω β => (E ω β : ℤ)) ⁻¹' Set.univ.pi (fun β => {x β}) = {ω | E ω = fun β => ⟨x β,
        hx β⟩} := by
      ext ω; simp [funext_iff, Subtype.ext_iff]
    rw [this, ← ofReal_measureReal]
    simp only [Ari_102.PrimeLocalAnalysis.thi_100] at e
    rw [e]
    simp [valuation_extension_hypothesis_4.box_measure_singleton, hx, Fintype.card_pi]
    rw [← Finset.prod_inv_distrib, ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨0,
        valuation_extension_hypothesis_4.zero_mem_box_1 _⟩)),
      ENNReal.ofReal_natCast]
  · push_neg at hx
    obtain ⟨β, hβ⟩ := hx
    rw [Finset.prod_eq_zero (Finset.mem_univ β) (by rw [valuation_extension_hypothesis_4.box_measure_singleton, if_neg hβ])]
    exact measure_mono_null (fun ω h => hβ (Set.mem_singleton_iff.1 (h β trivial) ▸
        (E ω β).2)) measure_empty
private theorem product_measure_independence {σ τ : Type} [Fintype σ] [Fintype τ] {Z : characteristic_locus → σ → ℤ} (h : Loc Z)
    (w : τ → ℝ) :
    ∃ W : τ → characteristic_locus → ℤ, (∀ β, Loc (W β)) ∧ (IntegralFieldRealization.map (fun ω β => W β ω) = Measure.pi fun β => exists_threshold_for_log_bound
        (w β)) ∧
      ProbabilityTheory.IndepFun (fun ω β => W β ω) Z IntegralFieldRealization := by
  classical
  haveI : Nonempty (∀ β, valuation_extension_hypothesis_4.box (w β)) := ⟨fun β => ⟨0, valuation_extension_hypothesis_4.zero_mem_box_1 _⟩⟩
  obtain ⟨E, hE, hi⟩ := Ari_102.PrimeLocalAnalysis.exists_independent_subset_rank_bound (∀ β, valuation_extension_hypothesis_4.box (w β)) h
  exact ⟨fun β ω => E ω β, fun β => hE.1.comp fun e => (e β : ℤ), map_integer_coordinates_eq_pi_2 hE,
    indep_fun_of_indep (hi.mono (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.observable_relation_comp_1 E fun e β => (e β : ℤ))
      (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl Z))⟩
theorem disagreement_measure_le_weight {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {f f' : characteristic_locus → α}
    (h : Loc f)
    (h' : Loc f') : ∃ g : configuration_permutation_subgroup, IntegralFieldRealization.real {ω | prime_power_lift_condition_reindex g f ω ≠ f' ω} ≤ valuation_bound_weighted_family (IntegralFieldRealization.map f) (IntegralFieldRealization.map f') := by
  obtain ⟨I, hI, hI'⟩ := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.exists_common_finite_support_1 h h'
  obtain ⟨g, -, hg⟩ := Ari_102.PrimeLocalAnalysis.exists_residue_coupling_1 hI hI' fun A => by
    have := abs_measure_sub_le_bound (IntegralFieldRealization.map f) (IntegralFieldRealization.map f') A
    rw [map_measureReal_apply (measurable_of_loc h) .of_discrete,
      map_measureReal_apply (measurable_of_loc h') .of_discrete] at this
    exact (le_abs_self _).trans this
  exact ⟨g, hg⟩
namespace UltrafilterScale
variable {R : UltrafilterScale} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem index_tendsto_at_top : Tendsto R.J (R.U : Filter ℕ) atTop :=
  R.blo_104.mono_left R.hU
theorem tendsto_ultrafilter_of_bounded {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ C) :
    Tendsto f (R.U : Filter ℕ) (𝓝 (R.uniform_bound_of_projective_generators f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (R.U.map f)
    (Filter.le_principal_iff.2 (h.mono fun i hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨x, hx⟩
theorem padic_limit_eq_of_congruent {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f (R.U : Filter ℕ) (𝓝 x)) : R.uniform_bound_of_projective_generators f = x :=
  h.limUnder_eq
private theorem tendsto_vanishing_bound_and_bounds {z : ℕ → ℝ} {c : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.hom_100 z)) ∧ 0 ≤ R.hom_100 z ∧ R.hom_100 z ≤ c := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h0, h1, R.index_tendsto_at_top.eventually_gt_atTop 0] with i a b blo_104
    exact ⟨div_nonneg a blo_104.le, (div_le_iff₀ blo_104).2 b⟩
  have hT := R.tendsto_ultrafilter_of_bounded (C := c) (hb.mono fun i hi => abs_le.2 ⟨by linarith [hi.1, hi.2], hi.2⟩)
  exact ⟨hT, ge_of_tendsto hT (hb.mono fun i => And.left), le_of_tendsto hT
      (hb.mono fun i => And.right)⟩
theorem max_valuation_eq_pow_mul_max_valuation.nonneg_of_invariant_approximation {z} (h : R.max_valuation_eq_pow_mul_max_valuation z) : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i :=
  h.1.mono fun i hi => (sq_nonneg _).trans hi
theorem max_valuation_eq_pow_mul_max_valuation.tendsto_of_controlled_product {z} (h : R.max_valuation_eq_pow_mul_max_valuation z) : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝
    (R.hom_100 z)) :=
  (R.tendsto_vanishing_bound_and_bounds h.nonneg_of_invariant_approximation h.2.choose_spec.2).1
theorem max_valuation_eq_pow_mul_max_valuation.homogeneous_vanishing_bound_nonneg {z} (h : R.max_valuation_eq_pow_mul_max_valuation z) : 0 ≤ R.hom_100 z ∧ R.hom_100 z < 2 :=
  have := R.tendsto_vanishing_bound_and_bounds h.nonneg_of_invariant_approximation h.2.choose_spec.2
  ⟨this.2.1, this.2.2.trans_lt h.2.choose_spec.1⟩
theorem valuation_and_vanishing_of_limit {z : ℕ → ℝ} {t : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), R.ultrafilter_scale_value i ≤ z i)
    (ht : t < 2)
    (h : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) : R.max_valuation_eq_pow_mul_max_valuation z ∧ R.hom_100 z = t := by
  refine ⟨⟨h0, (t + 2) / 2, by linarith, ?_⟩, R.padic_limit_eq_of_congruent h⟩
  filter_upwards [h.eventually (gt_mem_nhds (show t < (t + 2) / 2 by linarith)),
    R.index_tendsto_at_top.eventually_gt_atTop 0] with i a blo_104
  exact ((div_lt_iff₀ blo_104).1 a).le
private theorem finite_family_count_condition.eventually_le_exp_of_finite_count {u : prime_measure_index_1} (h : R.finite_family_count_condition u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [hC, R.index_tendsto_at_top.eventually_ge_atTop 0] with i a blo_104
  exact a.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) blo_104))
theorem finite_family_count_condition.tendsto_log_ratio_and_nonneg {u : ℕ → ℕ} (h : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations u)) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.hom_100 fun i => Real.log (u i))) ∧ 0 ≤ R.hom_100 fun i => Real.log (u i) := by
  obtain ⟨C, hC, hb⟩ := finite_family_count_condition.eventually_le_exp_of_finite_count h
  have := R.tendsto_vanishing_bound_and_bounds (z := fun i => Real.log (u i)) (c := C)
    (.of_forall fun i => Real.log_natCast_nonneg _) ?_
  · exact ⟨this.1, this.2.1⟩
  filter_upwards [hb, R.index_tendsto_at_top.eventually_ge_atTop 0] with i hi blo_104
  rcases Nat.eq_zero_or_pos (u i) with h0 | h0
  · simp [h0, mul_nonneg hC blo_104]
  · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0)]
    simpa [algebraic_relation_of_cofinite_specializations] using hi
theorem finite_family_count_condition.add {u v : prime_measure_index_1} (h : R.finite_family_count_condition u) (h' : R.finite_family_count_condition v) : R.finite_family_count_condition (u + v) := by
  obtain ⟨C, hC, hu⟩ := finite_family_count_condition.eventually_le_exp_of_finite_count h
  obtain ⟨C', hC', wed_100⟩ := finite_family_count_condition.eventually_le_exp_of_finite_count h'
  refine ⟨C + C' + 1, ?_⟩
  filter_upwards [hu, wed_100, R.index_tendsto_at_top.eventually_ge_atTop 1] with i a b blo_104
  rw [add_mul _ 1, one_mul, Real.exp_add]
  simp only [Pi.add_apply, Int.cast_add]
  linarith [abs_add_le (u i : ℝ) (v i), Real.exp_le_exp.2 (show C * R.J i ≤
      (C + C') * R.J i by nlinarith),
    Real.exp_le_exp.2 (show C' * R.J i ≤ (C + C') * R.J i by nlinarith),
    mul_le_mul_of_nonneg_left (show 2 ≤ Real.exp (R.J i) by linarith [Real.add_one_le_exp (R.J i)])
      (Real.exp_pos ((C + C') * R.J i)).le]
theorem finite_family_count_condition.mul {u v : prime_measure_index_1} (h : R.finite_family_count_condition u) (h' : R.finite_family_count_condition v) : R.finite_family_count_condition (u * v) := by
  obtain ⟨C, hu⟩ := h
  obtain ⟨C', wed_100⟩ := h'
  refine ⟨C + C', ?_⟩
  filter_upwards [hu, wed_100] with i a b
  simp only [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add]
  exact mul_le_mul a b (abs_nonneg _) (Real.exp_pos _).le
theorem finite_family_count_condition.exi_106 {u : prime_measure_index_1} (h : R.finite_family_count_condition u) : R.finite_family_count_condition (-u) := by
  simpa [UltrafilterScale.finite_family_count_condition] using h
theorem finite_family_count_const (c : ℤ) : R.finite_family_count_condition fun _ => c := by
  refine ⟨|(c : ℝ)|, ?_⟩
  filter_upwards [R.index_tendsto_at_top.eventually_ge_atTop 1] with i blo_104
  nlinarith [Real.add_one_le_exp (|(c : ℝ)| * R.J i), abs_nonneg (c : ℝ)]

theorem admissible_error_zero : R.admissible_error_sequence fun _ => 0 :=
  isBigO_zero _ _
theorem admissible_error_sequence.add {δ δ' : ℕ → ℝ} (h : R.admissible_error_sequence δ) (h' : R.admissible_error_sequence δ') : R.admissible_error_sequence fun i => δ i + δ' i :=
  IsBigO.add h h'
theorem admissible_error_sequence.expansion_const_mul {δ : ℕ → ℝ} (h : R.admissible_error_sequence δ) (c : ℝ) : R.admissible_error_sequence fun i => c * δ i :=
  h.const_mul_left c
theorem admissible_error_sequence.pol_100 {δ : σ → ℕ → ℝ} (h : ∀ α, R.admissible_error_sequence (δ α)) : R.admissible_error_sequence fun i => ∑ α, δ α i :=
  (IsBigO.sum fun α _ => h α).congr_left fun i => Finset.sum_apply i _ _
theorem admissible_error_sequence.mono' {δ δ' : ℕ → ℝ} (h : R.admissible_error_sequence δ') (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ δ i)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), δ i ≤ δ' i) : R.admissible_error_sequence δ :=
  (IsBigO.of_bound 1 (by
    filter_upwards [h0, hle] with i a b
    rw [Real.norm_of_nonneg a, Real.norm_of_nonneg (a.trans b)]
    linarith)).trans h
theorem admissible_error_sequence.mono {δ δ' : ℕ → ℝ} (h : R.admissible_error_sequence δ') (h0 : ∀ i, 0 ≤ δ i) (hle : ∀ i,
    δ i ≤ δ' i) : R.admissible_error_sequence δ :=
  h.mono' (.of_forall h0) (.of_forall hle)
theorem admissible_error_sequence.congr' {δ δ' : ℕ → ℝ} (h : R.admissible_error_sequence δ) (e : ∀ᶠ i in (R.U : Filter ℕ),
    δ i = δ' i) : R.admissible_error_sequence δ' :=
  IsBigO.congr' h e .rfl

theorem residue_family_compatible.exists_root_reflection_matrix (Z : prime_residue_family) : R.residue_family_compatible Z Z := by
  unfold UltrafilterScale.residue_family_compatible
  simpa using R.admissible_error_zero
theorem residue_family_compatible.symm {Z Z'} (h : R.residue_family_compatible Z Z') : R.residue_family_compatible Z' Z :=
  admissible_error_sequence.congr' h (.of_forall fun i => congrArg IntegralFieldRealization.real (Set.ext fun _ => ne_comm))
theorem residue_family_compatible.comp {Z Z' : σ → prime_residue_family} (h : ∀ α, R.residue_family_compatible (Z α) (Z' α)) (f : ℕ → (σ → ℤ) → ℤ) :
    R.residue_family_compatible (fun i ω => f i fun α => Z α i ω) fun i ω => f i fun α => Z' α i ω :=
  (admissible_error_sequence.pol_100 (δ := fun α i => IntegralFieldRealization.real {ω | Z α i ω ≠ Z' α i ω}) h).mono (fun i => measureReal_nonneg)
    fun i =>
    (measure_fun_ne_le_sum (fun α => Z α i) fun α => Z' α i).trans' (measureReal_mono fun ω hω e => hω
        (congrArg (f i) e))

theorem residue_families_compatible.symm {Z Z' : σ → prime_residue_family} (h : R.residue_families_compatible Z Z') : R.residue_families_compatible Z' Z :=
  admissible_error_sequence.congr' h (.of_forall fun i => measure_pair_bound_comm _ _)
theorem residue_families_compatible_of_pointwise {Z Z' : σ → prime_residue_family} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (h : ∀ α, R.residue_family_compatible (Z α) (Z' α)) : R.residue_families_compatible Z Z' :=
  (admissible_error_sequence.pol_100 h).mono (fun i => measure_weight_nonneg_1 _ _) fun i =>
    (map_distance_le_disagreement (Ari_102.PrimeLocalAnalysis.Loc.wei_100 (l · i)) (Ari_102.PrimeLocalAnalysis.Loc.wei_100 (l' · i))).trans
        (measure_fun_ne_le_sum _ _)
theorem residue_families_compatible_smul {Z : σ → prime_residue_family} (l : ∀ α i, Loc (Z α i)) (g : ProjectiveVarieties_1) : R.residue_families_compatible
    (fun α => g • Z α) Z := by
  refine admissible_error_zero.congr' (.of_forall fun i => ?_)
  have e : (IntegralFieldRealization.map fun ω α => (g • Z α) i ω) = IntegralFieldRealization.map fun ω α => Z α i ω := by
    conv_rhs => rw [← realization_map_perm (g i)⁻¹]
    rw [Measure.map_map (measurable_of_locally_constant_coords (l · i)) (measurable_configuration_permutation _)]
    rfl
  simp only [e, weighted_family_self]

theorem prime_residue_bounds.residue_condition_of_compatible {Z Z' : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.residue_families_compatible Z Z') : R.prime_residue_bounds Z' z :=
  ⟨l', h.2.1, (admissible_error_sequence.add hl.symm h.2.2).mono (fun i => measure_weight_nonneg_1 _ _) fun i => valuation_bound_triangle _ _ _⟩
theorem prime_residue_bounds.residue_compatible_of_uniformization {Z Z' : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z)
    (h' : R.prime_residue_bounds Z' z) : R.residue_families_compatible Z Z' :=
  (admissible_error_sequence.add h.2.2 h'.2.2).mono (fun i => measure_weight_nonneg_1 _ _) fun i =>
    (valuation_bound_triangle _ (Measure.pi fun α => exists_threshold_for_log_bound (z α i)) _).trans (by rw [measure_pair_bound_comm (Measure.pi _)])
theorem prime_residue_bounds.smul {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (g : ProjectiveVarieties_1) : R.prime_residue_bounds
    (fun α => g • Z α) z :=
  h.residue_condition_of_compatible (fun α i => (h.1 α i).prime_power_lift_condition_reindex (g i)) (residue_families_compatible_smul h.1 g).symm
theorem prime_residue_bounds.product_measure_weight_bound {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) {β : Type} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (F : ℕ → (σ → ℤ) → β) :
    R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => F i fun α => Z α i ω) ((Measure.pi fun α => exists_threshold_for_log_bound
        (z α i)).map (F i)) :=
  h.2.2.mono (fun i => measure_weight_nonneg_1 _ _) fun i => by
    have e : IntegralFieldRealization.map (fun ω => F i fun α => Z α i ω) = (IntegralFieldRealization.map fun ω α => Z α i ω).map (F i) :=
      (Measure.map_map .of_discrete (measurable_of_locally_constant_coords (h.1 · i))).symm
    rw [e]
    exact weight_distance_map_le _ _ _
theorem prime_residue_bounds.comp {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (e : τ ↪ σ) : R.prime_residue_bounds (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), h.2.2.mono (fun i => measure_weight_nonneg_1 _ _) fun i => by
    have := weight_distance_map_le (IntegralFieldRealization.map fun ω α => Z α i ω) (Measure.pi fun α => exists_threshold_for_log_bound (z α i)) fun x b => x
        (e b)
    rwa [valuation_extension_hypothesis_4.map_pi_embedding, Measure.map_map .of_discrete (measurable_of_locally_constant_coords
        (h.1 · i))] at this⟩
theorem prime_residue_bounds.specialization_add_smul {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (α : σ) : R.locus_weight_bound (Z α) (z α) :=
  h.comp ⟨fun _ => α, fun _ _ _ => rfl⟩
theorem locus_weight_bound.weighted_family_map_1 {Z z} (h : R.locus_weight_bound Z z) : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map (Z i)) (exists_threshold_for_log_bound
    (z i)) :=
  h.2.2.mono (fun i => measure_weight_nonneg_1 _ _) fun i => by
    have := weight_distance_map_le (IntegralFieldRealization.map fun ω (_ : Unit) => Z i ω) (Measure.pi fun _ : Unit => exists_threshold_for_log_bound
        (z i)) fun x => x ()
    rwa [valuation_extension_hypothesis_4.map_pi_unit_eval, Measure.map_map .of_discrete (measurable_of_locally_constant_coords
        (Z := fun _ : Unit => Z i) fun _ => h.1 () i)] at this
theorem locus_weight_bound_of_local {Z : prime_residue_family} {z} (l : ∀ i, Loc (Z i)) (hz : R.max_valuation_eq_pow_mul_max_valuation z)
    (h : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map (Z i)) (exists_threshold_for_log_bound (z i))) : R.locus_weight_bound Z z :=
  ⟨fun _ => l, fun _ => hz, h.mono (fun i => measure_weight_nonneg_1 _ _) fun i => by
    have := weight_distance_map_le (IntegralFieldRealization.map (Z i)) (exists_threshold_for_log_bound (z i)) fun x (_ : Unit) => x
    rwa [Measure.map_map .of_discrete (measurable_of_loc (l i)), valuation_extension_hypothesis_4.map_const_unit_eq_pi] at this⟩
theorem locus_weight_bound.rank_preserving_evaluation_bound {Z z} (h : R.locus_weight_bound Z z) : R.rooted_direction_relation Z fun i => Real.exp (z i) :=
  h.weighted_family_map_1.mono (fun i => measureReal_nonneg) fun i => by
    have := (le_abs_self _).trans (abs_measure_sub_le_bound (IntegralFieldRealization.map (Z i)) (exists_threshold_for_log_bound (z i)) {x | Real.exp
        (z i) < |(x : ℝ)|})
    rwa [map_measureReal_apply (measurable_of_loc (h.1 () i)) .of_discrete, measureReal_def (exists_threshold_for_log_bound _),
      valuation_extension_hypothesis_4.tail_mass_eq_zero, ENNReal.toReal_zero, sub_zero] at this

theorem prime_residue_bounds.residue_condition_of_avoiding_index {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (α : σ) (e : τ → σ) (he : ∀ β, e β ≠ α) :
    R.joint_vs_product_residue_error (Z α) (Z ∘ e) :=
  (((h.product_measure_weight_bound fun _ x => (x α, fun b => x (e b))).add (h.product_measure_weight_bound fun _ x => x α)).add
    (h.product_measure_weight_bound fun _ x b => x (e b))).mono (fun i => measure_weight_nonneg_1 _ _) fun i => by
    simp only [valuation_extension_hypothesis_4.map_pi_split_eq_prod _ α e he]
    exact (valuation_bound_triangle _ (((Measure.pi fun α => exists_threshold_for_log_bound (z α i)).map fun x => x α).prod
      ((Measure.pi fun α => exists_threshold_for_log_bound (z α i)).map fun x b => x (e b))) _).trans ((add_le_add_right
      ((measure_distance_prod_le _ _ _ _).trans_eq (congrArg₂ (· + ·) (measure_pair_bound_comm _ _) (measure_pair_bound_comm _ _))) _).trans_eq
      (add_assoc _ _ _).symm)
theorem joint_vs_product_residue_error.comp {Z : prime_residue_family} {V : σ → prime_residue_family} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : R.joint_vs_product_residue_error Z V)
    (f : τ → ℕ → (σ → ℤ) → ℤ) : R.joint_vs_product_residue_error Z fun β i ω => f β i fun α => V α i ω :=
  h.mono (fun i => measure_weight_nonneg_1 _ _) fun i => by
    have mem_range_iff_mul_vec_eq := measurable_of_locally_constant_coords (l' · i)
    have := weight_distance_map_le (IntegralFieldRealization.map fun ω => (Z i ω, fun α => V α i ω))
      ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map fun ω α => V α i ω)) (Prod.map id fun v β => f β i v)
    rwa [Measure.map_map .of_discrete ((measurable_of_loc (l i)).prodMk mem_range_iff_mul_vec_eq),
      ← Measure.map_prod_map _ _ measurable_id .of_discrete, Measure.map_id,
      Measure.map_map .of_discrete mem_range_iff_mul_vec_eq] at this
theorem residue_family_of_realization {Z : prime_residue_family} {V : σ → prime_residue_family} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : ∀ i, ProbabilityTheory.IndepFun (Z i) (fun ω α => V α i ω) IntegralFieldRealization) : R.joint_vs_product_residue_error Z V :=
  admissible_error_zero.congr' (.of_forall fun i => by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (measurable_of_loc (l i)).aemeasurable
      (measurable_of_locally_constant_coords (l' · i)).aemeasurable).1 (h i), weighted_family_self])
theorem prime_residue_bounds.option {V : σ → prime_residue_family} {v} (h : R.prime_residue_bounds V v) {Z z} (int_109 : R.locus_weight_bound Z z)
    (hi : R.joint_vs_product_residue_error Z V) :
    R.prime_residue_bounds (fun o : Option σ => o.elim Z V) fun o => o.elim z v :=
  ⟨fun o => o.rec (int_109.1 ()) h.1, fun o => o.rec (int_109.2.1 ()) h.2.1,
    ((admissible_error_sequence.add hi int_109.weighted_family_map_1).add h.2.2).mono (fun i => measure_weight_nonneg_1 _ _) fun i => by
    have mp := (measurable_of_loc (int_109.1 () i)).prodMk (measurable_of_locally_constant_coords (h.1 · i))
    have := weight_distance_map_le (IntegralFieldRealization.map fun ω => (Z i ω, fun α => V α i ω))
      ((exists_threshold_for_log_bound (z i)).prod (Measure.pi fun α => exists_threshold_for_log_bound (v α i))) fun c
          (o : Option σ) => o.elim c.1 c.2
    rw [valuation_extension_hypothesis_4.map_option_product_measure, Measure.map_map .of_discrete mp] at this
    refine le_trans (le_of_eq ?_) (this.trans ((valuation_bound_triangle _ ((IntegralFieldRealization.map (Z i)).prod
      (IntegralFieldRealization.map fun ω α => V α i ω)) _).trans ?_))
    · congr 2
      · funext ω o; cases o <;> rfl
      · funext o; cases o <;> rfl
    · exact (add_le_add_right (measure_distance_prod_le _ _ _ _) _).trans_eq (add_assoc _ _ _).symm⟩

theorem exists_compatible_translate {Z Z' : σ → prime_residue_family} (h : ∀ α i, Loc (Z α i)) (h' : ∀ α i, Loc (Z' α i))
    (hl : R.residue_families_compatible Z Z') : ∃ g : ProjectiveVarieties_1, ∀ α, R.residue_family_compatible (g • Z α) (Z' α) := by
  choose g hg using fun i => disagreement_measure_le_weight (Ari_102.PrimeLocalAnalysis.Loc.wei_100 (h · i)) (Ari_102.PrimeLocalAnalysis.Loc.wei_100
      (h' · i))
  exact ⟨g, fun α => admissible_error_sequence.mono hl (fun i => measureReal_nonneg) fun i =>
    (hg i).trans' (measureReal_mono fun ω hω e => hω (congrFun e α))⟩
private theorem exists_product_law_family {Z : σ → prime_residue_family} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β,
    R.max_valuation_eq_pow_mul_max_valuation (w β)) :
    ∃ W : τ → prime_residue_family, R.prime_residue_bounds W w ∧ (∀ i, IntegralFieldRealization.map (fun ω β => W β i ω) = Measure.pi fun β => exists_threshold_for_log_bound
        (w β i)) ∧
      ∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) IntegralFieldRealization := by
  choose W hl hm hi using fun i => product_measure_independence (Ari_102.PrimeLocalAnalysis.Loc.wei_100 (h · i)) fun β => w β i
  exact ⟨fun β i => W i β, ⟨fun β i => hl i β, hw, admissible_error_zero.congr' (.of_forall fun i => by
    simp only [hm i, weighted_family_self])⟩, hm, hi⟩
theorem scaled_box_comparison {Z : σ → prime_residue_family} (h : ∀ α i, Loc (Z α i)) {w : ℕ → ℝ} (hw : R.max_valuation_eq_pow_mul_max_valuation w) :
    ∃ W : prime_residue_family, R.locus_weight_bound W w ∧ ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω α => Z α i ω) IntegralFieldRealization := by
  obtain ⟨W, hW, -, hi⟩ := exists_product_law_family (τ := Unit) h fun _ => hw
  exact ⟨W (), hW, fun i => (hi i).comp (measurable_pi_apply ()) measurable_id⟩
theorem exists_residue_family_realization {Z : σ → prime_residue_family} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.max_valuation_eq_pow_mul_max_valuation
    (w β)) :
    ∃ W : τ → prime_residue_family, R.prime_residue_bounds W w ∧
      (∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) IntegralFieldRealization) ∧
      ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ) (y : ρ → ℕ → ℝ),
        R.prime_residue_bounds (fun γ i ω => f γ i fun α => Z α i ω) y →
        R.prime_residue_bounds (Sum.elim (fun γ i ω => f γ i fun α => Z α i ω) W) (Sum.elim y w) := by
  obtain ⟨W, hW, hm, hi⟩ := exists_product_law_family h hw
  refine ⟨W, hW, hi, fun {ρ} _ f y hY => ⟨fun a => a.rec hY.1 hW.1, fun a => a.rec hY.2.1 hW.2.1,
    hY.2.2.mono (fun i => measure_weight_nonneg_1 _ _) fun i => ?_⟩⟩
  have mF : Measurable fun (v : σ → ℤ) γ => f γ i v := .of_discrete
  have measure_normalization_constant : Measurable fun ω γ => f γ i fun α => Z α i ω := mF.comp (measurable_of_locally_constant_coords (h · i))
  have mem_sup_multiples_iff := measurable_of_locally_constant_coords (hW.1 · i)
  have := weight_distance_map_le (IntegralFieldRealization.map fun ω => (fun γ => f γ i fun α => Z α i ω, fun β => W β i ω))
    ((Measure.pi fun γ => exists_threshold_for_log_bound (y γ i)).prod (Measure.pi fun β => exists_threshold_for_log_bound
        (w β i))) fun c x => Sum.elim c.1 c.2 x
  rw [valuation_extension_hypothesis_4.map_prod_pi_sum, Measure.map_map .of_discrete (measure_normalization_constant.prodMk mem_sup_multiples_iff),
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map measure_normalization_constant.aemeasurable mem_sup_multiples_iff.aemeasurable).1
      ((hi i).symm.comp mF measurable_id), hm i] at this
  refine le_trans (le_of_eq ?_) (this.trans ((measure_distance_prod_le _ _ _ _).trans_eq (by simp)))
  congr 2
  · funext ω x; cases x <;> rfl
  · funext x; cases x <;> rfl
private def configuration_stabilizer (I : Finset prime_measure_index) : Subgroup configuration_permutation_subgroup where
  carrier := {k | ∀ ω, ∀ m ∈ I, k.1 ω m = ω m}
  one_mem' _ _ _ := rfl
  mul_mem' {_ k'} hk hk' ω m hm := (hk (k'.1 ω) m hm).trans (hk' ω m hm)
  inv_mem' {k} hk ω m hm := (hk (k.1.symm ω) m hm).symm.trans (congrFun (k.1.apply_symm_apply ω) m)

theorem projective_family_condition.exists_subgroup_of_finite_family {ι : Type} {H : ι → Set ProjectiveVarieties_1} (h : projective_family_condition H) (a : ι) :
    ∃ K : Subgroup ProjectiveVarieties_1, (K : Set ProjectiveVarieties_1) = H a := by
  obtain ⟨g, I, -, hH⟩ := h
  exact ⟨Subgroup.pi Set.univ fun i => (configuration_stabilizer (I a i)).comap (MulAut.conj (g i)⁻¹).toMonoidHom,
      by
    rw [hH a]; ext k; simp [Subgroup.mem_pi, configuration_stabilizer]; exact Iff.rfl⟩
end UltrafilterScale

end Ari_102.number_field_zeta_condition
