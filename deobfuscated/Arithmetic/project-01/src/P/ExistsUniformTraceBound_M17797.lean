module

public import P.ExistsUniformTraceBound_M27058
import P.UniformCriterionIffCongruent_M12953

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable {Γ Δ Θ : Type}

namespace FiniteMeasureModels
abbrev finite_configuration_1 (I : Finset prime_measure_index) : Type := (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))

theorem projection_extension (I : Finset prime_measure_index) (x : finite_configuration_1 I) : fin_110 I (exists_countable_compatible_extension I x) = x :=
  funext fun n => dite_eq_left n.2

theorem apply_extension_projection {Z : characteristic_locus → Γ} {I : Finset prime_measure_index} (h : DependsOn Z (I : Set prime_measure_index)) (ω : characteristic_locus) :
    Z (exists_countable_compatible_extension I (fin_110 I ω)) = Z ω :=
  h fun _ hn => dite_eq_left hn

theorem finite_coordinate_projection_depends_on (I : Finset prime_measure_index) : DependsOn (fin_110 I) (I : Set prime_measure_index) :=
  fun _ _ h => funext fun n => h n n.2

theorem loc_finite_coordinate_projection (I : Finset prime_measure_index) : Loc (fin_110 I) := ⟨I, finite_coordinate_projection_depends_on I⟩

theorem depends_on_of_observable {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {S : Set prime_measure_index} (h : DependsOn Z S) (h' : observable_relation Z' Z) :
    DependsOn Z' S := fun _ _ e => h' _ _ (h e)

theorem depends_on_pair_union {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {I I' : Finset prime_measure_index} (h : DependsOn Z (I : Set prime_measure_index))
    (h' : DependsOn Z' (I' : Set prime_measure_index)) : DependsOn (exi_114 Z Z') ((I ∪ I' : Finset prime_measure_index) : Set prime_measure_index) :=
  fun _ _ e => Prod.ext (h fun n hn => e n (by simp [show n ∈ I from hn]))
    (h' fun n hn => e n (by simp [show n ∈ I' from hn]))

theorem observable_relation_comp_1 (Z : characteristic_locus → Γ) (f : Γ → Δ) : observable_relation (fun ω => f (Z ω)) Z := fun _ _ e => congrArg f e

theorem exists_predicate_of_observable {Z : characteristic_locus → Γ} {A : characteristic_locus → Prop} (h : observable_relation A Z) : ∃ P : Γ → Prop, A = fun ω => P (Z ω) :=
  ⟨fun c => ∃ ω, Z ω = c ∧ A ω, funext fun ω => propext
    ⟨fun a => ⟨ω, rfl, a⟩, fun ⟨ω', e, a⟩ => h ω' ω e ▸ a⟩⟩
end FiniteMeasureModels

theorem depends_on_iff_kernel_condition {Z : characteristic_locus → Γ} {I : Finset prime_measure_index} :
    DependsOn Z (I : Set prime_measure_index) ↔ RelationTerm.power_series_evaluation_condition (Setoid.ker Z) I :=
  ⟨fun h _ _ e => h (coefficient_order_condition.invariant_pair_approximation_iff.1 e), fun h _ _ e => h (coefficient_order_condition.invariant_pair_approximation_iff.2 e)⟩

theorem Loc.smooth_curve_pair_function {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : observable_relation Z' Z) : Loc Z' :=
  h.imp fun _ hI => FiniteMeasureModels.depends_on_of_observable hI h'
theorem Loc.comp {Z : characteristic_locus → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (f ∘ Z) := h.smooth_curve_pair_function (FiniteMeasureModels.observable_relation_comp_1 Z f)
theorem Loc.exi_114 {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : Loc Z') : Loc (exi_114 Z Z') :=
  let ⟨_, hI⟩ := h
  let ⟨_, hI'⟩ := h'
  ⟨_, FiniteMeasureModels.depends_on_pair_union hI hI'⟩
theorem Loc.wei_100 {σ : Type} [Finite σ] {Γ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α} (h : ∀ α, Loc (Z α)) :
    Loc fun ω α => Z α ω := by
  have := Fintype.ofFinite σ
  choose I hI using h
  refine ⟨Finset.univ.biUnion I, fun ω ω' e => funext fun α => hI α fun n hn => e n ?_⟩
  exact Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, hn⟩
theorem Loc.finite_range_of_map_mem_finset {Z : characteristic_locus → Γ} (h : Loc Z) : (Set.range Z).Finite := by
  obtain ⟨I, hI⟩ := h
  refine (Set.finite_range fun x => Z (exists_countable_compatible_extension I x)).subset ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨fin_110 I ω, FiniteMeasureModels.apply_extension_projection hI ω⟩

theorem ker_reindex_eq_move (g : residue_coordinate_space) (Z : characteristic_locus → Γ) : Setoid.ker (prime_power_lift_condition_reindex g Z) = RelationTerm.move g.1 (Setoid.ker Z) := rfl
theorem ker_finite_coordinate_projection (I : Finset prime_measure_index) : Setoid.ker (fin_110 I) = exists_integral_tuple_of_valuation_bound I := rfl
theorem reindex_eq_self_iff_mem_stabilizer {g : residue_coordinate_space} {Z : characteristic_locus → Γ} : prime_power_lift_condition_reindex g Z = Z ↔ g ∈ trace_span_of_paired_scalars (Setoid.ker Z) := by
  refine ⟨fun h ω => ?_, fun h => funext fun ω => ?_⟩
  · simpa using (congrFun h (g.1 ω)).symm
  · simpa using (h (g.1.symm ω)).symm

namespace FiniteMeasureModels
theorem reindex_mul (g h : residue_coordinate_space) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex (g * h) Z = prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex h Z) := rfl
theorem reindex_inv_cancel (g : residue_coordinate_space) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)

theorem depends_on_reindexed_set {g : residue_coordinate_space} {I : Finset prime_measure_index} (hg : Renaming g.1 I) {Z : characteristic_locus → Γ}
    (h : DependsOn Z (I : Set prime_measure_index)) : DependsOn (prime_power_lift_condition_reindex g Z) (I : Set prime_measure_index) :=
  fun _ _ e => h (coefficient_order_condition.invariant_pair_approximation_iff.1 (hg.exi_104.2 _ _ (coefficient_order_condition.invariant_pair_approximation_iff.2 e)))

theorem exists_common_number_field_extension {Z : characteristic_locus → Γ} (h : Loc Z) (g : residue_coordinate_space) :
    ∃ I : Finset prime_measure_index, DependsOn Z (I : Set prime_measure_index) ∧ Renaming g.1 I := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, blo_104⟩ := g.2
  exact ⟨I ∪ J, hI.mono (by simp), blo_104.mono Finset.subset_union_right⟩

theorem exists_common_finite_support_1 {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset prime_measure_index, DependsOn Z (I : Set prime_measure_index) ∧ DependsOn Z' (I : Set prime_measure_index) :=
  let ⟨I, hI⟩ := h.exi_114 h'
  ⟨I, fun _ _ e => congrArg Prod.fst (hI e), fun _ _ e => congrArg Prod.snd (hI e)⟩

theorem measurable_finite_coordinate_projection (I : Finset prime_measure_index) : Measurable (fin_110 I) :=
  Measurable.of_eval fun n => measurable_pi_apply n.1

theorem configuration_singleton_measure (I : Finset prime_measure_index) (x : finite_configuration_1 I) :
    (IntegralFieldRealization.map (fin_110 I)).real {x} = 1 / Fintype.card (finite_configuration_1 I) := by
  have h : IntegralFieldRealization.map (fin_110 I) = _ := Measure.infinitePi_map_restrict _
  rw [h, measureReal_def, Measure.pi_singleton]
  simp [ENNReal.toReal_prod]

theorem measure_comp_equiv {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → Prop) :
    complex_function_condition_2.thi_100 (fun x => p (e x)) = complex_function_condition_2.thi_100 p := by
  classical
  unfold complex_function_condition_2.thi_100
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e fun x => by simp
end FiniteMeasureModels

theorem Loc.prime_power_lift_condition_reindex {Z : characteristic_locus → Γ} (h : Loc Z) (g : residue_coordinate_space) : Loc (prime_power_lift_condition_reindex g Z) :=
  let ⟨I, hI, hg⟩ := FiniteMeasureModels.exists_common_number_field_extension h g
  ⟨I, FiniteMeasureModels.depends_on_reindexed_set hg hI⟩

theorem event_weight_eq_finite_weight {A : characteristic_locus → Prop} {I : Finset prime_measure_index} (h : DependsOn A (I : Set prime_measure_index)) : thi_100 A = finite_event_weight I A := by
  classical
  have e : {ω | A ω} = fin_110 I ⁻¹' (Finset.univ.filter fun x => A (exists_countable_compatible_extension I x) : Finset (FiniteMeasureModels.finite_configuration_1 I)) := by
    ext ω
    simp [FiniteMeasureModels.apply_extension_projection h]
  rw [thi_100, e, ← map_measureReal_apply (FiniteMeasureModels.measurable_finite_coordinate_projection I) MeasurableSet.of_discrete, ← sum_measureReal_singleton]
  simp only [FiniteMeasureModels.configuration_singleton_measure, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  unfold finite_event_weight complex_function_condition_2.thi_100
  congr

theorem frame_matrix_reindex_eq (g : residue_coordinate_space) {A : characteristic_locus → Prop} (h : Loc A) : thi_100 (prime_power_lift_condition_reindex g A) = thi_100 A := by
  obtain ⟨I, hI, hg⟩ := FiniteMeasureModels.exists_common_number_field_extension h g
  let f : FiniteMeasureModels.finite_configuration_1 I → FiniteMeasureModels.finite_configuration_1 I := fun x => fin_110 I (g.1.symm (exists_countable_compatible_extension I x))
  have inj : Function.Injective f := fun x y e => by
    have := hg.2 _ _ e
    rw [g.1.apply_symm_apply, g.1.apply_symm_apply] at this
    exact (FiniteMeasureModels.projection_extension I x).symm.trans (Eq.trans this (FiniteMeasureModels.projection_extension I y))
  rw [event_weight_eq_finite_weight hI, event_weight_eq_finite_weight (FiniteMeasureModels.depends_on_reindexed_set hg hI), finite_event_weight, finite_event_weight,
    ← FiniteMeasureModels.measure_comp_equiv (Equiv.ofBijective f inj.bijective_of_finite) fun x => A (exists_countable_compatible_extension I x)]
  exact congrArg complex_function_condition_2.thi_100 (funext fun x => (FiniteMeasureModels.apply_extension_projection hI _).symm)

namespace FiniteMeasureModels
theorem frame_weight_nonneg (A : characteristic_locus → Prop) : 0 ≤ thi_100 A := measureReal_nonneg
theorem event_weight_le_one (A : characteristic_locus → Prop) : thi_100 A ≤ 1 := measureReal_le_one
theorem frame_matrix_congr {A B : characteristic_locus → Prop} (h : ∀ ω, A ω ↔ B ω) : thi_100 A = thi_100 B :=
  congrArg thi_100 (funext fun ω => propext (h ω))
theorem probability_eq_one_of_forall {A : characteristic_locus → Prop} (h : ∀ ω, A ω) : thi_100 A = 1 := by
  rw [thi_100, Set.eq_univ_of_forall (s := {ω | A ω}) h, probReal_univ]
theorem measure_eq_zero_of_forall_not {A : characteristic_locus → Prop} (h : ∀ ω, ¬ A ω) : thi_100 A = 0 := by
  rw [thi_100, Set.eq_empty_of_forall_notMem (s := {ω | A ω}) h, measureReal_empty]

theorem measurable_set_of_local {A : characteristic_locus → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  have e : {ω | A ω} = fin_110 I ⁻¹' {x | A (exists_countable_compatible_extension I x)} := by
    ext ω
    simp [apply_extension_projection hI]
  exact e ▸ measurable_finite_coordinate_projection I MeasurableSet.of_discrete

theorem realization_order_pos {A : characteristic_locus → Prop} (h : Loc A) {ω : characteristic_locus} (hω : A ω) : 0 < thi_100 A := by
  classical
  obtain ⟨I, hI⟩ := h
  rw [event_weight_eq_finite_weight hI, finite_event_weight, complex_function_condition_2.thi_100]
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨fin_110 I ω, ?_⟩)) (Nat.cast_pos.2 Fintype.card_pos)
  simpa [apply_extension_projection hI] using hω

theorem sum_fiber_measure_eq {Z : characteristic_locus → Γ} {A : characteristic_locus → Prop} (int_109 : Loc Z) (hA : Loc A) {s : Finset Γ}
    (hs : ∀ ω, A ω → Z ω ∈ s) : ∑ c ∈ s, thi_100 (fun ω => Z ω = c ∧ A ω) = thi_100 A := by
  have e : {ω | A ω} = ⋃ c ∈ s, {ω | Z ω = c ∧ A ω} := by
    ext ω
    simpa using hs ω
  rw [thi_100, e, measureReal_biUnion_finset]
  · rfl
  · exact fun c _ c' _ ne => Set.disjoint_left.2 fun ω h h' => ne (h.1.symm.trans h'.1)
  · exact fun c _ => measurable_set_of_local ((int_109.exi_114 hA).comp fun x => x.1 = c ∧ x.2)

open Classical in
theorem frame_predicate_rename {Z : characteristic_locus → Γ} (int_109 : Loc Z) (P : Γ → Prop) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    thi_100 (fun ω => P (Z ω)) = ∑ c ∈ s.filter P, thi_100 fun ω => Z ω = c := by
  rw [← sum_fiber_measure_eq (A := fun ω => P (Z ω)) int_109 (int_109.comp P) (s := s.filter P) fun ω h => Finset.mem_filter.2 ⟨hs ω, h⟩]
  refine Finset.sum_congr rfl fun c hc => frame_matrix_congr fun ω => ⟨And.left, fun e => ⟨e, ?_⟩⟩
  exact (e ▸ (Finset.mem_filter.1 hc).2 : P (Z ω))

theorem analytic_interpolation_of_height_bound {Z : characteristic_locus → Γ} (h : Loc Z) : ∃ s : Finset Γ, ∀ ω, Z ω ∈ s :=
  ⟨h.finite_range_of_map_mem_finset.toFinset, fun ω => by simp⟩

theorem sum_fiber_measures_eq_one {Z : characteristic_locus → Γ} (int_109 : Loc Z) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    ∑ c ∈ s, thi_100 (fun ω => Z ω = c) = 1 := by
  have h := sum_fiber_measure_eq (A := fun _ => True) int_109 (int_109.comp fun _ => True) (s := s) fun ω _ => hs ω
  rw [probability_eq_one_of_forall fun _ => trivial] at h
  simpa using h

theorem uniform_event_pullback_eq [Fintype Γ] {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (P : Γ → Prop) : thi_100 (fun ω => P (E ω)) = complex_function_condition_2.thi_100 P := by
  rw [frame_predicate_rename h.1 P (s := Finset.univ) fun _ => Finset.mem_univ _, complex_function_condition_2.thi_100]
  simp [h.2, div_eq_mul_inv]

theorem independent_intersection_product {A A' : characteristic_locus → Prop} {I I' : Finset prime_measure_index} (h : DependsOn A (I : Set prime_measure_index))
    (h' : DependsOn A' (I' : Set prime_measure_index)) (hd : Disjoint I I') : thi_100 (fun ω => A ω ∧ A' ω) = thi_100 A * thi_100 A' := by
  have coords : ProbabilityTheory.iIndepFun (fun n (ω : characteristic_locus) => ω n) IntegralFieldRealization :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have ind := (coords.indepFun_finset I I' hd measurable_pi_apply).measure_inter_preimage_eq_mul
    {x | A (exists_countable_compatible_extension I x)} {x | A' (exists_countable_compatible_extension I' x)} MeasurableSet.of_discrete MeasurableSet.of_discrete
  have e : (fun (ω : characteristic_locus) (n : I) => ω n) ⁻¹' {x | A (exists_countable_compatible_extension I x)} = {ω | A ω} :=
    Set.ext fun ω => (apply_extension_projection h ω).to_iff
  have e' : (fun (ω : characteristic_locus) (n : I') => ω n) ⁻¹' {x | A' (exists_countable_compatible_extension I' x)} = {ω | A' ω} :=
    Set.ext fun ω => (apply_extension_projection h' ω).to_iff
  rw [e, e'] at ind
  exact (congrArg ENNReal.toReal ind).trans ENNReal.toReal_mul
end FiniteMeasureModels

end Ari_102.PrimeLocalAnalysis
