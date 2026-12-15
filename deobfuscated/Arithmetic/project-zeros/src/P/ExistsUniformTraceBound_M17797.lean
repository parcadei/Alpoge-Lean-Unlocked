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
  funext fun n => by simp [fin_110, exists_countable_compatible_extension, n.2]

theorem apply_extension_projection {Z : characteristic_locus → Γ} {I : Finset prime_measure_index} (h : DependsOn Z (I : Set prime_measure_index)) (ω : characteristic_locus) :
    Z (exists_countable_compatible_extension I (fin_110 I ω)) = Z ω :=
  h fun i hi => by simp [fin_110, exists_countable_compatible_extension, Finset.mem_coe.mp hi]

theorem finite_coordinate_projection_depends_on (I : Finset prime_measure_index) : DependsOn (fin_110 I) (I : Set prime_measure_index) :=
  fun _ _ h => funext fun n => h n n.2

theorem loc_finite_coordinate_projection (I : Finset prime_measure_index) : Loc (fin_110 I) := ⟨I, finite_coordinate_projection_depends_on I⟩

theorem depends_on_of_observable {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {S : Set prime_measure_index} (h : DependsOn Z S)
    (h' : observable_relation Z' Z) : DependsOn Z' S :=
  fun _ _ e => h' _ _ (h e)

theorem depends_on_pair_union {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {I I' : Finset prime_measure_index}
    (h : DependsOn Z (I : Set prime_measure_index)) (h' : DependsOn Z' (I' : Set prime_measure_index)) :
    DependsOn (exi_114 Z Z') ((I ∪ I' : Finset prime_measure_index) : Set prime_measure_index) :=
  fun _ _ e => Prod.ext (h fun i hi => e i (by simp [hi])) (h' fun i hi => e i (by simp [hi]))

theorem observable_relation_comp_1 (Z : characteristic_locus → Γ) (f : Γ → Δ) : observable_relation (fun ω => f (Z ω)) Z :=
  fun _ _ h => congrArg f h

theorem exists_predicate_of_observable {Z : characteristic_locus → Γ} {A : characteristic_locus → Prop} (h : observable_relation A Z) :
    ∃ P : Γ → Prop, A = fun ω => P (Z ω) :=
  ⟨fun c => ∃ ω, Z ω = c ∧ A ω, funext fun ω => propext
    ⟨fun hA => ⟨ω, rfl, hA⟩, fun ⟨ω', h₁, h₂⟩ => (h ω' ω h₁).mp h₂⟩⟩

theorem reindex_mul (g h : residue_coordinate_space) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex (g * h) Z = prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex h Z) := rfl

theorem reindex_inv_cancel (g : residue_coordinate_space) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex g⁻¹ Z) = Z := by
  rw [← reindex_mul, mul_inv_cancel]; rfl

private theorem subtype_restriction_eq_iff {p : prime_measure_index → Prop} {x y : characteristic_locus} :
    (fun n : {n // p n} => x n) = (fun n : {n // p n} => y n) ↔ ∀ n, p n → x n = y n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

theorem depends_on_reindexed_set {g : residue_coordinate_space} {I : Finset prime_measure_index} (hg : Renaming g.1 I) {Z : characteristic_locus → Γ}
    (h : DependsOn Z (I : Set prime_measure_index)) : DependsOn (prime_power_lift_condition_reindex g Z) (I : Set prime_measure_index) :=
  fun x y hxy => h (subtype_restriction_eq_iff.1 (hg.exi_104.2 x y (subtype_restriction_eq_iff.2 hxy)))

theorem exists_common_number_field_extension {Z : characteristic_locus → Γ} (h : Loc Z) (g : residue_coordinate_space) :
    ∃ I : Finset prime_measure_index, DependsOn Z (I : Set prime_measure_index) ∧ Renaming g.1 I :=
  let ⟨J, blo_104⟩ := h; let ⟨K, hK⟩ := g.2; ⟨J ∪ K, blo_104.mono (by simp), hK.mono (by simp)⟩

theorem exists_common_finite_support_1 {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset prime_measure_index, DependsOn Z (I : Set prime_measure_index) ∧ DependsOn Z' (I : Set prime_measure_index) :=
  let ⟨J, blo_104⟩ := h; let ⟨K, hK⟩ := h'; ⟨J ∪ K, blo_104.mono (by simp), hK.mono (by simp)⟩

theorem measurable_finite_coordinate_projection (I : Finset prime_measure_index) : Measurable (fin_110 I) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem configuration_singleton_measure (I : Finset prime_measure_index) (x : finite_configuration_1 I) :
    (IntegralFieldRealization.map (fin_110 I)).real {x} = 1 / Fintype.card (finite_configuration_1 I) := by
  rw [show IntegralFieldRealization.map (fin_110 I) = Measure.pi fun n : I =>
    (PMF.uniformOfFintype (Fin (SizedAtLeastTwo.size (n : prime_measure_index)))).toMeasure from
      Measure.infinitePi_map_restrict _, measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi]
  simp [PMF.uniformOfFintype_apply, ENNReal.toReal_prod, Fintype.card_pi, Finset.prod_inv_distrib]

theorem measure_comp_equiv {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → Prop) :
    complex_function_condition_2.thi_100 (fun x => p (e x)) = complex_function_condition_2.thi_100 p := by
  classical simp [complex_function_condition_2.thi_100, Fintype.card_congr e, Finset.card_equiv e (t := Finset.univ.filter p)]

theorem frame_weight_nonneg (A : characteristic_locus → Prop) : 0 ≤ thi_100 A := measureReal_nonneg

theorem event_weight_le_one (A : characteristic_locus → Prop) : thi_100 A ≤ 1 := measureReal_le_one

theorem frame_matrix_congr {A B : characteristic_locus → Prop} (h : ∀ ω, A ω ↔ B ω) : thi_100 A = thi_100 B :=
  congrArg thi_100 (funext fun ω => propext (h ω))

theorem probability_eq_one_of_forall {A : characteristic_locus → Prop} (h : ∀ ω, A ω) : thi_100 A = 1 := by simp [thi_100, h]

theorem measure_eq_zero_of_forall_not {A : characteristic_locus → Prop} (h : ∀ ω, ¬ A ω) : thi_100 A = 0 := by simp [thi_100, h]

end FiniteMeasureModels

theorem depends_on_iff_kernel_condition {Z : characteristic_locus → Γ} {I : Finset prime_measure_index} :
    DependsOn Z (I : Set prime_measure_index) ↔ RelationTerm.power_series_evaluation_condition (Setoid.ker Z) I :=
  ⟨fun h _ _ e => h fun i hi => congrFun e ⟨i, hi⟩, fun h _ _ e => h (funext fun n => e n n.2)⟩

theorem Loc.smooth_curve_pair_function {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : observable_relation Z' Z) : Loc Z' :=
  let ⟨I, hI⟩ := h; ⟨I, FiniteMeasureModels.depends_on_of_observable hI h'⟩

theorem Loc.comp {Z : characteristic_locus → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (f ∘ Z) :=
  h.smooth_curve_pair_function (FiniteMeasureModels.observable_relation_comp_1 Z f)

theorem Loc.exi_114 {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : Loc Z') : Loc (exi_114 Z Z') :=
  let ⟨I, hI⟩ := h; let ⟨I', hI'⟩ := h'; ⟨I ∪ I', FiniteMeasureModels.depends_on_pair_union hI hI'⟩

theorem Loc.wei_100 {σ : Type} [Finite σ] {Γ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α} (h : ∀ α, Loc (Z α)) :
    Loc fun ω α => Z α ω := by
  classical
  have := Fintype.ofFinite σ
  choose I hI using h
  exact ⟨Finset.univ.biUnion I, fun x y e => funext fun α => hI α fun i hi =>
    e i (Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, hi⟩)⟩

theorem Loc.finite_range_of_map_mem_finset {Z : characteristic_locus → Γ} (h : Loc Z) : (Set.range Z).Finite :=
  let ⟨I, hI⟩ := h
  (Set.finite_range fun x : FiniteMeasureModels.finite_configuration_1 I => Z (exists_countable_compatible_extension I x)).subset
    (Set.range_subset_iff.2 fun ω => ⟨fin_110 I ω, FiniteMeasureModels.apply_extension_projection hI ω⟩)

theorem ker_reindex_eq_move (g : residue_coordinate_space) (Z : characteristic_locus → Γ) : Setoid.ker (prime_power_lift_condition_reindex g Z) = RelationTerm.move g.1 (Setoid.ker Z) := rfl

theorem ker_finite_coordinate_projection (I : Finset prime_measure_index) : Setoid.ker (fin_110 I) = exists_integral_tuple_of_valuation_bound I := rfl

theorem reindex_eq_self_iff_mem_stabilizer {g : residue_coordinate_space} {Z : characteristic_locus → Γ} : prime_power_lift_condition_reindex g Z = Z ↔ g ∈ trace_span_of_paired_scalars (Setoid.ker Z) :=
  ⟨fun h ω => Setoid.ker_def.2 <| Eq.symm <| by simpa [prime_power_lift_condition_reindex] using congrFun h (g.1 ω),
    fun h => funext fun ω => by simpa [prime_power_lift_condition_reindex] using (Setoid.ker_def.1 (h (g.1.symm ω))).symm⟩

theorem Loc.prime_power_lift_condition_reindex {Z : characteristic_locus → Γ} (h : Loc Z) (g : residue_coordinate_space) : Loc (prime_power_lift_condition_reindex g Z) :=
  (FiniteMeasureModels.exists_common_number_field_extension h g).imp fun _ h => FiniteMeasureModels.depends_on_reindexed_set h.2 h.1

theorem event_weight_eq_finite_weight {A : characteristic_locus → Prop} {I : Finset prime_measure_index} (h : DependsOn A (I : Set prime_measure_index)) :
    thi_100 A = finite_event_weight I A := by
  classical rw [thi_100, finite_event_weight, complex_function_condition_2.thi_100, show {ω | A ω} = fin_110 I ⁻¹' ↑({x | A (exists_countable_compatible_extension I x)} : Finset _)
    by ext ω; simp [FiniteMeasureModels.apply_extension_projection h ω],
    ← map_measureReal_apply (FiniteMeasureModels.measurable_finite_coordinate_projection I) (Set.toFinite _).measurableSet,
    ← sum_measureReal_singleton]
  simp only [FiniteMeasureModels.configuration_singleton_measure, Finset.sum_const, nsmul_eq_mul, mul_one_div]

theorem frame_matrix_reindex_eq (g : residue_coordinate_space) {A : characteristic_locus → Prop} (h : Loc A) : thi_100 (prime_power_lift_condition_reindex g A) = thi_100 A := by
  open FiniteMeasureModels in
  obtain ⟨I, hAI, hg⟩ := exists_common_number_field_extension h g
  let e : finite_configuration_1 I → finite_configuration_1 I := fun x => prime_power_lift_condition_reindex g (fin_110 I) (exists_countable_compatible_extension I x)
  have he : Function.Surjective e := fun y => ⟨fin_110 I ((g : Equiv.Perm characteristic_locus) (exists_countable_compatible_extension I y)), by
    change prime_power_lift_condition_reindex g (fin_110 I) (exists_countable_compatible_extension I (fin_110 I _)) = y
    rw [apply_extension_projection (depends_on_reindexed_set hg (finite_coordinate_projection_depends_on I))]; simp [prime_power_lift_condition_reindex, projection_extension]⟩
  rw [event_weight_eq_finite_weight (depends_on_reindexed_set hg hAI), event_weight_eq_finite_weight hAI, finite_event_weight, finite_event_weight, ← measure_comp_equiv
    (.ofBijective e ⟨Finite.injective_iff_surjective.mpr he, he⟩) fun y => A (exists_countable_compatible_extension I y)]
  exact congrArg _ (funext fun x => (apply_extension_projection hAI _).symm)

namespace FiniteMeasureModels

theorem measurable_set_of_local {A : characteristic_locus → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  convert measurable_finite_coordinate_projection I (Set.toFinite {x | A (exists_countable_compatible_extension I x)}).measurableSet
  exact Set.ext fun ω => by simp [apply_extension_projection hI ω]

theorem realization_order_pos {A : characteristic_locus → Prop} (h : Loc A) {ω : characteristic_locus} (hω : A ω) : 0 < thi_100 A := by
  obtain ⟨I, hI⟩ := h
  rw [event_weight_eq_finite_weight hI, finite_event_weight, complex_function_condition_2.thi_100]
  refine div_pos ?_ (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨fin_110 I ω⟩)
  exact_mod_cast Finset.card_pos.mpr ⟨fin_110 I ω, by simp [apply_extension_projection hI ω, hω]⟩

theorem sum_fiber_measure_eq {Z : characteristic_locus → Γ} {A : characteristic_locus → Prop} (int_109 : Loc Z) (hA : Loc A) {s : Finset Γ}
    (hs : ∀ ω, A ω → Z ω ∈ s) : ∑ c ∈ s, thi_100 (fun ω => Z ω = c ∧ A ω) = thi_100 A := by
  have hU : {ω | A ω} = ⋃ c ∈ s, {ω | Z ω = c ∧ A ω} := Set.ext fun ω => by simpa using hs ω
  simp only [thi_100]
  rw [hU, measureReal_biUnion_finset _ fun c _ =>
    measurable_set_of_local (A := fun ω => Z ω = c ∧ A ω) ((int_109.exi_114 hA).comp fun p => p.1 = c ∧ p.2)]
  exact fun c _ d _ hcd => Set.disjoint_left.mpr fun ω h h' => hcd (h.1.symm.trans h'.1)

open Classical in
theorem frame_predicate_rename {Z : characteristic_locus → Γ} (int_109 : Loc Z) (P : Γ → Prop) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    thi_100 (fun ω => P (Z ω)) = ∑ c ∈ s.filter P, thi_100 fun ω => Z ω = c := by
  rw [← sum_fiber_measure_eq int_109 (A := fun ω => P (Z ω)) (int_109.comp P) (s := s.filter P)
    fun ω h => Finset.mem_filter.mpr ⟨hs ω, h⟩]
  refine Finset.sum_congr rfl fun c hc => frame_matrix_congr fun ω => ?_
  exact ⟨And.left, fun h => ⟨h, h ▸ (Finset.mem_filter.mp hc).2⟩⟩

theorem analytic_interpolation_of_height_bound {Z : characteristic_locus → Γ} (h : Loc Z) : ∃ s : Finset Γ, ∀ ω, Z ω ∈ s :=
  ⟨h.finite_range_of_map_mem_finset.toFinset, fun ω => by simp⟩

theorem sum_fiber_measures_eq_one {Z : characteristic_locus → Γ} (int_109 : Loc Z) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    ∑ c ∈ s, thi_100 (fun ω => Z ω = c) = 1 := by
  simpa [probability_eq_one_of_forall] using
    sum_fiber_measure_eq int_109 (A := fun _ => True) (int_109.comp fun _ => True) fun ω _ => hs ω

theorem uniform_event_pullback_eq [Fintype Γ] {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (P : Γ → Prop) :
    thi_100 (fun ω => P (E ω)) = complex_function_condition_2.thi_100 P := by
  rw [frame_predicate_rename h.1 P fun _ => Finset.mem_univ _]
  simp only [h.2, Finset.sum_const, nsmul_eq_mul, complex_function_condition_2.thi_100, mul_one_div]

theorem independent_intersection_product {A A' : characteristic_locus → Prop} {I I' : Finset prime_measure_index}
    (h : DependsOn A (I : Set prime_measure_index)) (h' : DependsOn A' (I' : Set prime_measure_index)) (hd : Disjoint I I') :
    thi_100 (fun ω => A ω ∧ A' ω) = thi_100 A * thi_100 A' := by
  have hind : ProbabilityTheory.IndepFun (fin_110 I) (fin_110 I') IntegralFieldRealization := by
    have : ProbabilityTheory.iIndepFun (fun n (ω : characteristic_locus) => id (ω n)) IntegralFieldRealization := by
      unfold IntegralFieldRealization; exact ProbabilityTheory.iIndepFun_infinitePi fun _ => measurable_id
    exact this.indepFun_finset I I' hd fun n => measurable_pi_apply n
  have hpre {B : characteristic_locus → Prop} {J : Finset prime_measure_index} (hB : DependsOn B (J : Set prime_measure_index)) :
      {ω | B ω} = fin_110 J ⁻¹' {x | B (exists_countable_compatible_extension J x)} := by
    ext ω; simp [apply_extension_projection hB ω]
  simp only [thi_100, Measure.real, Set.ofPred_and, hpre h, hpre h']
  rw [hind.measure_inter_preimage_eq_mul _ _ (Set.toFinite _).measurableSet
    (Set.toFinite _).measurableSet, ENNReal.toReal_mul]

end FiniteMeasureModels

end Ari_102.PrimeLocalAnalysis
