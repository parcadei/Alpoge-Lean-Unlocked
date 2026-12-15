module

public import P.FiltrationPairAgreement_M79976
public import P.SignedLevelSetRealization_M62258

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
open weighted_atlas_transform
open Set
private def compare_local_sections (J i : ℕ) : Set (ℝ × ℝ) :=
  {q | ⌊q.1 + (i - ⌊J * (q.1 - q.2)⌋) / J⌋ ≠ ⌊q.2 + i / J⌋}
private theorem measurable_set_local_comparison (J i : ℕ) : MeasurableSet (compare_local_sections J i) := by
  have fl : Measurable fun q : ℝ × ℝ => ((⌊(J : ℝ) * (q.1 - q.2)⌋ : ℤ) : ℝ) :=
    (measurable_of_countable _).comp (Int.measurable_floor.comp (by fun_prop))
  exact (measurableSet_eq_fun (Int.measurable_floor.comp (by fun_prop))
    (Int.measurable_floor.comp (by fun_prop))).compl
private theorem exists_integer_of_local_comparison {J i : ℕ} (blo_104 : 0 < J) {q : ℝ × ℝ} (h : q ∈ compare_local_sections J i) :
    ∃ k : ℤ, J * q.2 < (J * k - i : ℤ) ∧ ((J * k - i : ℤ) : ℝ) < J * q.2 + 1 := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 blo_104
  set d := (J : ℝ) * (q.1 - q.2)
  have field_tower_derivation_property_of_uniformity : q.1 + (i - ⌊d⌋) / J - (q.2 + i / J) = (d - ⌊d⌋) / J := by
    simp only [d]; field_simp; ring
  have g₀ : 0 ≤ (d - ⌊d⌋) / J := div_nonneg (sub_nonneg.2 (Int.floor_le d)) hJ'.le
  have g₁ : (d - ⌊d⌋) / J < 1 / J :=
    div_lt_div_of_pos_right (by linarith [Int.lt_floor_add_one d]) hJ'
  set k := ⌊q.1 + (i - ⌊d⌋) / J⌋
  have up : ⌊q.2 + i / J⌋ < k :=
    lt_of_le_of_ne (Int.floor_mono (by linarith)) (Ne.symm h)
  have lo : q.2 + i / J < k := Int.floor_lt.1 up
  have hi : (k : ℝ) < q.2 + i / J + 1 / J := by linarith [Int.floor_le (q.1 + (i - ⌊d⌋) / J)]
  have e₁ : (J : ℝ) * (i / J) = i := mul_div_cancel₀ _ hJ'.ne'
  have e₂ : (J : ℝ) * (1 / J) = 1 := mul_one_div_cancel hJ'.ne'
  refine ⟨k, ?_, ?_⟩ <;> push_cast <;>
    nlinarith [mul_lt_mul_of_pos_left lo hJ', mul_lt_mul_of_pos_left hi hJ']
private theorem pairwise_disjoint_sections {J : ℕ} :
    Pairwise (Function.onFun Disjoint fun i : Fin J => compare_local_sections J i) := by
  intro i i' ne
  refine Set.disjoint_left.2 fun q h h' => ne ?_
  obtain ⟨k, hk, hk'⟩ := exists_integer_of_local_comparison i.pos h
  obtain ⟨l, hl, hl'⟩ := exists_integer_of_local_comparison i.pos h'
  push_cast at hk hk' hl hl'
  have a := Int.cast_lt.1 (show ((J * k - i : ℤ) : ℝ) < ((J * l - i' + 1 : ℤ) : ℝ) by
    push_cast; linarith)
  have b := Int.cast_lt.1 (show ((J * l - i' : ℤ) : ℝ) < ((J * k - i + 1 : ℤ) : ℝ) by
    push_cast; linarith)
  have hi := And.intro i.2 i'.2
  rcases lt_trichotomy k l with kl | rfl | transcendence_basis_specialization_step
  · nlinarith
  · exact Fin.ext (by omega)
  · nlinarith
private theorem rounded_index_bound_of_not_mem {Q ϱ a b : ℝ} {J R R' : ℕ} (hQ : 1 ≤ Q) (hR : (R : ℝ) = ϱ * Q)
    (hR' : (R' : ℝ) = 2 * J * R) (i : Fin J) (ha : |a| ≤ ϱ - 1) (hb : |b| ≤ ϱ - 1)
    (h : (Q * a, Q * -b) ∉ compare_local_sections J i) {m : ℤ} (hm : m = scaled_integer_part R' (Q * J * (a + b) + 0)) :
    scaled_integer_part R (Q * a + Int.fract ((((i : ℕ) : ℝ) - m) / J)) + ⌊(((i : ℕ) : ℝ) - m) / J⌋ =
      scaled_integer_part R (Q * -b + (i : ℕ) / J) := by
  have blo_104 : (0 : ℝ) < J := Nat.cast_pos.2 i.pos
  obtain ⟨a₁, a₂⟩ := abs_le.1 ha
  obtain ⟨b₁, b₂⟩ := abs_le.1 hb
  have h_monic_37 : (0 : ℝ) ≤ Q := by linarith
  have pa := And.intro (mul_nonneg h_monic_37 (sub_nonneg.2 a₂)) (mul_nonneg h_monic_37 (sub_nonneg.2 a₁))
  have pb := And.intro (mul_nonneg h_monic_37 (sub_nonneg.2 b₂)) (mul_nonneg h_monic_37 (sub_nonneg.2 b₁))
  have hm' : m = ⌊Q * J * (a + b)⌋ := by
    rw [hm, add_zero, scaled_integer_part_eq_floor]; rw [hR', hR, abs_le]
    constructor <;> nlinarith [mul_nonneg pa.1 blo_104.le, mul_nonneg pb.1 blo_104.le,
      mul_nonneg pa.2 blo_104.le, mul_nonneg pb.2 blo_104.le]
  set y := (((i : ℕ) : ℝ) - m) / J
  have y₀ := And.intro (Int.fract_nonneg y) (Int.fract_lt_one y)
  have i₀ := And.intro (by positivity : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / J)
    ((div_lt_one blo_104).2 (by exact_mod_cast i.2) : ((i : ℕ) : ℝ) / J < 1)
  rw [scaled_integer_part_eq_floor (abs_le.2 ⟨by nlinarith [pa.2, y₀.1], by nlinarith [pa.1, y₀.2]⟩),
    scaled_integer_part_eq_floor (abs_le.2 ⟨by nlinarith [pb.1, i₀.1], by nlinarith [pb.2, i₀.2]⟩),
    ← Int.floor_add_intCast, add_assoc, Int.fract_add_floor]
  simp only [compare_local_sections, mem_ofPred_eq, not_not] at h
  rwa [show (J : ℝ) * (Q * a - Q * -b) = Q * J * (a + b) by ring, ← hm'] at h
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] {Λ : ThresholdIndexedPath K}
  {α α' β β' : M.F}
omit [Infinite K] in
theorem CompatibleFiltrationPairs.orthogonal_sum_compatibility (H : CompatibleFiltrationPairs α α' β β') : Mri_100.compatible_ring_filtrations (α ⊞₂ β) (α' ⊞₂ β') ∧
    Mri_100.weighted_witt_matrix_condition (α ⊞₂ β) (α' ⊞₂ β') α ∧ Mri_100.weighted_witt_matrix_condition (α ⊞₂ β) (α' ⊞₂ β') α' := by
  obtain ⟨h_loc_18274, h_arg_2537⟩ := H.pair_compatible.weighted_matrix_conditions_1 H.sum_eq_zero_1 H.the_104.1 H.the_104.2
  have par := fun z hz => (H.pair_compatible.filtration_split_iff z).1 hz
  obtain ⟨o, sum⟩ := MetricCone.orthogonal_sum_compatibility H.pair_compatible H.sum_eq_zero_1 (par _ h_loc_18274) (par _ h_arg_2537)
  refine ⟨o, (Mri_100.compatible_ring_filtrations.filtration_split_iff o _).2 (sum _ (par _ h_loc_18274) ?_),
    (Mri_100.compatible_ring_filtrations.filtration_split_iff o _).2 (sum _ (par _ h_arg_2537) ?_)⟩
  exacts [(H.sum_eq_zero_1.filtration_split_iff _).1 H.sum_eq_zero_1.weighted_matrix_condition_self, (H.sum_eq_zero_1.filtration_split_iff _).1 H.sum_eq_zero_1.weighted_matrix_self]
omit [Infinite K] in
theorem CompatibleFiltrationPairs.compatible_pair_weight_estimate (H : CompatibleFiltrationPairs α α' β β') {κ θ R e}
    (he : WeightedTransformCompatibility (α ⊞₂ β) (α' ⊞₂ β') κ θ R e) (j τ ϱ) :
    Mri_100.weighted_witt_matrix_condition e.z e.z' (core_of_compatible_pair p H.sum_eq_zero_1 j τ ϱ).z ∧ Mri_100.weighted_witt_matrix_condition e.z e.z' (core_of_compatible_pair p H.sum_eq_zero_1 j τ ϱ).z' := by
  obtain ⟨o, k, k'⟩ := H.orthogonal_sum_compatibility
  obtain ⟨c, c'⟩ := (weighted_compatibility_of_core p H.sum_eq_zero_1 j τ ϱ).weighted_matrix_condition_both o k k'
  exact ⟨he.the_104 c, he.the_104 c'⟩
section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : Mri_100.Flat (M.Sub Unit) ν} {a b : Ω → ℝ}
private def differential_elimination_bound (a b : Ω → ℝ) (ϱ : ℕ) : Set Ω :=
  {ω | (ϱ : ℝ) - 1 < |a ω|} ∪ {ω | (ϱ : ℝ) - 1 < |b ω|}
private theorem measurable_set_differential_bound (ha : Measurable a) (hb : Measurable b) (ϱ : ℕ) :
    MeasurableSet (differential_elimination_bound a b ϱ) :=
  (measurableSet_lt measurable_const ha.abs).union (measurableSet_lt measurable_const hb.abs)
private theorem measure_tail_tendsto_zero (ha : Measurable a) (hb : Measurable b) :
    Tendsto (fun ϱ => ν.real (differential_elimination_bound a b ϱ)) atTop (𝓝 0) := by
  have anti : Antitone (differential_elimination_bound a b) := fun m n hmn ω hω => by
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    simp only [differential_elimination_bound, mem_union, mem_ofPred_eq] at hω ⊢
    exact hω.imp (by intro; linarith) (by intro; linarith)
  have empty : ⋂ ϱ, differential_elimination_bound a b ϱ = ∅ := eq_empty_of_forall_notMem fun ω hω => by
    obtain ⟨n, hn⟩ := exists_nat_gt (|a ω| + |b ω| + 1)
    have := mem_iInter.1 hω n
    simp only [differential_elimination_bound, mem_union, mem_ofPred_eq] at this
    rcases this with h | h <;> linarith [abs_nonneg (a ω), abs_nonneg (b ω)]
  have lim := tendsto_measure_iInter_atTop (μ := ν)
    (fun n => (measurable_set_differential_bound ha hb n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
  rw [empty, measure_empty] at lim
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
  rwa [ENNReal.toReal_zero] at this
private theorem compatible_pair_rep_comparison (H : CompatibleFiltrationPairs α α' β β') (hβ : Mri_100.compatible_ring_filtrations β' β) (ha : Φ.Rep a α)
    (ha' : Φ.Rep (fun ω => -a ω) α') (hb : Φ.Rep b β) (hb' : Φ.Rep (fun ω => -b ω) β')
    (ξ : TranscendentalParameter Λ M) (hξ : ∀ t, Mri_100.weighted_witt_matrix_condition (α ⊞₂ β) (α' ⊞₂ β') (ξ.exi_113 t)) (s : OnePoint K) {J : ℕ}
    (ϱ j : ℕ) (i : Fin J) {e c : weighted_atlas_transform.CoreHypotheses M}
    (he : WeightedTransformCompatibility (α ⊞₂ β) (α' ⊞₂ β') ((p : ℝ≥0) ^ j * J) 0 (2 * J * (ϱ * p ^ j)) e)
    (hc : CutoffFiltrationCompatibility e c fun m => core_of_compatible_pair p H.sum_eq_zero_1 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (t : ℝ) :
    Con_101.is_term_conditional_prod ((ξ.matrix_action_value j s c).step t) ((ξ.matrix_action_value j s (core_of_compatible_pair p hβ j ((i : ℕ) / J) ϱ)).step t) ≤
      4 * ν.real (differential_elimination_bound a b ϱ ∪
        (fun ω => ((p : ℝ) ^ j * a ω, (p : ℝ) ^ j * -b ω)) ⁻¹' compare_local_sections J i) := by
  set cs := fun m : ℤ => core_of_compatible_pair p H.sum_eq_zero_1 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ
  set k : ℤ → ℤ := fun m => if m ∈ mem_adjoin_iff_exists_preimage e then ⌊(((i : ℕ) : ℝ) - m) / J⌋ else 0
  have h_le_427 : ∀ m, (k m).natAbs ≤ (mem_adjoin_iff_exists_preimage e).sup fun m => (k m).natAbs := fun m => by
    by_cases hm : m ∈ mem_adjoin_iff_exists_preimage e
    exacts [Finset.le_sup (f := fun m => (k m).natAbs) hm, by simp [k, hm]]
  have dot_product_ad_eq := fun m : ℤ => H.compatible_pair_weight_estimate (p := p) he j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ
  obtain ⟨c', hc'⟩ := exists_compatible_cutoff e (fun m => shift_core_hypotheses (cs m) (k m))
    (fun m => add_le_add (weighted_compatibility_of_core p H.sum_eq_zero_1 j _ ϱ).range.le (h_le_427 m))
    fun m => cutoff_matrix_conditions (dot_product_ad_eq m) _
  rw [← cutoff_filtration_comparison j s hc hc' ξ (fun t => he.the_104 (hξ t)) dot_product_ad_eq]
  have h_loc_8718 : ∀ x, scaled_integer_part (2 * J * (ϱ * p ^ j)) x ∈ mem_adjoin_iff_exists_preimage e := fun x => by
    rw [mem_adjoin_iff_exists_preimage, he.range]; exact scaled_integer_part_mem_interval _ x
  have lv := hc'.field_tower_polynomial_criterion (he.field_tower_polynomial_criterion (Φ.add ha hb) (by simpa only [neg_add] using Φ.add ha' hb'))
    (fun ω => h_loc_8718 _) fun m => ((weighted_compatibility_of_core p H.sum_eq_zero_1 j _ ϱ).field_tower_polynomial_criterion ha ha').shift (k m)
  have polynomial_model_element := (weighted_compatibility_of_core p hβ j ((i : ℕ) / J) ϱ).field_tower_polynomial_criterion hb' (by simpa only [neg_neg] using hb)
  refine lv.matrix_action_indicator_estimate polynomial_model_element ((measurable_set_differential_bound (Φ.mea_102 ha) (Φ.mea_102 hb) ϱ).union
    ((measurable_set_local_comparison J i).preimage (by have := Φ.mea_102 ha; have := Φ.mea_102 hb; fun_prop)))
    (fun ω hω => ?_) ξ j s t
  simp only [differential_elimination_bound, mem_union, mem_ofPred_eq, not_or, not_lt, mem_preimage] at hω
  simp only [k, h_loc_8718, ite_true]; push_cast
  exact rounded_index_bound_of_not_mem (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos)) (by push_cast; ring)
    (by push_cast; ring) i hω.1.1 hω.1.2 hω.2 rfl
end Flat
private theorem sqrt_four_mul_le_div_add {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) : √(4 * x) ≤ x / τ + τ := by
  have e : x / τ * τ = x := div_mul_cancel₀ x hτ.ne'
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (x / τ - τ)]⟩
theorem exists_projective_approximation_threshold (hM : M.paired_integrals_eq_diagonal = 1) (H : CompatibleFiltrationPairs α α' β β') (hβ : Mri_100.compatible_ring_filtrations β' β)
    (ξ : TranscendentalParameter Λ M) (hξ : ∀ t, Mri_100.weighted_witt_matrix_condition (α ⊞₂ β) (α' ⊞₂ β') (ξ.exi_113 t)) (s : OnePoint K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ h_loc_3802 J : ℕ, 0 < J ∧ ∀ ϱ ≥ h_loc_3802, ∀ j, ∃ (e : weighted_atlas_transform.CoreHypotheses M) (c : Fin J → weighted_atlas_transform.CoreHypotheses M) (κ : ℝ≥0)
      (R : ℕ), κ ≠ 0 ∧ WeightedTransformCompatibility (α ⊞₂ β) (α' ⊞₂ β') κ 0 R e ∧
      (∀ i, CutoffFiltrationCompatibility e (c i) fun m => core_of_compatible_pair p H.sum_eq_zero_1 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.matrix_action_value j s (c i)) (ξ.matrix_action_value j s (core_of_compatible_pair p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  have comm : Mri_100.Pai_100 (fun i : Bool => cond i α β) fun i => cond i α' β' := by
    refine ⟨fun i => by cases i; exacts [H.pair_compatible, H.sum_eq_zero_1], fun i i' => ?_⟩
    cases i <;> cases i'
    exacts [⟨H.pair_compatible.weighted_matrix_condition_self, H.pair_compatible.weighted_matrix_self⟩,
      H.pair_compatible.weighted_matrix_conditions_1 H.sum_eq_zero_1 H.the_104.1 H.the_104.2, H.the_104,
      ⟨H.sum_eq_zero_1.weighted_matrix_condition_self, H.sum_eq_zero_1.weighted_matrix_self⟩]
  obtain ⟨Ω, _, ν, _, Φ, f, rep⟩ := comm.exists_flat_representatives
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩ := And.intro (rep true) (rep false)
  obtain ⟨A, hA⟩ := ((Mri_100.tendsto_dist_approx_zero ξ).eventually_le_const
    (by positivity : 0 < ε / 4)).exists
  set τ := ε / 12 / (A + 1)
  have hτ : 0 < τ := by positivity
  have h_loc_20386 : A * τ ≤ ε / 12 := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨J, blo_104⟩ := exists_nat_ge (1 / τ ^ 2)
  have hJ₀ : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) blo_104
  obtain ⟨h_loc_3802, h_arg_14460⟩ := eventually_atTop.1 ((measure_tail_tendsto_zero (ν := ν) (Φ.mea_102 ha)
    (Φ.mea_102 hb)).eventually_le_const (by positivity : 0 < τ ^ 2))
  refine ⟨h_loc_3802, J, Nat.cast_pos.1 hJ₀, fun ϱ h_loc_1054 j => ?_⟩
  have hκ : (p : ℝ≥0) ^ j * J ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (by exact_mod_cast hJ₀.ne')
  obtain ⟨e, he⟩ := exists_compatible_weighted_transform H.orthogonal_sum_compatibility.1 hκ 0 (2 * J * (ϱ * p ^ j))
  choose c hc using fun i : Fin J => exists_compatible_cutoff e
    (fun m => core_of_compatible_pair p H.sum_eq_zero_1 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ)
    (fun m => (weighted_compatibility_of_core p H.sum_eq_zero_1 j _ ϱ).range.le) fun m => H.compatible_pair_weight_estimate he j _ ϱ
  refine ⟨e, c, _, _, hκ, he, hc, ?_⟩
  set B := fun i : Fin J => (fun ω => ((p : ℝ) ^ j * f true ω, (p : ℝ) ^ j * -f false ω)) ⁻¹'
    compare_local_sections J i
  have mul_pair_indexed_matrix_apply : ∀ i, MeasurableSet (B i) := fun i =>
    (measurable_set_local_comparison J i).preimage (by have := Φ.mea_102 ha; have := Φ.mea_102 hb; fun_prop)
  have total : ∑ i, ν.real (B i) ≤ 1 := by
    have := sum_measureReal_le_measureReal_univ (μ := ν) (s := Finset.univ) (t := B)
      (fun i _ => mul_pair_indexed_matrix_apply i) fun i _ i' _ ne => (pairwise_disjoint_sections ne).preimage _
    rwa [Φ.flat_measure_univ, show paired_integrals_eq_diagonal (M.Sub Unit) = 1 from hM] at this
  have theta_addition_condition_of_plane_curve : ∀ i, dist (ξ.matrix_action_value j s (c i)) (ξ.matrix_action_value j s (core_of_compatible_pair p hβ j ((i : ℕ) / J) ϱ)) ≤
      ε / 2 + 2 * A * (2 * τ + ν.real (B i) / τ) := fun i => by
    have d := Mri_100.dist_le_truncation_errors (compatible_pair_rep_comparison H hβ ha ha' hb hb' ξ hξ s ϱ j i he (hc i)) A
    rw [Mri_100.distance_to_transform_independent_of_base (ξ.theta_level_matrix_action j s _), Mri_100.distance_to_transform_independent_of_base (ξ.theta_level_matrix_action j s _),
      NNReal.coe_natCast] at d
    have sh : ν.real (differential_elimination_bound (f true) (f false) ϱ ∪ B i) ≤ τ ^ 2 + ν.real (B i) :=
      (measureReal_union_le _ _).trans (add_le_add_left (h_arg_14460 ϱ h_loc_1054) _)
    have r := (sqrt_four_mul_le_div_add measureReal_nonneg hτ).trans (add_le_add_left (div_le_div_of_nonneg_right
      sh hτ.le) τ)
    rw [add_div, sq, mul_div_cancel_right₀ _ hτ.ne'] at r
    nlinarith [mul_le_mul_of_nonneg_left r (by positivity : (0 : ℝ) ≤ 2 * A)]
  refine (Finset.sum_le_sum fun i _ => theta_addition_condition_of_plane_curve i).trans ?_
  have hB : (∑ i, ν.real (B i)) / τ ≤ J * τ := by
    rw [div_le_iff₀ hτ]; rw [div_le_iff₀ (by positivity)] at blo_104; nlinarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 2 * A),
    mul_le_mul_of_nonneg_left h_loc_20386 hJ₀.le]
end Ari_102.PrimeLocalAnalysis
