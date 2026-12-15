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

private def compare_local_sections (J i : ℕ) : Set (ℝ × ℝ) := {q | ⌊q.1 + (i - ⌊J * (q.1 - q.2)⌋) / J⌋ ≠ ⌊q.2 + i / J⌋}

private theorem measurable_set_local_comparison (J i : ℕ) : MeasurableSet (compare_local_sections J i) := by
  have m : Measurable fun q : ℝ × ℝ => (⌊J * (q.1 - q.2)⌋ : ℝ) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp (by fun_prop))
  exact (measurableSet_eq_fun (Int.measurable_floor.comp (by fun_prop))
    (Int.measurable_floor.comp (by fun_prop))).compl

private theorem exists_integer_of_local_comparison {J i : ℕ} (blo_104 : 0 < J) {q : ℝ × ℝ} (h : q ∈ compare_local_sections J i) :
    ∃ k : ℤ, J * q.2 < (J * k - i : ℤ) ∧ ((J * k - i : ℤ) : ℝ) < J * q.2 + 1 := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 blo_104
  have h₁ := Int.floor_le (J * (q.1 - q.2))
  have h₂ := Int.lt_floor_add_one (J * (q.1 - q.2))
  set m := ⌊J * (q.1 - q.2)⌋
  have specialize_coefficients : J * (q.1 + (i - m) / J) = J * q.1 + (i - m) := by field_simp
  have ex : J * (q.2 + i / J) = J * q.2 + i := by field_simp
  have le : q.2 + i / J ≤ q.1 + (i - m) / J := le_of_mul_le_mul_left (by rw [ex, specialize_coefficients]; linarith) hJ'
  have h₃ := mul_lt_mul_of_pos_left (Int.floor_lt.1 (lt_of_le_of_ne (Int.floor_mono le) (Ne.symm h))) hJ'
  have h₄ := mul_le_mul_of_nonneg_left (Int.floor_le (q.1 + (i - m) / J)) hJ'.le
  refine ⟨⌊q.1 + (i - m) / J⌋, ?_, ?_⟩ <;> push_cast <;> linarith

private theorem pairwise_disjoint_sections {J : ℕ} : Pairwise (Function.onFun Disjoint fun i : Fin J => compare_local_sections J i) := by
  refine fun i i' ne => Set.disjoint_left.2 fun q h h' => ne (Fin.ext ?_)
  obtain ⟨k, h₁, h₂⟩ := exists_integer_of_local_comparison i.pos h
  obtain ⟨k', h₃, h₄⟩ := exists_integer_of_local_comparison i.pos h'
  have l₁ : (J * k - i : ℤ) < J * k' - i' + 1 := by exact_mod_cast h₂.trans (add_lt_add_left h₃ 1)
  have l₂ : (J * k' - i' : ℤ) < J * k - i + 1 := by exact_mod_cast h₄.trans (add_lt_add_left h₁ 1)
  have b₁ : ((i : ℕ) : ℤ) < J := by exact_mod_cast i.2
  have b₂ : ((i' : ℕ) : ℤ) < J := by exact_mod_cast i'.2
  have e : k = k' := by
    rcases lt_trichotomy k k' with l | l | l
    · nlinarith [Int.natCast_nonneg i', mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l) (Int.natCast_nonneg J)]
    · exact l
    · nlinarith [Int.natCast_nonneg i, mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l) (Int.natCast_nonneg J)]
  subst e
  omega

private theorem rounded_index_bound_of_not_mem {Q ϱ a b : ℝ} {J R R' : ℕ} (hQ : 1 ≤ Q) (hR : (R : ℝ) = ϱ * Q) (hR' : (R' : ℝ) = 2 * J * R)
    (i : Fin J) (ha : |a| ≤ ϱ - 1) (hb : |b| ≤ ϱ - 1) (h : (Q * a, Q * -b) ∉ compare_local_sections J i) {m : ℤ}
    (hm : m = scaled_integer_part R' (Q * J * (a + b) + 0)) :
    scaled_integer_part R (Q * a + Int.fract ((((i : ℕ) : ℝ) - m) / J)) + ⌊(((i : ℕ) : ℝ) - m) / J⌋ =
      scaled_integer_part R (Q * -b + (i : ℕ) / J) := by
  have blo_104 : (0 : ℝ) < J := Nat.cast_pos.2 i.pos
  have bound : ∀ {x θ : ℝ}, |x| ≤ ϱ - 1 → 0 ≤ θ → θ ≤ 1 → |Q * x + θ| ≤ R := fun {x θ} hx h₀ h₁ => by
    rw [abs_le] at hx ⊢
    constructor <;> nlinarith [hx.1, hx.2]
  have e : Q * J * (a + b) + 0 = J * (Q * a - Q * -b) := by ring
  have hV : |J * (Q * a - Q * -b)| ≤ R' := by
    have h₁ := bound ha le_rfl zero_le_one
    have h₂ := bound (x := -b) (by rwa [abs_neg]) le_rfl zero_le_one
    rw [add_zero] at h₁ h₂
    rw [abs_mul, abs_of_pos blo_104, hR']
    nlinarith [abs_sub (Q * a) (Q * -b)]
  rw [e, scaled_integer_part_eq_floor hV] at hm
  rw [scaled_integer_part_eq_floor (bound ha (Int.fract_nonneg _) (Int.fract_lt_one _).le),
    scaled_integer_part_eq_floor (bound (by rwa [abs_neg]) (by positivity) ((div_le_one blo_104).2 (Nat.cast_le.2 i.2.le))),
    ← Int.floor_add_intCast, add_assoc, Int.fract_add_floor, hm]
  exact not_not.1 h

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] {Λ : ThresholdIndexedPath K} {α α' β β' : M.F}

omit [Infinite K] in
theorem CompatibleFiltrationPairs.orthogonal_sum_compatibility (H : CompatibleFiltrationPairs α α' β β') : Mri_100.compatible_ring_filtrations (α ⊞₂ β) (α' ⊞₂ β') ∧ Mri_100.weighted_witt_matrix_condition (α ⊞₂ β) (α' ⊞₂ β') α ∧
    Mri_100.weighted_witt_matrix_condition (α ⊞₂ β) (α' ⊞₂ β') α' := by
  have k := H.pair_compatible.weighted_matrix_conditions_1 H.sum_eq_zero_1 H.the_104.1 H.the_104.2
  have k₁ := (H.pair_compatible.filtration_split_iff _).1 k.1
  have k₂ := (H.pair_compatible.filtration_split_iff _).1 k.2
  obtain ⟨o, par⟩ := MetricCone.orthogonal_sum_compatibility H.pair_compatible H.sum_eq_zero_1 k₁ k₂
  exact ⟨o, (Mri_100.compatible_ring_filtrations.filtration_split_iff o _).2 (par _ k₁ ((H.sum_eq_zero_1.filtration_split_iff _).1 H.sum_eq_zero_1.weighted_matrix_condition_self)),
    (Mri_100.compatible_ring_filtrations.filtration_split_iff o _).2 (par _ k₂ ((H.sum_eq_zero_1.filtration_split_iff _).1 H.sum_eq_zero_1.weighted_matrix_self))⟩

omit [Infinite K] in
theorem CompatibleFiltrationPairs.compatible_pair_weight_estimate (H : CompatibleFiltrationPairs α α' β β') {κ θ R e} (he : WeightedTransformCompatibility (α ⊞₂ β) (α' ⊞₂ β') κ θ R e) (j τ ϱ) :
    Mri_100.weighted_witt_matrix_condition e.z e.z' (core_of_compatible_pair p H.sum_eq_zero_1 j τ ϱ).z ∧ Mri_100.weighted_witt_matrix_condition e.z e.z' (core_of_compatible_pair p H.sum_eq_zero_1 j τ ϱ).z' :=
  (weighted_compatibility_of_core p H.sum_eq_zero_1 j τ ϱ).weighted_matrix_condition_both e.adj_100 (he.the_104 H.orthogonal_sum_compatibility.2.1) (he.the_104 H.orthogonal_sum_compatibility.2.2)

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : Mri_100.Flat (M.Sub Unit) ν} {a b : Ω → ℝ}

private def differential_elimination_bound (a b : Ω → ℝ) (ϱ : ℕ) : Set Ω := {ω | (ϱ : ℝ) - 1 < |a ω|} ∪ {ω | (ϱ : ℝ) - 1 < |b ω|}

private theorem measurable_set_differential_bound (ha : Measurable a) (hb : Measurable b) (ϱ : ℕ) : MeasurableSet (differential_elimination_bound a b ϱ) :=
  (measurableSet_lt measurable_const (by fun_prop)).union (measurableSet_lt measurable_const (by fun_prop))

private theorem measure_tail_tendsto_zero (ha : Measurable a) (hb : Measurable b) :
    Tendsto (fun ϱ => ν.real (differential_elimination_bound a b ϱ)) atTop (𝓝 0) := by
  have anti : Antitone (differential_elimination_bound a b) := fun m n h =>
    have le : (m : ℝ) - 1 ≤ n - 1 := sub_le_sub_right (Nat.cast_le.2 h) 1
    union_subset_union (fun _ hω => le.trans_lt hω) fun _ hω => le.trans_lt hω
  have lim := tendsto_measure_iInter_atTop (μ := ν) (fun ϱ => (measurable_set_differential_bound ha hb ϱ).nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  have empty : ⋂ ϱ, differential_elimination_bound a b ϱ = ∅ := eq_empty_of_forall_notMem fun ω hω => by
    obtain ⟨n, hn⟩ := exists_nat_ge (|a ω| + |b ω| + 1)
    rcases mem_iInter.1 hω n with h | h <;> linarith [mem_ofPred_eq ▸ h, abs_nonneg (a ω), abs_nonneg (b ω)]
  rw [empty, measure_empty] at lim
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim

private theorem compatible_pair_rep_comparison (H : CompatibleFiltrationPairs α α' β β') (hβ : Mri_100.compatible_ring_filtrations β' β) (ha : Φ.Rep a α)
    (ha' : Φ.Rep (fun ω => -a ω) α') (hb : Φ.Rep b β) (hb' : Φ.Rep (fun ω => -b ω) β') (ξ : TranscendentalParameter Λ M)
    (hξ : ∀ t, Mri_100.weighted_witt_matrix_condition (α ⊞₂ β) (α' ⊞₂ β') (ξ.exi_113 t)) (s : OnePoint K) {J : ℕ} (ϱ j : ℕ) (i : Fin J)
    {e c : weighted_atlas_transform.CoreHypotheses M} (he : WeightedTransformCompatibility (α ⊞₂ β) (α' ⊞₂ β') ((p : ℝ≥0) ^ j * J) 0 (2 * J * (ϱ * p ^ j)) e)
    (hc : CutoffFiltrationCompatibility e c fun m => core_of_compatible_pair p H.sum_eq_zero_1 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (t : ℝ) :
    Con_101.is_term_conditional_prod ((ξ.matrix_action_value j s c).step t) ((ξ.matrix_action_value j s (core_of_compatible_pair p hβ j ((i : ℕ) / J) ϱ)).step t) ≤
      4 * ν.real (differential_elimination_bound a b ϱ ∪ (fun ω => ((p : ℝ) ^ j * a ω, (p : ℝ) ^ j * -b ω)) ⁻¹' compare_local_sections J i) := by
  have map_tensor_action_1 := Φ.mea_102 ha
  have combine_algebra_blocks := Φ.mea_102 hb
  let k : ℤ → ℤ := fun m => if m ∈ mem_adjoin_iff_exists_preimage e then ⌊(((i : ℕ) : ℝ) - m) / J⌋ else 0
  obtain ⟨c', hc'⟩ := exists_compatible_cutoff (R := ϱ * p ^ j + (mem_adjoin_iff_exists_preimage e).sup fun m => (k m).natAbs) e
    (fun m => shift_core_hypotheses (core_of_compatible_pair p H.sum_eq_zero_1 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (k m))
    (fun m => add_le_add (weighted_compatibility_of_core p H.sum_eq_zero_1 j _ ϱ).range.le (by
      by_cases hm : m ∈ mem_adjoin_iff_exists_preimage e
      · exact Finset.le_sup (f := fun m => (k m).natAbs) hm
      · simp [k, hm]))
    fun m => cutoff_matrix_conditions (H.compatible_pair_weight_estimate he j _ ϱ) _
  rw [← cutoff_filtration_comparison j s hc hc' ξ (fun t => he.the_104 (hξ t)) fun m => H.compatible_pair_weight_estimate he j _ ϱ]
  have field_tower_polynomial_criterion := he.field_tower_polynomial_criterion (Φ.add ha hb) (by simpa only [neg_add] using Φ.add ha' hb')
  have mem : ∀ x, scaled_integer_part (2 * J * (ϱ * p ^ j)) x ∈ mem_adjoin_iff_exists_preimage e := fun x => by
    rw [mem_adjoin_iff_exists_preimage, he.range]
    exact scaled_integer_part_mem_interval _ x
  refine (hc'.field_tower_polynomial_criterion field_tower_polynomial_criterion (fun ω => mem _) fun m => ((weighted_compatibility_of_core p H.sum_eq_zero_1 j _ ϱ).field_tower_polynomial_criterion ha ha').shift (k m)).matrix_action_indicator_estimate
    ((weighted_compatibility_of_core p hβ j _ ϱ).field_tower_polynomial_criterion hb' (by simpa only [neg_neg] using hb))
    ((measurable_set_differential_bound map_tensor_action_1 combine_algebra_blocks ϱ).union ((measurable_set_local_comparison J i).preimage (by fun_prop))) (fun ω hω => ?_) ξ j s t
  simp only [differential_elimination_bound, mem_union, mem_ofPred_eq, not_or, not_lt, mem_preimage] at hω
  simp only [k, mem, ite_true]
  push_cast
  exact rounded_index_bound_of_not_mem (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos)) (by push_cast; rfl) (by push_cast; rfl) i
    hω.1.1 hω.1.2 hω.2 rfl
end Flat

private theorem sqrt_four_mul_le_div_add {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) : √(4 * x) ≤ x / τ + τ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have : x = x / τ * τ := by field_simp
  nlinarith [sq_nonneg (x / τ - τ)]

theorem exists_projective_approximation_threshold (hM : M.paired_integrals_eq_diagonal = 1) (H : CompatibleFiltrationPairs α α' β β') (hβ : Mri_100.compatible_ring_filtrations β' β) (ξ : TranscendentalParameter Λ M)
    (hξ : ∀ t, Mri_100.weighted_witt_matrix_condition (α ⊞₂ β) (α' ⊞₂ β') (ξ.exi_113 t)) (s : OnePoint K) {ε : ℝ} (hε : 0 < ε) :
    ∃ h_loc_3802 J : ℕ, 0 < J ∧ ∀ ϱ ≥ h_loc_3802, ∀ j, ∃ (e : weighted_atlas_transform.CoreHypotheses M) (c : Fin J → weighted_atlas_transform.CoreHypotheses M) (κ : ℝ≥0) (R : ℕ), κ ≠ 0 ∧
      WeightedTransformCompatibility (α ⊞₂ β) (α' ⊞₂ β') κ 0 R e ∧
      (∀ i, CutoffFiltrationCompatibility e (c i) fun m => core_of_compatible_pair p H.sum_eq_zero_1 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.matrix_action_value j s (c i)) (ξ.matrix_action_value j s (core_of_compatible_pair p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  have swap := H.pair_compatible.weighted_matrix_conditions_1 H.sum_eq_zero_1 H.the_104.1 H.the_104.2
  have comm : Mri_100.Pai_100 (fun i : Bool => cond i α β) fun i => cond i α' β' :=
    ⟨fun i => by cases i; exacts [H.pair_compatible, H.sum_eq_zero_1], fun i j => by
      cases i <;> cases j
      exacts [⟨H.pair_compatible.weighted_matrix_condition_self, H.pair_compatible.weighted_matrix_self⟩, swap, H.the_104, ⟨H.sum_eq_zero_1.weighted_matrix_condition_self, H.sum_eq_zero_1.weighted_matrix_self⟩]⟩
  obtain ⟨Ω, _, ν, _, Φ, f, rep⟩ := comm.exists_flat_representatives
  obtain ⟨ha, ha'⟩ : Φ.Rep (f true) α ∧ Φ.Rep (fun ω => -f true ω) α' := rep true
  obtain ⟨hb, hb'⟩ : Φ.Rep (f false) β ∧ Φ.Rep (fun ω => -f false ω) β' := rep false
  obtain ⟨A, hA⟩ := ((Mri_100.tendsto_dist_approx_zero ξ).eventually_le_const (show 0 < ε / 4 by positivity)).exists
  obtain ⟨τ, hτ, h_loc_20386⟩ : ∃ τ : ℝ, 0 < τ ∧ A * τ ≤ ε / 12 := by
    refine ⟨ε / 12 / (A + 1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨J, blo_104⟩ := exists_nat_ge (1 / τ ^ 2)
  have hJ₀ : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) blo_104
  obtain ⟨h_loc_3802, h_arg_14460⟩ := eventually_atTop.1
    ((measure_tail_tendsto_zero (ν := ν) (Φ.mea_102 ha) (Φ.mea_102 hb)).eventually_le_const (show 0 < τ ^ 2 by positivity))
  refine ⟨h_loc_3802, J, Nat.cast_pos.1 hJ₀, fun ϱ h_loc_1054 j => ?_⟩
  have hκ : (p : ℝ≥0) ^ j * J ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (by exact_mod_cast hJ₀.ne')
  obtain ⟨e, he⟩ := exists_compatible_weighted_transform H.orthogonal_sum_compatibility.1 hκ 0 (2 * J * (ϱ * p ^ j))
  choose c hc using fun i : Fin J => exists_compatible_cutoff e
    (fun m => core_of_compatible_pair p H.sum_eq_zero_1 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (fun m => (weighted_compatibility_of_core p H.sum_eq_zero_1 j _ ϱ).range.le)
    fun m => H.compatible_pair_weight_estimate he j _ ϱ
  refine ⟨e, c, _, _, hκ, he, hc, ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin J → Set Ω, ∀ i,
    B i = (fun ω => ((p : ℝ) ^ j * f true ω, (p : ℝ) ^ j * -f false ω)) ⁻¹' compare_local_sections J i := ⟨_, fun _ => rfl⟩
  have sum : ∑ i, ν.real (B i) ≤ 1 := by
    have map_tensor_action_1 := Φ.mea_102 ha
    have combine_algebra_blocks := Φ.mea_102 hb
    have := sum_measureReal_le_measureReal_univ (μ := ν) (s := Finset.univ) (t := B)
      (fun i _ => hB i ▸ (measurable_set_local_comparison J i).preimage (by fun_prop))
      fun i _ i' _ ne => by simpa only [Function.onFun, hB] using (pairwise_disjoint_sections ne).preimage _
    rwa [Φ.flat_measure_univ, show paired_integrals_eq_diagonal (M.Sub Unit) = 1 from hM] at this
  have term : ∀ i, dist (ξ.matrix_action_value j s (c i)) (ξ.matrix_action_value j s (core_of_compatible_pair p hβ j ((i : ℕ) / J) ϱ)) ≤
      ε / 2 + 2 * A * (2 * τ + ν.real (B i) / τ) := fun i => by
    have h₁ := Mri_100.dist_le_truncation_errors (compatible_pair_rep_comparison H hβ ha ha' hb hb' ξ hξ s ϱ j i he (hc i)) A
    rw [Mri_100.distance_to_transform_independent_of_base (ξ.theta_level_matrix_action j s _), Mri_100.distance_to_transform_independent_of_base (ξ.theta_level_matrix_action j s _), ← hB] at h₁
    have h₂ : ν.real (differential_elimination_bound (f true) (f false) ϱ ∪ B i) / τ ≤ (τ ^ 2 + ν.real (B i)) / τ := by
      gcongr
      exact (measureReal_union_le _ _).trans (add_le_add_left (h_arg_14460 ϱ h_loc_1054) _)
    rw [add_div, sq, mul_div_cancel_right₀ _ hτ.ne'] at h₂
    have h₃ := sqrt_four_mul_le_div_add (measureReal_nonneg (μ := ν) (s := differential_elimination_bound (f true) (f false) ϱ ∪ B i)) hτ
    have h₄ := mul_le_mul_of_nonneg_left (h₃.trans (add_le_add_left h₂ τ)) (show (0 : ℝ) ≤ 2 * A by positivity)
    rw [NNReal.coe_natCast] at h₁
    linarith
  refine (Finset.sum_le_sum fun i _ => term i).trans ?_
  have h₅ : (∑ i, ν.real (B i)) / τ ≤ J * τ := by
    rw [div_le_iff₀ hτ]
    rw [div_le_iff₀ (by positivity)] at blo_104
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h₅ (show (0 : ℝ) ≤ 2 * A by positivity), mul_le_mul_of_nonneg_left h_loc_20386 hJ₀.le]

end Ari_102.PrimeLocalAnalysis
