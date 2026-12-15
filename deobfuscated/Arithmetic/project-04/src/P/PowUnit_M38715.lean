module

public import P.Closed_M52314
import P.LeOfCofiniteError_M72382

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

namespace Closed_1
variable {T : Closed_1} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem origin_mem_unit_cone_1 : T.o.pow ι ∈ T.C ι := T.matrix_card_le ι (T.mem_valuation_subring_of_is_integral_2 ι)
theorem le_of_forall_le_sup (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℕ, S ≤ T.exists_group_factorization φ S') : S ≤ S' :=
  FiniteMatrixBounds_1.le_of_forall_le_sup hS hS' h
theorem zero_stage_eq_self (hS : S ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic 0 S = S :=
  FiniteMatrixBounds_1.eq_of_sup_eq_all (T.iterate_mem_ratio_closure 0 S hS) hS fun φ => by
    rw [FiniteMatrixBounds_1.translate_phase_shift 0 φ hS, FiniteMatrixBounds_1.abs_le_pow_of_mem_span_pow_zero_of_mem (FiniteMatrixBounds_1.one_action_mem _ hS), sub_zero]
theorem matrix_pow_prod_add_single (s t : ℝ) (hS : S ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic (s + t) S = T.exists_uniform_valuation_bound_of_is_algebraic s (T.exists_uniform_valuation_bound_of_is_algebraic t S) :=
  FiniteMatrixBounds_1.eq_of_sup_eq_all (T.iterate_mem_ratio_closure _ S hS) (T.iterate_mem_ratio_closure s _ (T.iterate_mem_ratio_closure t S hS)) fun φ => by
    rw [FiniteMatrixBounds_1.translate_phase_shift _ φ hS, FiniteMatrixBounds_1.translate_phase_shift s φ (T.iterate_mem_ratio_closure t S hS), FiniteMatrixBounds_1.translate_phase_shift t _ hS,
      FiniteMatrixBounds_1.filtration_action_add s t (FiniteMatrixBounds_1.one_action_mem _ hS), sub_sub]
private theorem translate_neg_translate_3 (t : ℝ) (hS : S ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic (-t) (T.exists_uniform_valuation_bound_of_is_algebraic t S) = S := by
  rw [← matrix_pow_prod_add_single _ _ hS, neg_add_cancel, zero_stage_eq_self hS]
private theorem translate_neg_cancel (t : ℝ) (hS : S ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic t (T.exists_uniform_valuation_bound_of_is_algebraic (-t) S) = S := by
  rw [← matrix_pow_prod_add_single _ _ hS, add_neg_cancel, zero_stage_eq_self hS]
private theorem filtration_level_mono (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.exists_uniform_valuation_bound_of_is_algebraic t S ≤ T.exists_uniform_valuation_bound_of_is_algebraic t S' :=
  le_of_forall_le_sup (T.iterate_mem_ratio_closure t S hS) (T.iterate_mem_ratio_closure t S' hS') fun n => (FiniteMatrixBounds_1.le_factorized_value n _).trans <| by
    rw [FiniteMatrixBounds_1.translate_phase_shift t _ hS, FiniteMatrixBounds_1.translate_phase_shift t _ hS']
    exact FiniteMatrixBounds_1.span_power_bound_mono t (FiniteMatrixBounds_1.one_action_mem _ hS) (FiniteMatrixBounds_1.one_action_mem _ hS') (FiniteMatrixBounds_1.group_bound_mono _ h)
theorem transform_le_transform_iff (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic t S ≤ T.exists_uniform_valuation_bound_of_is_algebraic t S' ↔ S ≤ S' := by
  refine ⟨fun h => ?_, filtration_level_mono t hS hS'⟩
  simpa only [translate_neg_translate_3 t hS, translate_neg_translate_3 t hS'] using filtration_level_mono (-t) (T.iterate_mem_ratio_closure t S hS) (T.iterate_mem_ratio_closure t S' hS') h
private theorem translate_le_iff_le_neg_translate (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic t S ≤ S' ↔ S ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-t) S' := by
  rw [← transform_le_transform_iff t hS (T.iterate_mem_ratio_closure _ S' hS'), translate_neg_cancel t hS']
private theorem le_translate_iff_neg_translate_le (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : S ≤ T.exists_uniform_valuation_bound_of_is_algebraic t S' ↔ T.exists_uniform_valuation_bound_of_is_algebraic (-t) S ≤ S' := by
  rw [← transform_le_transform_iff t (T.iterate_mem_ratio_closure _ S hS) hS', translate_neg_cancel t hS]
theorem span_power_bound_antitone_1 {s t : ℝ} (h : s ≤ t) (hS : S ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic t S ≤ T.exists_uniform_valuation_bound_of_is_algebraic s S := by
  rw [← sub_add_cancel t s, matrix_pow_prod_add_single _ _ hS]
  exact T.ackermann_iterate_bound _ (sub_nonneg.2 h) _ (T.iterate_mem_ratio_closure s S hS)
theorem transform_bot_1 (t : ℝ) : T.exists_uniform_valuation_bound_of_is_algebraic t (⊥ : T.Sub ι) = ⊥ :=
  FiniteMatrixBounds_1.eq_of_sup_eq_all (T.iterate_mem_ratio_closure t _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [FiniteMatrixBounds_1.translate_phase_shift t φ (T.bot_mem' ι), exists_group_factorization, exists_group_factorization, bot_sup_eq, bot_sup_eq, FiniteMatrixBounds_1.scale_scale_pow]
theorem transform_sup (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic t (S ⊔ S') = T.exists_uniform_valuation_bound_of_is_algebraic t S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic t S' := by
  have hs := (T.C ι).sup_mem hS hS'
  have ht := (T.C ι).sup_mem (T.iterate_mem_ratio_closure t S hS) (T.iterate_mem_ratio_closure t S' hS')
  exact le_antisymm
    ((translate_le_iff_le_neg_translate t hs ht).2 (sup_le ((translate_le_iff_le_neg_translate t hS ht).1 le_sup_left) ((translate_le_iff_le_neg_translate t hS' ht).1 le_sup_right)))
    (sup_le (filtration_level_mono t hS hs le_sup_left) (filtration_level_mono t hS' hs le_sup_right))
theorem shift_inf (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic t (S ⊓ S') = T.exists_uniform_valuation_bound_of_is_algebraic t S ⊓ T.exists_uniform_valuation_bound_of_is_algebraic t S' := by
  have hs := (T.C ι).inf_mem hS hS'
  have ht := (T.C ι).inf_mem (T.iterate_mem_ratio_closure t S hS) (T.iterate_mem_ratio_closure t S' hS')
  exact le_antisymm (le_inf (filtration_level_mono t hs hS inf_le_left) (filtration_level_mono t hs hS' inf_le_right))
    ((le_translate_iff_neg_translate_le t ht hs).2 (le_inf ((le_translate_iff_neg_translate_le t ht hS).1 inf_le_left) ((le_translate_iff_neg_translate_le t ht hS').1 inf_le_right)))
theorem map_end_pow_apply (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic t (S.map g) = (T.exists_uniform_valuation_bound_of_is_algebraic t S).map g := by
  have hg := T.matrix_mem_1 g S hS
  refine FiniteMatrixBounds_1.eq_of_sup_eq_all (T.iterate_mem_ratio_closure t _ hg) (T.matrix_mem_1 g _ (T.iterate_mem_ratio_closure t S hS)) fun φ => ?_
  rw [FiniteMatrixBounds_1.translate_phase_shift t φ hg, FiniteMatrixBounds_1.factorization_map_sup, FiniteMatrixBounds_1.filtration_action_map_sup t g (FiniteMatrixBounds_1.one_action_mem _ hS) (FiniteMatrixBounds_1.scaled_power_mem_lattice _), FiniteMatrixBounds_1.scale_scale_pow,
    FiniteMatrixBounds_1.factorization_map_sup, FiniteMatrixBounds_1.translate_phase_shift t φ hS]
theorem scale_inf_comap (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.exists_uniform_valuation_bound_of_is_algebraic t (S ⊓ B.exi_108 g) = T.exists_uniform_valuation_bound_of_is_algebraic t S ⊓ (T.exists_uniform_valuation_bound_of_is_algebraic t B).exi_108 g := by
  have hs := T.subspace_correspondence_inf_matrix g S hS B hB
  have ht := T.subspace_correspondence_inf_matrix g _ (T.iterate_mem_ratio_closure t S hS) _ (T.iterate_mem_ratio_closure t B hB)
  refine le_antisymm (le_inf (filtration_level_mono t hs hS inf_le_left) (int_102.Sub.map_le_iff_le_comap_2.1 ?_))
    ((le_translate_iff_neg_translate_le t ht hs).2 (le_inf ((le_translate_iff_neg_translate_le t ht hS).1 inf_le_left) (int_102.Sub.map_le_iff_le_comap_2.1 ?_)))
  · rw [← map_end_pow_apply t g hs]
    exact filtration_level_mono t (T.matrix_mem_1 g _ hs) hB (int_102.Sub.map_le_iff_le_comap_2.2 inf_le_right)
  · rw [← map_end_pow_apply _ g ht]
    exact (le_translate_iff_neg_translate_le t (T.matrix_mem_1 g _ ht) hB).1 (int_102.Sub.map_le_iff_le_comap_2.2 inf_le_right)
theorem scale_sum_index (t : ℝ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.exists_uniform_valuation_bound_of_is_algebraic t (S.sum_index_submodule B) = (T.exists_uniform_valuation_bound_of_is_algebraic t S).sum_index_submodule (T.exists_uniform_valuation_bound_of_is_algebraic t B) := by
  classical
  have e : ∀ (X : T.Sub ι) (Y : T.Sub κ), X.sum_index_submodule Y = X.map (Matrix.fromRows 1 0) ⊔ Y.map (Matrix.fromRows 0 1) :=
    fun X Y => by
      rw [← int_102.Sub.map_sum_index_from_cols, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, int_102.Sub.map_one_1]
  rw [e, e, transform_sup t (T.matrix_mem_1 _ S hS) (T.matrix_mem_1 _ B hB), map_end_pow_apply t _ hS, map_end_pow_apply t _ hB]
private theorem finset_sup_mem {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    s.sup A ∈ T.C ι :=
  Finset.sup_induction (T.bot_mem' ι) (fun _ ha _ hb => (T.C ι).sup_mem ha hb) fun j _ => h j
private theorem span_power_bound_finset_sup (t : ℝ) {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    T.exists_uniform_valuation_bound_of_is_algebraic t (s.sup A) = s.sup fun j => T.exists_uniform_valuation_bound_of_is_algebraic t (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact transform_bot_1 t
  | cons j s _ ih => rw [Finset.sup_cons, Finset.sup_cons, transform_sup t (h j) (finset_sup_mem s h), ih]
private theorem coordinate_sup_eq (n : T.Sub Unit) :
    n.pow ι = Finset.univ.sup fun j : ι => n.map (reindex_matrix ℤ fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => int_102.Sub.mem_reindex_comap_iff.2 (int_102.Sub.aeval_mem_submodule_pow.1 hx j))
    (int_102.Sub.inf_matrix_bounds_le _ _ (sum_transpose_reindex_mul_reindex ℤ ι) fun j =>
      Finset.le_sup (f := fun j : ι => n.map (reindex_matrix ℤ fun _ : Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [int_102.Sub.pow_unit_1] using int_102.Sub.map_pow_le_pow_1 (reindex_matrix ℤ fun _ : Unit => j).transpose n
theorem pow_mem_witt_evaluation_submodule {n : T.Sub Unit} (h : n ∈ T.C Unit) : n.pow ι ∈ T.C ι := by
  rw [coordinate_sup_eq]
  exact finset_sup_mem _ fun _ => T.matrix_mem_1 _ n h
theorem pow_mem_of_trivial_reduction {n : T.Sub Unit} (h : n ∈ T.L Unit) : n.pow ι ∈ T.L ι := CommensurableSublatticeFamily.pow_mem_witt_evaluation_submodule h
theorem transform_pow (t : ℝ) {n : T.Sub Unit} (h : n ∈ T.C Unit) : T.exists_uniform_valuation_bound_of_is_algebraic t (n.pow ι) = (T.exists_uniform_valuation_bound_of_is_algebraic t n).pow ι := by
  rw [coordinate_sup_eq, coordinate_sup_eq, span_power_bound_finset_sup t _ fun _ => T.matrix_mem_1 _ n h]
  simp only [map_end_pow_apply t _ h]
theorem pow_unit_1 (n : T.Sub Unit) : n.pow Unit = n := int_102.Sub.pow_unit_1 n
theorem block_subobject_mem (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    int_102.Sub.is_unit_of_specialized_block_matrix v V ∈ T.C ι := finset_sup_mem _ fun i => T.matrix_mem_1 _ _ (h i)
theorem span_power_bound_preserves_units (t : ℝ) (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    T.exists_uniform_valuation_bound_of_is_algebraic t (int_102.Sub.is_unit_of_specialized_block_matrix v V) = int_102.Sub.is_unit_of_specialized_block_matrix v fun i => T.exists_uniform_valuation_bound_of_is_algebraic t (V i) :=
  (span_power_bound_finset_sup t _ fun i => T.matrix_mem_1 _ _ (h i)).trans (Finset.sup_congr rfl fun i _ => map_end_pow_apply t _ (h i))
theorem transform_mem_of_mem (t : ℝ) (hS : S ∈ T.L ι) : T.exists_uniform_valuation_bound_of_is_algebraic t S ∈ T.L ι := FiniteMatrixBounds_1.transform_mem_of_mem t hS
private theorem tendsto_rel_factorization (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.exists_group_factorization φ S) (T.exists_group_factorization φ S')) atTop (𝓝 (T.rel S S')) := by
  have mono := FiniteMatrixBounds_1.eventually_related_factorizations S S'
  rw [FiniteMatrixBounds_1.relation_eq_sup_common_joins hS hS', ← iSup_eq_iSup_subseq_of_monotone mono tendsto_natCast_atTop_atTop]
  exact tendsto_atTop_iSup mono
theorem rel_transform_eq (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.rel (T.exists_uniform_valuation_bound_of_is_algebraic t S) (T.exists_uniform_valuation_bound_of_is_algebraic t S') = T.rel S S' := by
  refine tendsto_nhds_unique (tendsto_rel_factorization (T.iterate_mem_ratio_closure t S hS) (T.iterate_mem_ratio_closure t S' hS'))
    (((tendsto_rel_factorization hS hS').comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)).congr fun φ => ?_)
  rw [FiniteMatrixBounds_1.translate_phase_shift t φ hS, FiniteMatrixBounds_1.translate_phase_shift t φ hS', FiniteMatrixBounds_1.rel_shift_eq_1 t (FiniteMatrixBounds_1.one_action_mem _ hS) (FiniteMatrixBounds_1.one_action_mem _ hS'), sub_eq_add_neg]
  rfl
theorem chart_density_shift (t : ℝ) (hS : S ∈ T.L ι) :
    T.toCommensurableSublatticeFamily.compact_chart_density_gluing (T.exists_uniform_valuation_bound_of_is_algebraic t S) = T.toCommensurableSublatticeFamily.compact_chart_density_gluing S - t * Fintype.card ι := by
  rw [FiniteMatrixBounds_1.eq_shift_neg_val t hS, CommensurableSublatticeFamily.density_shift, neg_mul, sub_eq_add_neg]
theorem mem_iff_relative_measure_ne_top (hS : S ∈ T.C ι) : S ∈ T.L ι ↔ T.rel (T.o.pow ι) S ≠ ∞ :=
  ⟨fun h => (T.fin S h).2, FiniteMatrixBounds_1.mem_subspace_family hS⟩
theorem relation_to_origin_finite (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ := FiniteMatrixBounds_1.relation_to_origin_finite hS
theorem tendsto_chart_density (hS : S ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.toCommensurableSublatticeFamily.compact_chart_density_gluing (T.exists_group_factorization φ S)) atTop (𝓝 (T.toCommensurableSublatticeFamily.compact_chart_density_gluing S)) := by
  have tail : Tendsto (fun φ : ℝ => T.rel (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) S) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails S hS) (fun _ => zero_le)
      fun _ => le_add_self
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp tail).const_add (T.toCommensurableSublatticeFamily.compact_chart_density_gluing S)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun φ => ?_
  have h := CommensurableSublatticeFamily.density_sub_eq_relative_difference (N := T.toCommensurableSublatticeFamily) ⟨_, FiniteMatrixBounds_1.one_action_mem φ (T.matrix_card_le ι hS)⟩ ⟨S, hS⟩
  rw [T.ree_100 (FiniteMatrixBounds_1.le_factorized_value φ S), ENNReal.toReal_zero, sub_zero] at h
  rw [Function.comp_apply, ← T.toRelativeSubmoduleMeasure.rel_sup_left _ S]
  exact (sub_eq_iff_eq_add'.1 h).symm
theorem tendsto_relation_of_factorizations (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.exists_group_factorization φ S) (T.exists_group_factorization φ S')) atTop (𝓝 (T.rel S S')) := tendsto_rel_factorization hS hS'
theorem chart_density_sub (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.exists_common_coordinate_indexing S S' = T.toCommensurableSublatticeFamily.compact_chart_density_gluing S - T.toCommensurableSublatticeFamily.compact_chart_density_gluing S' :=
  (CommensurableSublatticeFamily.density_sub_eq_relative_difference (N := T.toCommensurableSublatticeFamily) ⟨S, hS⟩ ⟨S', hS'⟩).symm
private theorem relative_index_eq_sub {D : T.Sub ι} (h : D ≤ S) (h' : D ≤ S') (fin : T.rel S D ≠ ∞) (arithmetic_matrix_domain_of_action : T.rel S' D ≠ ∞) :
    T.exists_common_coordinate_indexing S S' = (T.rel S D).toReal - (T.rel S' D).toReal := by
  have e := T.rel_add (le_inf h h') inf_le_left
  have e' := T.rel_add (le_inf h' h) inf_le_left
  rw [T.rel_inf_right] at e e'
  rw [e, ENNReal.add_ne_top] at fin
  rw [e', ENNReal.add_ne_top] at arithmetic_matrix_domain_of_action
  rw [exists_common_coordinate_indexing, e, e', ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_add arithmetic_matrix_domain_of_action.1 arithmetic_matrix_domain_of_action.2, inf_comm S' S]
  ring
theorem relative_index_add (h₁ : T.rel S S' ≠ ∞) (h₂ : T.rel S' S ≠ ∞) (h₃ : T.rel S' U ≠ ∞) (h₄ : T.rel U S' ≠ ∞) :
    T.exists_common_coordinate_indexing S U = T.exists_common_coordinate_indexing S S' + T.exists_common_coordinate_indexing S' U := by
  have arithmetic_matrix_domain_of_action : T.rel S' (S ⊓ S' ⊓ U) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₂, h₃⟩) ((T.rel_triangle_1 _ (S ⊓ S') _).trans (add_le_add ?_ ?_))
    · rw [inf_comm, T.rel_inf_right]
    · rw [T.rel_inf_right]
      exact T.toRelativeSubmoduleMeasure.rel_monotone_left inf_le_right U
  have fin : ∀ X, T.rel X S' ≠ ∞ → T.rel X (S ⊓ S' ⊓ U) ≠ ∞ := fun X hX =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hX, arithmetic_matrix_domain_of_action⟩) (T.rel_triangle_1 _ S' _)
  have l₁ : S ⊓ S' ⊓ U ≤ S := inf_le_left.trans inf_le_left
  have l₂ : S ⊓ S' ⊓ U ≤ S' := inf_le_left.trans inf_le_right
  rw [relative_index_eq_sub l₁ inf_le_right (fin S h₁) (fin U h₄), relative_index_eq_sub l₁ l₂ (fin S h₁) arithmetic_matrix_domain_of_action,
    relative_index_eq_sub l₂ inf_le_right arithmetic_matrix_domain_of_action (fin U h₄)]
  ring
theorem relative_measure_tendsto_zero {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    T.subspace_family_condition (Set.range A) (T.subspace_sup (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.exists_group_factorization φ (T.subspace_sup (Set.range A)))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := FiniteMatrixBounds_1.exists_limit_rel_left hA anti
  rw [FiniteMatrixBounds_1.subspace_sup_eq hS]
  exact ⟨hS, lim⟩
theorem exists_range_limit {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (le : ∀ t, A t ≤ U) : T.subobject_family_condition (Set.range A) (T.subspace_supremum (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (T.subspace_supremum (Set.range A)) (T.exists_group_factorization φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := FiniteMatrixBounds_1.exists_limit_rel_right hA mono hU le
  rw [FiniteMatrixBounds_1.subspace_measure_eq hS]
  exact ⟨hS, lim⟩
end Closed_1

end Ari_102
