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
    rw [FiniteMatrixBounds_1.translate_phase_shift (s + t) φ hS, FiniteMatrixBounds_1.translate_phase_shift s φ (T.iterate_mem_ratio_closure t S hS), FiniteMatrixBounds_1.translate_phase_shift t _ hS,
      FiniteMatrixBounds_1.filtration_action_add s t (FiniteMatrixBounds_1.one_action_mem _ hS), sub_sub]
private theorem translate_neg_translate_3 (t : ℝ) (hS : S ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic (-t) (T.exists_uniform_valuation_bound_of_is_algebraic t S) = S := by
  rw [← matrix_pow_prod_add_single _ _ hS, neg_add_cancel, zero_stage_eq_self hS]
private theorem filtration_level_mono (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.exists_uniform_valuation_bound_of_is_algebraic t S ≤ T.exists_uniform_valuation_bound_of_is_algebraic t S' :=
  le_of_forall_le_sup (T.iterate_mem_ratio_closure t S hS) (T.iterate_mem_ratio_closure t S' hS') fun n => by
    rw [FiniteMatrixBounds_1.translate_phase_shift t _ hS']
    exact ((FiniteMatrixBounds_1.le_factorized_value (n : ℝ) _).trans (FiniteMatrixBounds_1.translate_phase_shift t _ hS).le).trans <|
      FiniteMatrixBounds_1.span_power_bound_mono t (FiniteMatrixBounds_1.one_action_mem _ hS) (FiniteMatrixBounds_1.one_action_mem _ hS') (FiniteMatrixBounds_1.group_bound_mono _ h)
theorem transform_le_transform_iff (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic t S ≤ T.exists_uniform_valuation_bound_of_is_algebraic t S' ↔ S ≤ S' := by
  refine ⟨fun h => ?_, filtration_level_mono t hS hS'⟩
  have := filtration_level_mono (-t) (T.iterate_mem_ratio_closure t S hS) (T.iterate_mem_ratio_closure t S' hS') h
  rwa [translate_neg_translate_3 t hS, translate_neg_translate_3 t hS'] at this
theorem span_power_bound_antitone_1 {s t : ℝ} (h : s ≤ t) (hS : S ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic t S ≤ T.exists_uniform_valuation_bound_of_is_algebraic s S := by
  rw [show t = s + (t - s) by ring, matrix_pow_prod_add_single s _ hS]
  exact filtration_level_mono s (T.iterate_mem_ratio_closure _ S hS) hS (T.ackermann_iterate_bound _ (sub_nonneg.2 h) S hS)
private theorem translate_le_iff_le_neg_translate (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic t S ≤ S' ↔ S ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-t) S' := by
  rw [← transform_le_transform_iff (-t) (T.iterate_mem_ratio_closure t S hS) hS', translate_neg_translate_3 t hS]
private theorem le_translate_iff_neg_translate_le (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : S ≤ T.exists_uniform_valuation_bound_of_is_algebraic t S' ↔ T.exists_uniform_valuation_bound_of_is_algebraic (-t) S ≤ S' := by
  rw [← transform_le_transform_iff (-t) hS (T.iterate_mem_ratio_closure t S' hS'), translate_neg_translate_3 t hS']
theorem transform_bot_1 (t : ℝ) : T.exists_uniform_valuation_bound_of_is_algebraic t (⊥ : T.Sub ι) = ⊥ :=
  le_bot_iff.1 ((translate_le_iff_le_neg_translate t (T.bot_mem' ι) (T.bot_mem' ι)).2 bot_le)
theorem transform_sup (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic t (S ⊔ S') = T.exists_uniform_valuation_bound_of_is_algebraic t S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic t S' := by
  have h := (T.C ι).sup_mem hS hS'
  have h' := (T.C ι).sup_mem (T.iterate_mem_ratio_closure t S hS) (T.iterate_mem_ratio_closure t S' hS')
  exact le_antisymm
    ((translate_le_iff_le_neg_translate t h h').2 (sup_le ((translate_le_iff_le_neg_translate t hS h').1 le_sup_left) ((translate_le_iff_le_neg_translate t hS' h').1 le_sup_right)))
    (sup_le (filtration_level_mono t hS h le_sup_left) (filtration_level_mono t hS' h le_sup_right))
theorem shift_inf (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic t (S ⊓ S') = T.exists_uniform_valuation_bound_of_is_algebraic t S ⊓ T.exists_uniform_valuation_bound_of_is_algebraic t S' := by
  have h := (T.C ι).inf_mem hS hS'
  have h' := (T.C ι).inf_mem (T.iterate_mem_ratio_closure t S hS) (T.iterate_mem_ratio_closure t S' hS')
  exact le_antisymm (le_inf (filtration_level_mono t h hS inf_le_left) (filtration_level_mono t h hS' inf_le_right))
    ((le_translate_iff_neg_translate_le t h' h).2 (le_inf ((le_translate_iff_neg_translate_le t h' hS).1 inf_le_left) ((le_translate_iff_neg_translate_le t h' hS').1 inf_le_right)))
theorem map_end_pow_apply (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic t (S.map g) = (T.exists_uniform_valuation_bound_of_is_algebraic t S).map g := by
  have hg := T.matrix_mem_1 g S hS
  refine FiniteMatrixBounds_1.eq_of_sup_eq_all (T.iterate_mem_ratio_closure t _ hg) (T.matrix_mem_1 g _ (T.iterate_mem_ratio_closure t S hS)) fun φ => ?_
  rw [FiniteMatrixBounds_1.translate_phase_shift t φ hg, FiniteMatrixBounds_1.factorization_map_sup (φ - t) g S,
    FiniteMatrixBounds_1.filtration_action_map_sup t g (FiniteMatrixBounds_1.one_action_mem _ hS) (FiniteMatrixBounds_1.scaled_power_mem_lattice _), FiniteMatrixBounds_1.scale_scale_pow,
    ← FiniteMatrixBounds_1.translate_phase_shift t φ hS, FiniteMatrixBounds_1.factorization_map_sup φ g (T.exists_uniform_valuation_bound_of_is_algebraic t S)]
private theorem shift_bound_iff (t : ℝ) (g : Matrix κ ι ℤ) {X : T.Sub ι} (hX : X ∈ T.C ι) {A : T.Sub κ}
    (hA : A ∈ T.C κ) : X ≤ (T.exists_uniform_valuation_bound_of_is_algebraic t A).exi_108 g ↔ T.exists_uniform_valuation_bound_of_is_algebraic (-t) X ≤ A.exi_108 g := by
  rw [← int_102.Sub.map_le_iff_le_comap_2, ← int_102.Sub.map_le_iff_le_comap_2, ← map_end_pow_apply _ g hX, le_translate_iff_neg_translate_le t (T.matrix_mem_1 g X hX) hA]
theorem scale_inf_comap (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.exists_uniform_valuation_bound_of_is_algebraic t (S ⊓ B.exi_108 g) = T.exists_uniform_valuation_bound_of_is_algebraic t S ⊓ (T.exists_uniform_valuation_bound_of_is_algebraic t B).exi_108 g := by
  have hL := T.subspace_correspondence_inf_matrix g S hS B hB
  have hR := T.subspace_correspondence_inf_matrix g _ (T.iterate_mem_ratio_closure t S hS) _ (T.iterate_mem_ratio_closure t B hB)
  refine le_antisymm ?_ ?_
  · rw [le_inf_iff, shift_bound_iff t g (T.iterate_mem_ratio_closure t _ hL) hB, translate_neg_translate_3 t hL]
    exact ⟨filtration_level_mono t hL hS inf_le_left, inf_le_right⟩
  · rw [le_translate_iff_neg_translate_le t hR hL, le_inf_iff, ← shift_bound_iff t g hR hB]
    exact ⟨(le_translate_iff_neg_translate_le t hR hS).1 inf_le_left, inf_le_right⟩
theorem scale_sum_index (t : ℝ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.exists_uniform_valuation_bound_of_is_algebraic t (S.sum_index_submodule B) = (T.exists_uniform_valuation_bound_of_is_algebraic t S).sum_index_submodule (T.exists_uniform_valuation_bound_of_is_algebraic t B) := by
  have hL := T.matrix_mem_closed S hS B hB
  have hR := T.matrix_mem_closed _ (T.iterate_mem_ratio_closure t S hS) _ (T.iterate_mem_ratio_closure t B hB)
  have key : ∀ {X}, X ∈ T.C (ι ⊕ κ) → ∀ {A : T.Sub ι} {B' : T.Sub κ}, A ∈ T.C ι → B' ∈ T.C κ →
      (X ≤ (T.exists_uniform_valuation_bound_of_is_algebraic t A).sum_index_submodule (T.exists_uniform_valuation_bound_of_is_algebraic t B') ↔ T.exists_uniform_valuation_bound_of_is_algebraic (-t) X ≤ A.sum_index_submodule B') := by
    intro X hX A B' hA hB'
    rw [int_102.Sub.sum_index_submodule_eq_inf, int_102.Sub.sum_index_submodule_eq_inf, le_inf_iff, le_inf_iff, shift_bound_iff t _ hX hA, shift_bound_iff t _ hX hB']
  refine le_antisymm ((key (T.iterate_mem_ratio_closure t _ hL) hS hB).2 (translate_neg_translate_3 t hL).le) ?_
  exact (le_translate_iff_neg_translate_le t hR hL).2 ((key hR hS hB).1 le_rfl)
theorem pow_unit_1 (n : T.Sub Unit) : n.pow Unit = n := int_102.Sub.pow_unit_1 n
private theorem finset_sup_mem {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    s.sup A ∈ T.C ι :=
  Finset.sup_induction (T.bot_mem' ι) (fun _ ha _ hb => (T.C ι).sup_mem ha hb) fun j _ => h j
private theorem span_power_bound_finset_sup (t : ℝ) {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    T.exists_uniform_valuation_bound_of_is_algebraic t (s.sup A) = s.sup fun j => T.exists_uniform_valuation_bound_of_is_algebraic t (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact transform_bot_1 t
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert, transform_sup t (h j) (finset_sup_mem s h), ih]
theorem block_subobject_mem (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    int_102.Sub.is_unit_of_specialized_block_matrix v V ∈ T.C ι :=
  finset_sup_mem _ fun i => T.matrix_mem_1 _ _ (h i)
theorem span_power_bound_preserves_units (t : ℝ) (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    T.exists_uniform_valuation_bound_of_is_algebraic t (int_102.Sub.is_unit_of_specialized_block_matrix v V) = int_102.Sub.is_unit_of_specialized_block_matrix v fun i => T.exists_uniform_valuation_bound_of_is_algebraic t (V i) := by
  unfold int_102.Sub.is_unit_of_specialized_block_matrix
  rw [span_power_bound_finset_sup t Finset.univ (A := fun i => int_102.Sub.homogeneous_gradient_estimate (fun j => v j i) (V i)) fun i =>
    T.matrix_mem_1 _ _ (h i)]
  exact Finset.sup_congr rfl fun i _ => map_end_pow_apply t _ (h i)
private theorem ideal_rep_pow_eq_span [DecidableEq ι] (n : T.Sub Unit) :
    n.pow ι = int_102.Sub.is_unit_of_specialized_block_matrix (1 : Matrix ι ι ℤ) fun _ => n := by
  refine le_antisymm ?_ (Finset.sup_le fun j _ => ?_)
  · rw [int_102.Sub.weighted_pow_eq_aeval]
    refine int_102.Sub.inf_matrix_bounds_le (fun j => complexity_select_option ℤ fun _ : Unit => j)
      (fun j => Matrix.of fun i _ => (1 : Matrix ι ι ℤ) i j) ?_ fun j =>
        Finset.le_sup (f := fun j => int_102.Sub.homogeneous_gradient_estimate (fun i => (1 : Matrix ι ι ℤ) i j) n) (Finset.mem_univ j)
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, complexity_select_option, Matrix.one_apply]
  · have := int_102.Sub.map_pow_le_pow_1 (Matrix.of fun i (_ : Unit) => (1 : Matrix ι ι ℤ) i j) n
    rwa [int_102.Sub.pow_unit_1] at this
theorem pow_mem_witt_evaluation_submodule {n : T.Sub Unit} (h : n ∈ T.C Unit) : n.pow ι ∈ T.C ι := by
  classical exact ideal_rep_pow_eq_span (ι := ι) n ▸ block_subobject_mem 1 fun _ => h
theorem pow_mem_of_trivial_reduction {n : T.Sub Unit} (h : n ∈ T.L Unit) : n.pow ι ∈ T.L ι := T.toCommensurableSublatticeFamily.pow_mem_witt_evaluation_submodule h
theorem transform_pow (t : ℝ) {n : T.Sub Unit} (h : n ∈ T.C Unit) : T.exists_uniform_valuation_bound_of_is_algebraic t (n.pow ι) = (T.exists_uniform_valuation_bound_of_is_algebraic t n).pow ι := by
  classical
  rw [ideal_rep_pow_eq_span, span_power_bound_preserves_units t 1 fun _ => h, ideal_rep_pow_eq_span]
theorem transform_mem_of_mem (t : ℝ) (hS : S ∈ T.L ι) : T.exists_uniform_valuation_bound_of_is_algebraic t S ∈ T.L ι := FiniteMatrixBounds_1.transform_mem_of_mem t hS
private theorem relation_preserved_by_factorization (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ φ : ℝ, T.rel (T.exists_group_factorization φ S) (T.exists_group_factorization φ S') := by
  rw [FiniteMatrixBounds_1.relation_eq_sup_common_joins hS hS']
  exact (FiniteMatrixBounds_1.eventually_related_factorizations S S').iSup_comp_tendsto_atTop tendsto_natCast_atTop_atTop
theorem rel_transform_eq (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.rel (T.exists_uniform_valuation_bound_of_is_algebraic t S) (T.exists_uniform_valuation_bound_of_is_algebraic t S') = T.rel S S' := by
  rw [relation_preserved_by_factorization (T.iterate_mem_ratio_closure t S hS) (T.iterate_mem_ratio_closure t S' hS'), relation_preserved_by_factorization hS hS']
  simp_rw [FiniteMatrixBounds_1.translate_phase_shift t _ hS, FiniteMatrixBounds_1.translate_phase_shift t _ hS',
    FiniteMatrixBounds_1.rel_shift_eq_1 t (FiniteMatrixBounds_1.one_action_mem _ hS) (FiniteMatrixBounds_1.one_action_mem _ hS')]
  exact (Equiv.subRight t).iSup_comp (g := fun φ => T.rel (T.exists_group_factorization φ S) (T.exists_group_factorization φ S'))
theorem chart_density_shift (t : ℝ) (hS : S ∈ T.L ι) :
    T.toCommensurableSublatticeFamily.compact_chart_density_gluing (T.exists_uniform_valuation_bound_of_is_algebraic t S) = T.toCommensurableSublatticeFamily.compact_chart_density_gluing S - t * Fintype.card ι := by
  rw [FiniteMatrixBounds_1.eq_shift_neg_val t hS, CommensurableSublatticeFamily.density_shift]
  ring
theorem mem_iff_relative_measure_ne_top (hS : S ∈ T.C ι) : S ∈ T.L ι ↔ T.rel (T.o.pow ι) S ≠ ∞ :=
  ⟨fun h => (T.fin S h).2, FiniteMatrixBounds_1.mem_subspace_family hS⟩
theorem relation_to_origin_finite (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ := FiniteMatrixBounds_1.relation_to_origin_finite hS
theorem chart_density_sub (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.exists_common_coordinate_indexing S S' = T.toCommensurableSublatticeFamily.compact_chart_density_gluing S - T.toCommensurableSublatticeFamily.compact_chart_density_gluing S' :=
  (CommensurableSublatticeFamily.density_sub_eq_relative_difference ⟨S, hS⟩ ⟨S', hS'⟩).symm
theorem tendsto_chart_density (hS : S ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.toCommensurableSublatticeFamily.compact_chart_density_gluing (T.exists_group_factorization φ S)) atTop (𝓝 (T.toCommensurableSublatticeFamily.compact_chart_density_gluing S)) := by
  have e : ∀ φ : ℝ, T.toCommensurableSublatticeFamily.compact_chart_density_gluing (T.exists_group_factorization φ S) = T.toCommensurableSublatticeFamily.compact_chart_density_gluing S + (T.rel (T.exists_group_factorization φ S) S).toReal := fun φ => by
    have := chart_density_sub (FiniteMatrixBounds_1.one_action_mem φ (T.matrix_card_le ι hS)) hS
    rw [exists_common_coordinate_indexing, T.ree_100 (FiniteMatrixBounds_1.le_factorized_value φ S), ENNReal.toReal_zero, sub_zero] at this
    linarith
  have lim : Tendsto (fun φ : ℝ => T.rel (T.exists_group_factorization φ S) S) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails S hS) (fun _ => zero_le)
      fun φ => ?_
    have := T.rel_finset_sup_le_integral (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) S S
    rw [sup_idem, sup_comm] at this
    exact this.trans le_add_self
  simpa [e] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_add (T.toCommensurableSublatticeFamily.compact_chart_density_gluing S)
theorem tendsto_relation_of_factorizations (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.exists_group_factorization φ S) (T.exists_group_factorization φ S')) atTop (𝓝 (T.rel S S')) := by
  rw [relation_preserved_by_factorization hS hS']
  exact tendsto_atTop_iSup (FiniteMatrixBounds_1.eventually_related_factorizations S S')
private theorem relative_index_eq_sub {D : T.Sub ι} (h : D ≤ S) (h' : D ≤ S') (fin : T.rel S D ≠ ∞)
    (arithmetic_matrix_domain_of_action : T.rel S' D ≠ ∞) : T.exists_common_coordinate_indexing S S' = (T.rel S D).toReal - (T.rel S' D).toReal := by
  have e := T.rel_add (le_inf h h') (inf_le_left : S ⊓ S' ≤ S)
  have e' := T.rel_add (le_inf h' h) (inf_le_left : S' ⊓ S ≤ S')
  rw [T.rel_inf_right] at e
  rw [T.rel_inf_right, inf_comm S' S] at e'
  rw [e, ENNReal.add_ne_top] at fin
  rw [e', ENNReal.add_ne_top] at arithmetic_matrix_domain_of_action
  rw [exists_common_coordinate_indexing, e, e', ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_add arithmetic_matrix_domain_of_action.1 arithmetic_matrix_domain_of_action.2]
  ring
theorem relative_index_add (h₁ : T.rel S S' ≠ ∞) (h₂ : T.rel S' S ≠ ∞) (h₃ : T.rel S' U ≠ ∞) (h₄ : T.rel U S' ≠ ∞) :
    T.exists_common_coordinate_indexing S U = T.exists_common_coordinate_indexing S S' + T.exists_common_coordinate_indexing S' U := by
  have exi_200 : ∀ {X Y Z : T.Sub ι}, T.rel X Y ≠ ∞ → T.rel Y Z ≠ ∞ → T.rel X Z ≠ ∞ := fun h h' =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.rel_triangle_1 _ _ _)
  have f' : T.rel S' (S' ⊓ (S ⊓ U)) ≠ ∞ := by
    rw [T.rel_inf_right]
    exact exi_200 h₂ (by rw [T.rel_inf_right]; exact exi_200 h₁ h₃)
  have weighted_characteristic_integral : S' ⊓ (S ⊓ U) ≤ S := inf_le_right.trans inf_le_left
  have matrix_relation_complexity_bound : S' ⊓ (S ⊓ U) ≤ U := inf_le_right.trans inf_le_right
  rw [relative_index_eq_sub weighted_characteristic_integral matrix_relation_complexity_bound (exi_200 h₁ f') (exi_200 h₄ f'), relative_index_eq_sub weighted_characteristic_integral inf_le_left (exi_200 h₁ f') f',
    relative_index_eq_sub inf_le_left matrix_relation_complexity_bound f' (exi_200 h₄ f')]
  ring
theorem relative_measure_tendsto_zero {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    T.subspace_family_condition (Set.range A) (T.subspace_sup (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.exists_group_factorization φ (T.subspace_sup (Set.range A)))) atTop (𝓝 0) := by
  obtain ⟨X, h, lim⟩ := FiniteMatrixBounds_1.exists_limit_rel_left hA anti
  exact FiniteMatrixBounds_1.subspace_sup_eq h ▸ ⟨h, lim⟩
theorem exists_range_limit {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (le : ∀ t, A t ≤ U) : T.subobject_family_condition (Set.range A) (T.subspace_supremum (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (T.subspace_supremum (Set.range A)) (T.exists_group_factorization φ (A t))) atTop (𝓝 0) := by
  obtain ⟨X, h, lim⟩ := FiniteMatrixBounds_1.exists_limit_rel_right hA mono hU le
  exact FiniteMatrixBounds_1.subspace_measure_eq h ▸ ⟨h, lim⟩
end Closed_1

end Ari_102
