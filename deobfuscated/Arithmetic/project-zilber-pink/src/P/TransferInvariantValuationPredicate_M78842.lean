module

public import P.BoundedAevalOfCommonDenominator_M55302
public import P.BoundedFiltration_M26432

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.global_valuation_bound
open MetricCone weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} {I : Type} [Fintype I]
namespace OrthogonalIdempotentDecomposition_1
variable (F : OrthogonalIdempotentDecomposition_1 M I) {f g h : I → ℤ} {Y Z : M.Sub Unit} {A B : Set I}
def weighted_sum_on_count_fibre (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) : M.Sub Unit :=
  ((Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n}
def transfer_invariant_valuation_predicate (f : I → ℤ) (Z : M.Sub Unit) : M.Sub Unit := ⨆ n, F.weighted_sum_on_count_fibre f Z n
def reindexed_fiber_set (h : I → ℤ) (Z : M.Sub Unit) : Prop := ∀ m, ∀ w ∈ bounded_aeval_of_common_denominator Z, F.p {k | h k = m} w ∈ bounded_aeval_of_common_denominator Z
variable {F}
theorem SubmoduleLimitModel.con_101 {c : weighted_atlas_transform.CoreHypotheses M} (hc : F.SubmoduleLimitModel c f) (n : ℤ) : c.z.step n = F.E {k | n ≤ f k} := by
  rw [(hc n).1]; congr 1; ext; simp
theorem SubmoduleLimitModel.step_neg_eq_sublevel {c : weighted_atlas_transform.CoreHypotheses M} (hc : F.SubmoduleLimitModel c f) (n : ℤ) :
    c.z'.step (-n) = F.E {k | f k ≤ n} := by
  rw [(hc _).2]; congr 1; ext; simp
theorem SubmoduleLimitModel.submodule_value_eq_limit {c : weighted_atlas_transform.CoreHypotheses M} (hc : F.SubmoduleLimitModel c f) (Z : M.Sub Unit) :
    c.submodule_value_eq_limit Unit Z = F.transfer_invariant_valuation_predicate f Z := by
  refine iSup_congr fun m => ?_
  have e : c.z.step ((m : ℝ) + 1) = F.E {k | m < f k} := by
    rw [(hc _).1]; congr 1; ext k; change (m : ℝ) + 1 ≤ f k ↔ m + 1 ≤ f k; norm_cast
  simp only [submodule_sum_unit, weighted_sum_on_count_fibre, e, hc.con_101, hc.step_neg_eq_sublevel]
theorem SubmoduleLimitModel.eq {c c' : weighted_atlas_transform.CoreHypotheses M} (hc : F.SubmoduleLimitModel c f) (hc' : F.SubmoduleLimitModel c' f) :
    c'.z = c.z ∧ c'.z' = c.z' :=
  ⟨Mri_100.ext (funext fun a => (hc' a).1.trans (hc a).1.symm),
    Mri_100.ext (funext fun a => (hc' a).2.trans (hc a).2.symm)⟩
variable (F)
theorem mem_graded_fraction_generators_mono (f : I → ℤ) : Monotone (F.transfer_invariant_valuation_predicate f) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)
theorem val_transfer (f : I → ℤ) (Z : M.Sub Unit) : val (F.transfer_invariant_valuation_predicate f Z) = val Z := by
  obtain ⟨c, hc⟩ := F.exists_submodule_limit_model_2 f
  rw [← hc.submodule_value_eq_limit]; exact c.limit_submodule_measure_eq Unit Z
theorem controlled_product_transfer_le (f : I → ℤ) (Y Z : M.Sub Unit) : Con_101.is_term_conditional_prod (F.transfer_invariant_valuation_predicate f Y) (F.transfer_invariant_valuation_predicate f Z) ≤ Con_101.is_term_conditional_prod Y Z :=
  Con_101.controlled_product_le_of_monotone_val_preserving (F.mem_graded_fraction_generators_mono f) (F.val_transfer f) Y Z
theorem filtration_eq_of_compl_steps {c c' : weighted_atlas_transform.CoreHypotheses M} (hc : F.SubmoduleLimitModel c f) (hc' : F.SubmoduleLimitModel c' g)
    (hB : ∀ k ∉ B, f k = g k) (X : SaturatedSiegelFamilyData M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) :
    Con_101.is_term_conditional_prod (X.matrix_action_value γ c) (X.matrix_action_value γ c') ≤ 4 * val (F.E B) := by
  have off : ∀ P : ℤ → Prop, F.E {k | P (f k)} ⊓ F.E Bᶜ = F.E {k | P (g k)} ⊓ F.E Bᶜ := fun P => by
    rw [← intersection_maps_to_infimum, ← intersection_maps_to_infimum]; congr 1; ext k
    exact and_congr_left fun hk => by change P (f k) ↔ P (g k); rw [hB k hk]
  have := SaturatedSiegelFamilyData.filtration_eq_of_compl_steps hγ X c c' (F.is_compl_projection_compl Bᶜ)
    (fun a => by simp only [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2, complement_lattice_configuration, and_self])
    fun a => by
      rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
      exact ⟨off fun n : ℤ => a ≤ (n : ℝ), off fun n : ℤ => a ≤ -(n : ℝ)⟩
  rwa [compl_compl] at this
theorem transfer_relation_le_four_mul_value (hB : ∀ k ∉ B, f k = g k) (Z : M.Sub Unit) :
    Con_101.is_term_conditional_prod (F.transfer_invariant_valuation_predicate f Z) (F.transfer_invariant_valuation_predicate g Z) ≤ 4 * val (F.E B) := by
  obtain ⟨c, hc⟩ := F.exists_submodule_limit_model_2 f; obtain ⟨c', hc'⟩ := F.exists_submodule_limit_model_2 g
  have h1 : (1 : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simp
  have := F.filtration_eq_of_compl_steps hc hc' hB (SaturatedSiegelFamilyData.const Z) h1
  rwa [SaturatedSiegelFamilyData.constant_model_value_of_det_ne_zero h1, SaturatedSiegelFamilyData.constant_model_value_of_det_ne_zero h1, hc.submodule_value_eq_limit, hc'.submodule_value_eq_limit] at this
variable {F}
theorem curve_discriminant_estimate {n : ℤ} {y : M.W} :
    y ∈ bounded_aeval_of_common_denominator (F.weighted_sum_on_count_fibre f Z n) ↔ ∃ z ∈ bounded_aeval_of_common_denominator Z, z ∈ bounded_aeval_of_common_denominator (F.E {k | n ≤ f k}) ∧ F.p {k | f k = n} z = y := by
  constructor
  · intro hy
    obtain ⟨u, hu, v, wed_100, rfl⟩ := exists_add_bounded_eval.1 (mem_inf_iff_2.1 hy).1
    refine ⟨u, (mem_inf_iff_2.1 hu).1, (mem_inf_iff_2.1 hu).2, ?_⟩
    rw [← add_zero (F.p {k | f k = n} u), ← char_cast_eq_zero wed_100 (B := {k | f k = n}) (by tiles), ← map_add,
      projection_congr_on (mem_inf_iff_2.1 hy).2 (B' := {k | n ≤ f k}) (by tiles), map_add,
      F.mem_filtered_space_iff.1 (mem_inf_iff_2.1 hu).2,
      F.mem_filtered_space_iff.1 (complexity_bound_mono (bound_mono_right (B := {k | n ≤ f k}) fun k (hk : n < f k) => hk.le) wed_100)]
  · rintro ⟨z, hz, hz', rfl⟩
    refine mem_inf_iff_2.2 ⟨exists_add_bounded_eval.2 ⟨z, mem_inf_iff_2.2 ⟨hz, hz'⟩,
      -F.p ({k | n ≤ f k} ∩ {k | f k = n}ᶜ) z,
      neg_mem (projection_mem_of_inter_subset hz' (C := {k | n < f k}) (by tiles)), ?_⟩,
      projection_mem_of_inter_subset hz' (C := {k | f k ≤ n}) (by tiles)⟩
    nth_rewrite 1 [← F.mem_filtered_space_iff.1 hz']
    rw [← F.prob_inter_add_inter_compl _ {k | f k = n}, add_neg_cancel_right,
      projection_congr_on hz' (B' := {k | f k = n}) (by tiles)]
theorem projection_mem_transfer {n : ℤ} {z : M.W} (hz : z ∈ bounded_aeval_of_common_denominator Z) (hz' : z ∈ bounded_aeval_of_common_denominator (F.E {k | n ≤ f k})) :
    F.p {k | f k = n} z ∈ bounded_aeval_of_common_denominator (F.transfer_invariant_valuation_predicate f Z) :=
  complexity_bound_mono (le_iSup (F.weighted_sum_on_count_fibre f Z) n) (curve_discriminant_estimate.2 ⟨z, hz, hz', rfl⟩)
theorem transfer_eq_sup_fibre_weights {s : Finset ℤ} (hs : ∀ k, f k ∈ s) : F.transfer_invariant_valuation_predicate f Z = s.sup (F.weighted_sum_on_count_fibre f Z) := by
  refine le_antisymm (iSup_le fun n => ?_) (Finset.sup_le fun n _ => le_iSup (F.weighted_sum_on_count_fibre f Z) n)
  by_cases h : n ∈ s
  · exact Finset.le_sup h
  refine le_of_test_set_subset fun y hy => ?_
  obtain ⟨z, -, -, rfl⟩ := curve_discriminant_estimate.1 hy
  rw [Set.eq_empty_of_forall_notMem (s := {k | f k = n})
    fun k (hk : f k = n) => h (hk ▸ hs k), prob_empty_1]; exact zero_mem _
theorem transfer_le_of_mem {T : Submodule K M.W}
    (H : ∀ n, ∀ z ∈ bounded_aeval_of_common_denominator Z, z ∈ bounded_aeval_of_common_denominator (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ T) :
    bounded_aeval_of_common_denominator (F.transfer_invariant_valuation_predicate f Z) ≤ T := by
  rw [transfer_eq_sup_fibre_weights (s := Finset.univ.image f) (by simp)]
  exact common_denominator_sup_le fun n _ y hy => by
    obtain ⟨z, hz, hz', rfl⟩ := curve_discriminant_estimate.1 hy; exact H n z hz hz'
theorem transfer_bound_of_fiber_sums {T : M.Sub Unit}
    (H : ∀ n, ∀ z ∈ bounded_aeval_of_common_denominator Z, z ∈ bounded_aeval_of_common_denominator (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ bounded_aeval_of_common_denominator T) : F.transfer_invariant_valuation_predicate f Z ≤ T :=
  le_of_test_set_subset fun _ hw => transfer_le_of_mem H hw
theorem transfer_le_of_fibre_bounds {T : M.Sub Unit} (int_109 : F.reindexed_fiber_set h Z) (H : ∀ k₀, ∀ z ∈ bounded_aeval_of_common_denominator Z,
    z ∈ bounded_aeval_of_common_denominator (F.E {k | f k₀ ≤ f k ∧ h k = h k₀}) → F.p {k | f k = f k₀} z ∈ bounded_aeval_of_common_denominator T) : F.transfer_invariant_valuation_predicate f Z ≤ T := by
  refine transfer_bound_of_fiber_sums fun n z hz hz' => ?_
  rw [← F.sum_fiber_projections h]
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases e : ∃ k₀, f k₀ = n ∧ h k₀ = m
  · obtain ⟨k₀, rfl, rfl⟩ := e
    rw [← F.projection_projection_eq_inter]
    exact H k₀ _ (int_109 _ z hz) (projection_mem_of_inter_subset hz' (by tiles))
  · rw [Set.eq_empty_of_forall_notMem (s := {k | f k = n} ∩ {k | h k = m}) fun k hk => e ⟨k, hk⟩,
      prob_empty_1]; exact zero_mem _
theorem fiber_neg_transfer (F : OrthogonalIdempotentDecomposition_1 M I) (f : I → ℤ) (Z : M.Sub Unit) : F.reindexed_fiber_set f (F.transfer_invariant_valuation_predicate (-f) Z) :=
    fun m _ hw =>
  transfer_le_of_mem (T := (bounded_aeval_of_common_denominator (F.transfer_invariant_valuation_predicate (-f) Z)).comap (F.p {k | f k = m})) (fun n z hz hz' => by
    rw [Submodule.mem_comap, F.projection_projection_eq_inter]
    by_cases e : m = -n
    · rw [projection_congr_on hz' (B' := {k | (-f) k = n}) (by tiles)]; exact projection_mem_transfer hz hz'
    · rw [Set.eq_empty_of_forall_notMem (s := {k | f k = m} ∩ {k | (-f) k = n}) (by tiles), prob_empty_1]
      exact zero_mem _) hw
theorem transfer_event (F : OrthogonalIdempotentDecomposition_1 M I) (f : I → ℤ) (A : Set I) : F.transfer_invariant_valuation_predicate f (F.E A) = F.E A :=
  Con_101.eq_of_le_of_val_ge (transfer_bound_of_fiber_sums fun _ _ hz _ => projection_mem_of_inter_subset hz fun _ hk _ => hk) (F.val_transfer f _).ge
theorem transfer_value_on_superlevel (F : OrthogonalIdempotentDecomposition_1 M I) (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) :
    val (F.transfer_invariant_valuation_predicate f Z ⊓ F.E {k | n ≤ f k}) = val (Z ⊓ F.E {k | n ≤ f k}) := by
  rw [← F.val_transfer f (Z ⊓ _)]
  refine congrArg val (le_antisymm (le_of_test_set_subset fun w hw => ?_)
    (le_inf (F.mem_graded_fraction_generators_mono f inf_le_left) ((F.mem_graded_fraction_generators_mono f inf_le_right).trans (F.transfer_event f _).le)))
  have := transfer_le_of_mem (T := (bounded_aeval_of_common_denominator (F.transfer_invariant_valuation_predicate f (Z ⊓ F.E {k | n ≤ f k}))).comap (F.p {k | n ≤ f k}))
    (fun l z hz hz' => ?_) (mem_inf_iff_2.1 hw).1
  · rwa [Submodule.mem_comap, F.mem_filtered_space_iff.1 (mem_inf_iff_2.1 hw).2] at this
  rw [Submodule.mem_comap, F.projection_projection_eq_inter]
  by_cases hl : n ≤ l
  · rw [projection_congr_on hz' (B' := {k | f k = l}) (by tiles)]
    exact projection_mem_transfer (mem_inf_iff_2.2 ⟨hz, complexity_bound_mono (bound_mono_right fun k (hk : l ≤ f k) => hl.trans hk) hz'⟩) hz'
  · rw [char_cast_eq_zero hz' (by tiles)]; exact zero_mem _
theorem transfer_congr (int_109 : F.reindexed_fiber_set h Z) (H : ∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) :
    F.transfer_invariant_valuation_predicate f Z = F.transfer_invariant_valuation_predicate g Z := by
  have key : ∀ {f g : I → ℤ}, (∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) → F.transfer_invariant_valuation_predicate f Z ≤ F.transfer_invariant_valuation_predicate g Z :=
    fun {f g} H => transfer_le_of_fibre_bounds int_109 fun k₀ z hz hz' => by
      rw [projection_congr_on hz' (B' := {k | g k = g k₀}) fun k (hk : f k₀ ≤ f k ∧ h k = h k₀) => by
        have := H k k₀ hk.2; have := H k₀ k hk.2.symm; change f k = f k₀ ↔ g k = g k₀; omega]
      exact projection_mem_transfer hz (complexity_bound_mono (bound_mono_right fun k (hk : f k₀ ≤ f k ∧ h k = h k₀) =>
        (H k₀ k hk.2.symm).1 hk.1) hz')
  exact le_antisymm (key H) (key fun k l e => (H k l e).symm)
theorem transfer_invariant_predicate_comp (hY : F.reindexed_fiber_set h Y) (H : ∀ k l, h k = h l → g k ≤ g l → f k ≤ f l) :
    F.transfer_invariant_valuation_predicate g (F.transfer_invariant_valuation_predicate f Y) = F.transfer_invariant_valuation_predicate g Y := by
  refine (Con_101.eq_of_le_of_val_ge (transfer_le_of_fibre_bounds hY fun k₀ z hz hz' => ?_)
    (le_of_eq (by rw [val_transfer, val_transfer, val_transfer]))).symm
  have hw := projection_mem_transfer (f := f) hz
    (complexity_bound_mono (bound_mono_right fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) => H k₀ k hk.2.symm hk.1) hz')
  have := projection_mem_transfer (f := g) hw (projection_mem_of_inter_subset hz' fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) _ => hk.1)
  rwa [F.projection_projection_eq_inter, projection_congr_on hz' (B' := {k | g k = g k₀}) fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) => by
    have := H k k₀ hk.2; have := H k₀ k hk.2.symm
    change g k = g k₀ ∧ f k = f k₀ ↔ g k = g k₀; omega] at this
theorem transfer_distance_le_four_mul (hY : F.reindexed_fiber_set h Y) (H : ∀ k ∉ B, ∀ l, h l = h k → g l ≤ g k → f l ≤ f k) :
    Con_101.is_term_conditional_prod (F.transfer_invariant_valuation_predicate g (F.transfer_invariant_valuation_predicate f Y)) (F.transfer_invariant_valuation_predicate g Y) ≤ 4 * val (F.E B) := by
  let S : I → Finset I := fun k => Finset.univ.filter fun l => h l = h k ∧ g l ≤ g k
  have mem : ∀ {k l}, l ∈ S k ↔ h l = h k ∧ g l ≤ g k := by simp [S]
  let f' : I → ℤ := fun k => (S k).sup' ⟨k, mem.2 ⟨rfl, le_rfl⟩⟩ f
  have mab_100 : ∀ k ∉ B, f k = f' k := fun k hk =>
    le_antisymm (Finset.le_sup' f (mem.2 ⟨rfl, le_rfl⟩))
    (Finset.sup'_le _ _ fun l hl => H k hk l (mem.1 hl).1 (mem.1 hl).2)
  rw [← transfer_invariant_predicate_comp (F := F) (f := f') hY fun k l e e' => Finset.sup'_le _ _ fun m hm =>
    Finset.le_sup' f (mem.2 ⟨(mem.1 hm).1.trans e, (mem.1 hm).2.trans e'⟩)]
  exact (F.controlled_product_transfer_le g _ _).trans (F.transfer_relation_le_four_mul_value mab_100 Y)
end OrthogonalIdempotentDecomposition_1
def finite_step_measure (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : ℝ := ∑ n ∈ s, val (Z ⊓ x n)
theorem positive_part_sub_le_log_ratio (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) :
    finite_step_measure x s Z ≤ s.card * M.paired_integrals_eq_diagonal :=
  (Finset.sum_le_card_nsmul s _ _ fun n _ => CompleteValuedLattice.val_le_total (Z ⊓ x n)).trans_eq
    (nsmul_eq_mul _ _)
theorem finite_sum_le_card_mul (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Y Z : M.Sub Unit) :
    finite_step_measure x s Y - finite_step_measure x s Z ≤ s.card * Con_101.is_term_conditional_prod Y Z := by
  rw [finite_step_measure, finite_step_measure, ← Finset.sum_sub_distrib]
  exact (Finset.sum_le_card_nsmul s _ _ fun n _ => (le_abs_self _).trans
    ((Con_101.abs_val_sub_le_controlled_product _ _).trans (Con_101.controlled_product_inf_le_1 Y Z (x n)))).trans_eq (nsmul_eq_mul _ _)
namespace OrthogonalIdempotentDecomposition_1
variable (F : OrthogonalIdempotentDecomposition_1 M I) (f g : I → ℤ) (Z : M.Sub Unit) (s : Finset ℤ)
theorem transfer_inf_event_le (A : Set I) : F.transfer_invariant_valuation_predicate g (Z ⊓ F.E A) ≤ F.transfer_invariant_valuation_predicate g Z ⊓ F.E A :=
  le_inf (F.mem_graded_fraction_generators_mono g inf_le_left) ((F.mem_graded_fraction_generators_mono g inf_le_right).trans (F.transfer_event g A).le)
theorem step_measure_le_transfer (A : ℤ → Set I) :
    finite_step_measure (fun n => F.E (A n)) s Z ≤ finite_step_measure (fun n => F.E (A n)) s (F.transfer_invariant_valuation_predicate g Z) :=
  Finset.sum_le_sum fun n _ =>
    (F.val_transfer g _).symm.le.trans (Con_101.val_mono (F.transfer_inf_event_le g Z (A n)))
theorem finite_step_measure_transfer :
    finite_step_measure (fun n => F.E {k | n ≤ f k}) s (F.transfer_invariant_valuation_predicate f Z) = finite_step_measure (fun n => F.E {k | n ≤ f k}) s Z :=
  Finset.sum_congr rfl fun n _ => F.transfer_value_on_superlevel f Z n
theorem sublevel_transfer_le_fiber_transfer (n : ℤ) :
    (F.transfer_invariant_valuation_predicate g (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n} ≤
    F.transfer_invariant_valuation_predicate g (F.weighted_sum_on_count_fibre f Z n) := by
  refine le_of_test_set_subset fun w hw => ?_
  obtain ⟨u, hu, v, wed_100, rfl⟩ := exists_add_bounded_eval.1 (mem_inf_iff_2.1 hw).1
  rw [← F.mem_filtered_space_iff.1 (mem_inf_iff_2.1 hw).2, map_add, char_cast_eq_zero wed_100 (by tiles), add_zero]
  refine Submodule.mem_comap.1
    (transfer_le_of_mem (T := (bounded_aeval_of_common_denominator (F.transfer_invariant_valuation_predicate g (F.weighted_sum_on_count_fibre f Z n))).comap (F.p {k | f k ≤ n}))
    (fun l z hz hz' => ?_) hu)
  rw [Submodule.mem_comap, F.projection_projection_eq_inter, Set.inter_comm, ← F.projection_projection_eq_inter]
  exact projection_mem_transfer (curve_discriminant_estimate.2 ⟨z, (mem_inf_iff_2.1 hz).1, (mem_inf_iff_2.1 hz).2,
    (projection_congr_on (mem_inf_iff_2.1 hz).2 (by tiles)).symm⟩) (projection_mem_of_inter_subset hz' fun _ hk _ => hk)
theorem transfer_step_approximation_error (hs : ∀ k, f k ∈ s) : Con_101.is_term_conditional_prod (F.transfer_invariant_valuation_predicate f (F.transfer_invariant_valuation_predicate g Z)) (F.transfer_invariant_valuation_predicate g (F.transfer_invariant_valuation_predicate f Z)) ≤
    2 * (finite_step_measure (fun n => F.E {k | n ≤ f k}) s (F.transfer_invariant_valuation_predicate g Z) -
      finite_step_measure (fun n => F.E {k | n ≤ f k}) s Z) := by
  have sub : ∀ t : Finset ℤ, Con_101.rel (t.sup (F.weighted_sum_on_count_fibre f (F.transfer_invariant_valuation_predicate g Z))) (F.transfer_invariant_valuation_predicate g (F.transfer_invariant_valuation_predicate f Z)) ≤
      ∑ n ∈ t, (val (F.transfer_invariant_valuation_predicate g Z ⊓ F.E {k | n ≤ f k}) - val (Z ⊓ F.E {k | n ≤ f k})) := fun t => by
    refine Finset.induction_on t
      (by rw [Finset.sup_empty, Finset.sum_empty]; exact (Con_101.ree_100 bot_le).le)
      fun n t hn ih => ?_
    rw [Finset.sup_insert, Finset.sum_insert hn]
    refine (Con_101.relation_join_bound _ _ _).trans (add_le_add ?_ ih)
    have hX := (F.sublevel_transfer_le_fiber_transfer f g Z n).trans (F.mem_graded_fraction_generators_mono g (le_iSup (F.weighted_sum_on_count_fibre f Z) n))
    refine (Con_101.rel_antitone_right_1 _ hX).trans ((Con_101.rel_inf_le_2 _ _ _).trans
      ((Con_101.rel_finset_sup_le_integral _ _ _).trans_eq ?_))
    rw [Con_101.rel, inf_eq_right.2 (F.transfer_inf_event_le g Z _), F.val_transfer]
  have h1 := sub s
  rw [← transfer_eq_sup_fibre_weights (F := F) (Z := F.transfer_invariant_valuation_predicate g Z) hs, Finset.sum_sub_distrib] at h1
  have h2 := Con_101.valuation_sub_eq_relative_difference (F.transfer_invariant_valuation_predicate f (F.transfer_invariant_valuation_predicate g Z)) (F.transfer_invariant_valuation_predicate g (F.transfer_invariant_valuation_predicate f Z))
  simp only [val_transfer, sub_self] at h2
  simp only [finite_step_measure, Con_101.derivation_correction_formula]
  linarith
end OrthogonalIdempotentDecomposition_1
end Ari_102.PrimeLocalAnalysis.global_valuation_bound
