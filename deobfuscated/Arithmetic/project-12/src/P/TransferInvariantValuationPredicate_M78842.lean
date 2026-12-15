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
  simp only [(hc n).1, Int.cast_le]
theorem SubmoduleLimitModel.step_neg_eq_sublevel {c : weighted_atlas_transform.CoreHypotheses M} (hc : F.SubmoduleLimitModel c f) (n : ℤ) : c.z'.step (-n) = F.E {k | f k ≤ n} := by
  simp only [(hc (-n)).2, neg_le_neg_iff, Int.cast_le]
theorem SubmoduleLimitModel.submodule_value_eq_limit {c : weighted_atlas_transform.CoreHypotheses M} (hc : F.SubmoduleLimitModel c f) (Z : M.Sub Unit) : c.submodule_value_eq_limit Unit Z = F.transfer_invariant_valuation_predicate f Z := by
  refine iSup_congr fun n => ?_
  rw [submodule_sum_unit, submodule_sum_unit, submodule_sum_unit, hc.con_101, hc.step_neg_eq_sublevel, ← Int.cast_one, ← Int.cast_add, hc.con_101]
  rfl
theorem SubmoduleLimitModel.eq {c c' : weighted_atlas_transform.CoreHypotheses M} (hc : F.SubmoduleLimitModel c f) (hc' : F.SubmoduleLimitModel c' f) : c'.z = c.z ∧ c'.z' = c.z' :=
  ⟨Mri_100.ext (funext fun a => (hc' a).1.trans (hc a).1.symm), Mri_100.ext (funext fun a => (hc' a).2.trans (hc a).2.symm)⟩
variable (F)
theorem mem_graded_fraction_generators_mono (f : I → ℤ) : Monotone (F.transfer_invariant_valuation_predicate f) := by
  obtain ⟨c, hc⟩ := F.exists_submodule_limit_model_2 f
  simpa only [← funext hc.submodule_value_eq_limit] using c.monotone_submodule_value Unit
theorem val_transfer (f : I → ℤ) (Z : M.Sub Unit) : val (F.transfer_invariant_valuation_predicate f Z) = val Z := by
  obtain ⟨c, hc⟩ := F.exists_submodule_limit_model_2 f
  exact hc.submodule_value_eq_limit Z ▸ c.limit_submodule_measure_eq Unit Z
theorem controlled_product_transfer_le (f : I → ℤ) (Y Z : M.Sub Unit) : Con_101.is_term_conditional_prod (F.transfer_invariant_valuation_predicate f Y) (F.transfer_invariant_valuation_predicate f Z) ≤ Con_101.is_term_conditional_prod Y Z :=
  Con_101.controlled_product_le_of_monotone_val_preserving (F.mem_graded_fraction_generators_mono f) (F.val_transfer f) Y Z

theorem filtration_eq_of_compl_steps {c c' : weighted_atlas_transform.CoreHypotheses M} (hc : F.SubmoduleLimitModel c f) (hc' : F.SubmoduleLimitModel c' g) (hB : ∀ k ∉ B, f k = g k) (X : SaturatedSiegelFamilyData M)
    {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) : Con_101.is_term_conditional_prod (X.matrix_action_value γ c) (X.matrix_action_value γ c') ≤ 4 * val (F.E B) := by
  have sp : ∀ C, finite_lattice_configuration (F.E Bᶜ) (F.E B) (F.E C) := fun C => by simpa using F.complement_lattice_configuration Bᶜ C
  refine SaturatedSiegelFamilyData.filtration_eq_of_compl_steps hγ X c c' (F.is_compl_projection_compl B).symm (fun a => ?_) fun a => ?_
  · rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
    exact ⟨sp _, sp _, sp _, sp _⟩
  · rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
    simp only [← intersection_maps_to_infimum]
    constructor <;> exact congrArg F.E (Set.ext fun k => and_congr_left fun hk => by simp [hB k hk])
theorem transfer_relation_le_four_mul_value (hB : ∀ k ∉ B, f k = g k) (Z : M.Sub Unit) :
    Con_101.is_term_conditional_prod (F.transfer_invariant_valuation_predicate f Z) (F.transfer_invariant_valuation_predicate g Z) ≤ 4 * val (F.E B) := by
  obtain ⟨c, hc⟩ := F.exists_submodule_limit_model_2 f
  obtain ⟨c', hc'⟩ := F.exists_submodule_limit_model_2 g
  have one : (1 : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simp
  simpa only [SaturatedSiegelFamilyData.constant_model_value_of_det_ne_zero one, hc.submodule_value_eq_limit, hc'.submodule_value_eq_limit] using F.filtration_eq_of_compl_steps hc hc' hB (SaturatedSiegelFamilyData.const Z) one

variable {F}
theorem curve_discriminant_estimate {n : ℤ} {y : M.W} :
    y ∈ bounded_aeval_of_common_denominator (F.weighted_sum_on_count_fibre f Z n) ↔ ∃ z ∈ bounded_aeval_of_common_denominator Z, z ∈ bounded_aeval_of_common_denominator (F.E {k | n ≤ f k}) ∧ F.p {k | f k = n} z = y := by
  constructor
  · rintro ⟨hy, hy'⟩
    obtain ⟨z, ⟨hz, hz'⟩, v, wed_100, e⟩ := exists_add_bounded_eval.1 hy
    refine ⟨z, hz, hz', ?_⟩
    have h₁ : F.p {k | f k ≤ n} y = y := F.mem_filtered_space_iff.1 hy'
    rw [← h₁, ← e, map_add, char_cast_eq_zero wed_100 (B := {k | f k ≤ n}) (by tiles), add_zero]
    exact projection_congr_on hz' fun k hk => ⟨le_of_eq, fun h => le_antisymm h hk⟩
  · rintro ⟨z, hz, hz', rfl⟩
    refine ⟨exists_add_bounded_eval.2 ⟨z, ⟨hz, hz'⟩, -F.p (Set.univ ∩ {k | f k = n}ᶜ) z, Submodule.neg_mem _
      (projection_mem_of_inter_subset hz' fun k hk h => lt_of_le_of_ne hk (Ne.symm h.2)), ?_⟩, projection_mem_of_inter_subset hz' fun k _ h => le_of_eq h⟩
    have := F.prob_inter_add_inter_compl Set.univ {k | f k = n} z
    rw [Set.univ_inter, projection_univ] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
theorem projection_mem_transfer {n : ℤ} {z : M.W} (hz : z ∈ bounded_aeval_of_common_denominator Z) (hz' : z ∈ bounded_aeval_of_common_denominator (F.E {k | n ≤ f k})) :
    F.p {k | f k = n} z ∈ bounded_aeval_of_common_denominator (F.transfer_invariant_valuation_predicate f Z) := complexity_bound_mono (le_iSup (F.weighted_sum_on_count_fibre f Z) n) (curve_discriminant_estimate.2 ⟨z, hz, hz', rfl⟩)
theorem transfer_eq_sup_fibre_weights {s : Finset ℤ} (hs : ∀ k, f k ∈ s) : F.transfer_invariant_valuation_predicate f Z = s.sup (F.weighted_sum_on_count_fibre f Z) := by
  refine le_antisymm (iSup_le fun n => ?_) (Finset.sup_le fun n _ => le_iSup (F.weighted_sum_on_count_fibre f Z) n)
  by_cases hn : n ∈ s
  · exact Finset.le_sup hn
  · refine le_of_test_set_subset fun y hy => ?_
    obtain ⟨z, -, hz, rfl⟩ := curve_discriminant_estimate.1 hy
    rw [char_cast_eq_zero hz (B := {k | f k = n}) fun k _ h => hn ((show f k = n from h) ▸ hs k)]
    exact Submodule.zero_mem _
theorem transfer_le_of_mem {T : Submodule K M.W}
    (H : ∀ n, ∀ z ∈ bounded_aeval_of_common_denominator Z, z ∈ bounded_aeval_of_common_denominator (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ T) : bounded_aeval_of_common_denominator (F.transfer_invariant_valuation_predicate f Z) ≤ T := by
  rw [transfer_eq_sup_fibre_weights (s := Finset.univ.image f) fun k => Finset.mem_image_of_mem f (Finset.mem_univ k)]
  refine common_denominator_sup_le fun n _ y hy => ?_
  obtain ⟨z, hz, hz', rfl⟩ := curve_discriminant_estimate.1 hy
  exact H n z hz hz'
theorem transfer_bound_of_fiber_sums {T : M.Sub Unit}
    (H : ∀ n, ∀ z ∈ bounded_aeval_of_common_denominator Z, z ∈ bounded_aeval_of_common_denominator (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ bounded_aeval_of_common_denominator T) : F.transfer_invariant_valuation_predicate f Z ≤ T :=
  le_of_test_set_subset fun _ hw => transfer_le_of_mem H hw
theorem transfer_le_of_fibre_bounds {T : M.Sub Unit} (int_109 : F.reindexed_fiber_set h Z) (H : ∀ k₀, ∀ z ∈ bounded_aeval_of_common_denominator Z,
    z ∈ bounded_aeval_of_common_denominator (F.E {k | f k₀ ≤ f k ∧ h k = h k₀}) → F.p {k | f k = f k₀} z ∈ bounded_aeval_of_common_denominator T) : F.transfer_invariant_valuation_predicate f Z ≤ T := by
  refine transfer_bound_of_fiber_sums fun n z hz hz' => ?_
  rw [← F.sum_fiber_projections h]
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases hk : ∃ k₀, f k₀ = n ∧ h k₀ = m
  · obtain ⟨k₀, rfl, rfl⟩ := hk
    rw [← projection_projection_eq_inter]
    exact H k₀ _ (int_109 _ z hz) (projection_mem_of_inter_subset hz' fun k hk hk' => ⟨hk, hk'⟩)
  · rw [char_cast_eq_zero hz' (B := {k | f k = n} ∩ {k | h k = m}) fun k _ hk' => hk ⟨k, hk'⟩]
    exact Submodule.zero_mem _

theorem fiber_neg_transfer (F : OrthogonalIdempotentDecomposition_1 M I) (f : I → ℤ) (Z : M.Sub Unit) : F.reindexed_fiber_set f (F.transfer_invariant_valuation_predicate (-f) Z) := by
  intro m w hw
  refine transfer_le_of_mem (T := (bounded_aeval_of_common_denominator (F.transfer_invariant_valuation_predicate (-f) Z)).comap (F.p {k | f k = m})) (fun n z hz hz' => ?_) hw
  rw [Submodule.mem_comap]
  by_cases hn : n = -m
  · rw [projection_eq_self_of_subset (F.projection_mem_bound _ z) (B := {k | f k = m}) (by tiles)]
    exact projection_mem_transfer hz hz'
  · rw [char_cast_eq_zero (F.projection_mem_bound _ z) (B := {k | f k = m}) (by tiles)]
    exact Submodule.zero_mem _
theorem transfer_event (F : OrthogonalIdempotentDecomposition_1 M I) (f : I → ℤ) (A : Set I) : F.transfer_invariant_valuation_predicate f (F.E A) = F.E A :=
  Con_101.eq_of_le_of_val_ge (transfer_bound_of_fiber_sums fun _ _ hz _ => projection_mem_of_inter_subset hz fun _ hk _ => hk) (F.val_transfer f _).ge
theorem transfer_value_on_superlevel (F : OrthogonalIdempotentDecomposition_1 M I) (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) :
    val (F.transfer_invariant_valuation_predicate f Z ⊓ F.E {k | n ≤ f k}) = val (Z ⊓ F.E {k | n ≤ f k}) := by
  rw [← F.val_transfer f (Z ⊓ _)]
  congr 1
  refine le_antisymm (le_of_test_set_subset fun w hw => ?_)
    (le_inf (F.mem_graded_fraction_generators_mono f inf_le_left) ((F.mem_graded_fraction_generators_mono f inf_le_right).trans (F.transfer_event f _).le))
  rw [← F.mem_filtered_space_iff.1 hw.2]
  refine transfer_le_of_mem (T := (bounded_aeval_of_common_denominator (F.transfer_invariant_valuation_predicate f (Z ⊓ _))).comap (F.p {k | n ≤ f k})) (fun l z hz hz' => ?_) hw.1
  rw [Submodule.mem_comap]
  by_cases hl : n ≤ l
  · rw [projection_eq_self_of_subset (F.projection_mem_bound _ z) (B := {k | n ≤ f k}) (by tiles)]
    exact projection_mem_transfer ⟨hz, complexity_bound_mono (bound_mono_right fun k hk => hl.trans hk) hz'⟩ hz'
  · rw [char_cast_eq_zero (F.projection_mem_bound _ z) (B := {k | n ≤ f k}) (by tiles)]
    exact Submodule.zero_mem _

theorem transfer_congr (int_109 : F.reindexed_fiber_set h Z) (H : ∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) : F.transfer_invariant_valuation_predicate f Z = F.transfer_invariant_valuation_predicate g Z := by
  refine Con_101.eq_of_le_of_val_ge (transfer_le_of_fibre_bounds int_109 fun k₀ z hz hz' => ?_) (by rw [val_transfer, val_transfer])
  rw [projection_congr_on hz' (B' := {k | g k = g k₀}) fun k hk => by
    simp only [Set.mem_ofPred_eq, le_antisymm_iff, H k k₀ hk.2, H k₀ k hk.2.symm]]
  exact projection_mem_transfer hz (complexity_bound_mono (bound_mono_right fun k hk => (H k₀ k hk.2.symm).1 hk.1) hz')
theorem transfer_invariant_predicate_comp (hY : F.reindexed_fiber_set h Y) (H : ∀ k l, h k = h l → g k ≤ g l → f k ≤ f l) : F.transfer_invariant_valuation_predicate g (F.transfer_invariant_valuation_predicate f Y) = F.transfer_invariant_valuation_predicate g Y := by
  refine (Con_101.eq_of_le_of_val_ge (transfer_le_of_fibre_bounds hY fun k₀ z hz hz' => ?_) (by rw [val_transfer, val_transfer, val_transfer])).symm
  have h₁ : F.p {k | f k = f k₀} z ∈ bounded_aeval_of_common_denominator (F.transfer_invariant_valuation_predicate f Y) :=
    projection_mem_transfer hz (complexity_bound_mono (bound_mono_right fun k hk => H k₀ k hk.2.symm hk.1) hz')
  have h₂ := projection_mem_transfer (f := g) (n := g k₀) h₁ (projection_mem_of_inter_subset hz' fun k hk _ => hk.1)
  rwa [projection_projection_eq_inter, projection_congr_on hz' (B := _ ∩ {k | f k = f k₀}) (B' := {k | g k = g k₀}) fun k hk =>
    and_iff_left_of_imp fun e => le_antisymm (H k k₀ hk.2 (le_of_eq e)) (H k₀ k hk.2.symm hk.1)] at h₂
theorem transfer_distance_le_four_mul (hY : F.reindexed_fiber_set h Y) (H : ∀ k ∉ B, ∀ l, h l = h k → g l ≤ g k → f l ≤ f k) :
    Con_101.is_term_conditional_prod (F.transfer_invariant_valuation_predicate g (F.transfer_invariant_valuation_predicate f Y)) (F.transfer_invariant_valuation_predicate g Y) ≤ 4 * val (F.E B) := by
  classical
  let s : I → Finset I := fun k => Finset.univ.filter fun l => h l = h k ∧ g l ≤ g k
  have ne : ∀ k, (s k).Nonempty := fun k => ⟨k, by simp [s]⟩
  let f' : I → ℤ := fun k => (s k).sup' (ne k) f
  have ref : ∀ k l, h k = h l → g k ≤ g l → f' k ≤ f' l := fun k l e hg =>
    Finset.sup'_mono f (fun i hi => by simp only [s, Finset.mem_filter] at *; exact ⟨hi.1, hi.2.1.trans e,
      hi.2.2.trans hg⟩) (ne k)
  rw [← transfer_invariant_predicate_comp hY ref]
  refine (F.controlled_product_transfer_le g _ _).trans (F.transfer_relation_le_four_mul_value (fun k hk => le_antisymm ?_ ?_) Y)
  · exact Finset.le_sup' f (by simp [s])
  · exact Finset.sup'_le _ _ fun l hl => by simp only [s, Finset.mem_filter] at hl; exact H k hk l hl.2.1 hl.2.2
end OrthogonalIdempotentDecomposition_1

def finite_step_measure (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : ℝ := ∑ n ∈ s, val (Z ⊓ x n)
theorem positive_part_sub_le_log_ratio (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : finite_step_measure x s Z ≤ s.card * M.paired_integrals_eq_diagonal := by
  rw [finite_step_measure]
  simpa using Finset.sum_le_card_nsmul s _ M.paired_integrals_eq_diagonal fun n _ => Con_101.val_mono (le_top (a := Z ⊓ x n))
theorem finite_sum_le_card_mul (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Y Z : M.Sub Unit) :
    finite_step_measure x s Y - finite_step_measure x s Z ≤ s.card * Con_101.is_term_conditional_prod Y Z := by
  rw [finite_step_measure, finite_step_measure, ← Finset.sum_sub_distrib]
  simpa using Finset.sum_le_card_nsmul s _ (Con_101.is_term_conditional_prod Y Z) fun n _ =>
    ((le_abs_self _).trans (Con_101.abs_val_sub_le_controlled_product _ _)).trans (Con_101.controlled_product_inf_le_1 Y Z (x n))

namespace OrthogonalIdempotentDecomposition_1
variable (F : OrthogonalIdempotentDecomposition_1 M I) (f g : I → ℤ) (Z : M.Sub Unit) (s : Finset ℤ)
theorem transfer_inf_event_le (A : Set I) : F.transfer_invariant_valuation_predicate g (Z ⊓ F.E A) ≤ F.transfer_invariant_valuation_predicate g Z ⊓ F.E A :=
  le_inf (F.mem_graded_fraction_generators_mono g inf_le_left) ((F.mem_graded_fraction_generators_mono g inf_le_right).trans (F.transfer_event g A).le)
theorem step_measure_le_transfer (A : ℤ → Set I) : finite_step_measure (fun n => F.E (A n)) s Z ≤ finite_step_measure (fun n => F.E (A n)) s (F.transfer_invariant_valuation_predicate g Z) :=
  Finset.sum_le_sum fun n _ => (F.val_transfer g _).ge.trans (Con_101.val_mono (F.transfer_inf_event_le g Z (A n)))
theorem finite_step_measure_transfer : finite_step_measure (fun n => F.E {k | n ≤ f k}) s (F.transfer_invariant_valuation_predicate f Z) = finite_step_measure (fun n => F.E {k | n ≤ f k}) s Z :=
  Finset.sum_congr rfl fun n _ => F.transfer_value_on_superlevel f Z n
theorem sublevel_transfer_le_fiber_transfer (n : ℤ) : (F.transfer_invariant_valuation_predicate g (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n} ≤
    F.transfer_invariant_valuation_predicate g (F.weighted_sum_on_count_fibre f Z n) := by
  set S := (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k} with hS
  set P := F.E {k | n < f k} with hP
  set Q := F.E {k | f k ≤ n} with hQ
  have hPQ : IsCompl P Q := by simpa only [Set.compl_ofPred, not_lt] using F.is_compl_projection_compl {k | n < f k}
  have hU : F.transfer_invariant_valuation_predicate g (S ⊓ Q) ≤ Q := (F.transfer_inf_event_le g S _).trans inf_le_right
  have h_loc_14536 : P ≤ F.transfer_invariant_valuation_predicate g S := (F.transfer_event g _).ge.trans (F.mem_graded_fraction_generators_mono g le_sup_right)
  have finite_valuation_estimate_1 : ∀ U ≤ Q, val (U ⊔ P) = val U + val P := fun U hU => by
    have := Con_101.sym_101 U P
    rwa [(hPQ.disjoint.mono_right hU).symm.eq_bot, CompleteValuedLattice.val_bot, add_zero] at this
  have e : F.transfer_invariant_valuation_predicate g (S ⊓ Q) ⊔ P = F.transfer_invariant_valuation_predicate g S := by
    refine Con_101.eq_of_le_of_val_ge (sup_le (F.mem_graded_fraction_generators_mono g inf_le_left) h_loc_14536) (le_of_eq ?_)
    rw [finite_valuation_estimate_1 _ hU, val_transfer, val_transfer, ← finite_valuation_estimate_1 _ inf_le_right, sup_comm, inf_comm,
      ← sup_inf_assoc_of_le _ (show P ≤ S from le_sup_right), hPQ.sup_eq_top, top_inf_eq]
  calc _ ≤ (F.transfer_invariant_valuation_predicate g (S ⊓ Q) ⊔ P) ⊓ Q := inf_le_inf_right _ (e ▸ sup_le (F.mem_graded_fraction_generators_mono g le_sup_left) h_loc_14536)
    _ = F.transfer_invariant_valuation_predicate g (S ⊓ Q) := by rw [sup_inf_assoc_of_le _ hU, hPQ.inf_eq_bot, sup_bot_eq]
theorem transfer_step_approximation_error (hs : ∀ k, f k ∈ s) : Con_101.is_term_conditional_prod (F.transfer_invariant_valuation_predicate f (F.transfer_invariant_valuation_predicate g Z)) (F.transfer_invariant_valuation_predicate g (F.transfer_invariant_valuation_predicate f Z)) ≤
    2 * (finite_step_measure (fun n => F.E {k | n ≤ f k}) s (F.transfer_invariant_valuation_predicate g Z) - finite_step_measure (fun n => F.E {k | n ≤ f k}) s Z) := by
  have wed_100 : val (F.transfer_invariant_valuation_predicate f (F.transfer_invariant_valuation_predicate g Z)) = val (F.transfer_invariant_valuation_predicate g (F.transfer_invariant_valuation_predicate f Z)) := by simp only [val_transfer]
  have h₁ := Con_101.valuation_sub_eq_relative_difference (F.transfer_invariant_valuation_predicate f (F.transfer_invariant_valuation_predicate g Z)) (F.transfer_invariant_valuation_predicate g (F.transfer_invariant_valuation_predicate f Z))
  rw [Con_101.derivation_correction_formula, show Con_101.rel (F.transfer_invariant_valuation_predicate g (F.transfer_invariant_valuation_predicate f Z)) _ = Con_101.rel _ (F.transfer_invariant_valuation_predicate g (F.transfer_invariant_valuation_predicate f Z)) by linarith, ← two_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [transfer_eq_sup_fibre_weights (f := f) (Z := F.transfer_invariant_valuation_predicate g Z) hs, finite_step_measure, finite_step_measure, ← Finset.sum_sub_distrib]
  refine (Con_101.rel_sup_le_sum_1 _ _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  refine (Con_101.rel_antitone_right_1 _ ((F.sublevel_transfer_le_fiber_transfer f g Z n).trans (F.mem_graded_fraction_generators_mono g (le_iSup (F.weighted_sum_on_count_fibre f Z) n)))).trans ?_
  refine ((Con_101.rel_inf_le_2 _ _ _).trans (Con_101.rel_finset_sup_le_integral _ _ _)).trans (le_of_eq ?_)
  rw [Con_101.rel, inf_eq_right.2 (F.transfer_inf_event_le g Z _), val_transfer]
end OrthogonalIdempotentDecomposition_1
end Ari_102.PrimeLocalAnalysis.global_valuation_bound
