module

public import P.MultiplierEqMinorCriterion_M90576
public import P.UniformTestBounds_M18542
public import P.MemBotOfEmptyVariables_M47759

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.global_valuation_bound
open MetricCone weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} {I : Type} [Fintype I]

def bounded_aeval_of_common_denominator (S : M.Sub Unit) : Submodule K M.W := S.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem mem_unit_submodule_iff {S : M.Sub Unit} {w : M.W} : w ∈ bounded_aeval_of_common_denominator S ↔ (fun _ : Unit => w) ∈ S.1 := Iff.rfl
theorem le_of_test_set_subset {S T : M.Sub Unit} (h : ∀ w ∈ bounded_aeval_of_common_denominator S, w ∈ bounded_aeval_of_common_denominator T) : S ≤ T := fun x hx => h (x ()) hx
theorem complexity_bound_mono {S T : M.Sub Unit} (h : S ≤ T) {w : M.W} (hw : w ∈ bounded_aeval_of_common_denominator S) : w ∈ bounded_aeval_of_common_denominator T := h hw
theorem mem_top_evaluation (w : M.W) : w ∈ bounded_aeval_of_common_denominator (⊤ : M.Sub Unit) := trivial
theorem mem_bot_iff_eq_zero_1 {w : M.W} : w ∈ bounded_aeval_of_common_denominator (⊥ : M.Sub Unit) ↔ w = 0 :=
  ⟨fun h => congrFun (int_102.Sub.mem_bot_of_empty_variables.1 h) (), fun h => int_102.Sub.mem_bot_of_empty_variables.2 (funext fun _ => h)⟩
theorem mem_inf_iff_2 {S T : M.Sub Unit} {w : M.W} : w ∈ bounded_aeval_of_common_denominator (S ⊓ T) ↔ w ∈ bounded_aeval_of_common_denominator S ∧ w ∈ bounded_aeval_of_common_denominator T := Iff.rfl
theorem exists_add_bounded_eval {S T : M.Sub Unit} {w : M.W} : w ∈ bounded_aeval_of_common_denominator (S ⊔ T) ↔ ∃ u ∈ bounded_aeval_of_common_denominator S, ∃ v ∈ bounded_aeval_of_common_denominator T, u + v = w := by
  refine ⟨fun h => ?_, fun ⟨u, hu, v, wed_100, e⟩ => int_102.Sub.mem_adjoin_inv_iff_mul_pow_mem.2 ⟨_, hu, _, wed_100, funext fun _ => e⟩⟩
  obtain ⟨u, hu, v, wed_100, e⟩ := int_102.Sub.mem_adjoin_inv_iff_mul_pow_mem.1 h
  exact ⟨u (), hu, v (), wed_100, congrFun e ()⟩
theorem common_denominator_sup_le {J : Type} {s : Finset J} {A : J → M.Sub Unit} {T : Submodule K M.W}
    (h : ∀ j ∈ s, bounded_aeval_of_common_denominator (A j) ≤ T) : bounded_aeval_of_common_denominator (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S => bounded_aeval_of_common_denominator S ≤ T) (fun w hw => ?_) (fun S hS S' hS' w hw => ?_) h
  · rw [mem_bot_iff_eq_zero_1.1 hw]; exact T.zero_mem
  · obtain ⟨u, hu, v, wed_100, rfl⟩ := exists_add_bounded_eval.1 hw
    exact T.add_mem (hS hu) (hS' wed_100)
theorem submodule_sum_unit (S : M.Sub Unit) : deriv_eq_sum_of_weighted_sum (fun _ : Unit => S) = S :=
  int_102.Sub.ext fun x => (mem_coordinate_product_iff _ x).trans ⟨fun h => h (), fun h _ => h⟩
theorem mem_transformed_top_iff_fixed {u : M.toint_102.admissible_endomorphisms} (hu : u * u = u) {w : M.W} :
    w ∈ bounded_aeval_of_common_denominator (int_102.Sub.transform_submodule u ⊤) ↔ u.1 w = w := by
  have idem : ∀ w, u.1 (u.1 w) = u.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hu) w
  refine ⟨?_, fun h => ⟨fun _ => w, trivial, funext fun _ => h⟩⟩
  rintro ⟨x, -, e⟩
  rw [← show u.1 (x ()) = w from congrFun e (), idem]

macro "tiles" : tactic => `(tactic| (intros; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
  Set.mem_univ, Pi.neg_apply, true_and] at *; omega))

structure OrthogonalIdempotentDecomposition_1 (M : Fin_101.{0} K) (I : Type) [Fintype I] where
  pr : I → M.toint_102.admissible_endomorphisms
  idem : ∀ k, pr k * pr k = pr k
  ske_100 : ∀ k l, k ≠ l → pr k * pr l = 0
  sum : ∑ k, pr k = 1

namespace OrthogonalIdempotentDecomposition_1
variable (F : OrthogonalIdempotentDecomposition_1 M I) {A B : Set I} {w : M.W}
open Classical in
def P (A : Set I) : M.toint_102.admissible_endomorphisms := ∑ k, if k ∈ A then F.pr k else 0
def p (A : Set I) : M.W →ₗ[K] M.W := (F.P A).1
def E (A : Set I) : M.Sub Unit := int_102.Sub.transform_submodule (F.P A) ⊤

theorem sum_compl_coordinates_mul_nonneg (A B : Set I) : F.P A * F.P B = F.P (A ∩ B) := by
  classical
  simp only [P, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun l _ hl => by split_ifs <;> simp [F.ske_100 k l hl.symm]) (by simp)]
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB, F.idem]
theorem prob_univ : F.P Set.univ = 1 := by simp [P, F.sum]
theorem prob_empty : F.P ∅ = 0 := by simp [P]
theorem measure_inter_add_compl (A B : Set I) : F.P (A ∩ B) + F.P (A ∩ Bᶜ) = F.P A := by
  simp only [P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB]
theorem sum_measure_fibers {J : Type} (h : I → J) (s : Finset J) (A : Set I) :
    ∑ m ∈ s, F.P (A ∩ {k | h k = m}) = F.P (A ∩ {k | h k ∈ s}) := by
  classical
  simp only [P]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hA : k ∈ A <;> simp [hA]

theorem projection_projection_eq_inter (A B : Set I) (w : M.W) : F.p A (F.p B w) = F.p (A ∩ B) w :=
  LinearMap.congr_fun (congrArg Subtype.val (F.sum_compl_coordinates_mul_nonneg A B)) w
theorem projection_univ (w : M.W) : F.p Set.univ w = w := by rw [p, prob_univ]; rfl
theorem prob_empty_1 (w : M.W) : F.p ∅ w = 0 := by rw [p, prob_empty]; rfl
theorem prob_inter_add_inter_compl (A B : Set I) (w : M.W) : F.p (A ∩ B) w + F.p (A ∩ Bᶜ) w = F.p A w :=
  LinearMap.congr_fun (congrArg Subtype.val (F.measure_inter_add_compl A B)) w
theorem sum_fiber_projections {J : Type} [DecidableEq J] (h : I → J) (A : Set I) (w : M.W) :
    ∑ m ∈ Finset.univ.image h, F.p (A ∩ {k | h k = m}) w = F.p A w := by
  have := LinearMap.congr_fun (congrArg Subtype.val (F.sum_measure_fibers h (Finset.univ.image h) A)) w
  simpa [p] using this
theorem mem_filtered_space_iff : w ∈ bounded_aeval_of_common_denominator (F.E A) ↔ F.p A w = w := mem_transformed_top_iff_fixed (by rw [sum_compl_coordinates_mul_nonneg, Set.inter_self])
theorem projection_mem_bound (A : Set I) (w : M.W) : F.p A w ∈ bounded_aeval_of_common_denominator (F.E A) := by rw [mem_filtered_space_iff, projection_projection_eq_inter, Set.inter_self]
variable {F}
theorem projection_congr_on (hw : w ∈ bounded_aeval_of_common_denominator (F.E A)) {B B' : Set I} (h : ∀ k ∈ A, k ∈ B ↔ k ∈ B') : F.p B w = F.p B' w := by
  rw [← F.mem_filtered_space_iff.1 hw, projection_projection_eq_inter, projection_projection_eq_inter]
  congr 2
  ext k
  exact and_congr_left (h k)
theorem char_cast_eq_zero (hw : w ∈ bounded_aeval_of_common_denominator (F.E A)) (h : ∀ k ∈ A, k ∉ B) : F.p B w = 0 :=
  (projection_congr_on hw fun k hk => iff_of_false (h k hk) (Set.notMem_empty k)).trans (F.prob_empty_1 w)
theorem projection_eq_self_of_subset (hw : w ∈ bounded_aeval_of_common_denominator (F.E A)) (h : ∀ k ∈ A, k ∈ B) : F.p B w = w :=
  (projection_congr_on hw fun k hk => iff_of_true (h k hk) hk).trans (F.mem_filtered_space_iff.1 hw)
theorem bound_mono_right (h : A ⊆ B) : F.E A ≤ F.E B := le_of_test_set_subset fun _ hw => F.mem_filtered_space_iff.2 (projection_eq_self_of_subset hw h)
theorem projection_mem_of_inter_subset (hw : w ∈ bounded_aeval_of_common_denominator (F.E A)) {B C : Set I} (h : ∀ k ∈ A, k ∈ B → k ∈ C) : F.p B w ∈ bounded_aeval_of_common_denominator (F.E C) := by
  rw [← F.mem_filtered_space_iff.1 hw, projection_projection_eq_inter]
  exact complexity_bound_mono (bound_mono_right fun _ hl => h _ hl.2 hl.1) (F.projection_mem_bound _ w)
theorem mem_of_projection_zero_of_diff_subset (hw : w ∈ bounded_aeval_of_common_denominator (F.E A)) (h0 : F.p B w = 0) {C : Set I} (h : ∀ k ∈ A, k ∉ B → k ∈ C) :
    w ∈ bounded_aeval_of_common_denominator (F.E C) := by
  have e := F.prob_inter_add_inter_compl Set.univ B w
  rw [Set.univ_inter, Set.univ_inter, h0, zero_add, projection_univ] at e
  exact e ▸ projection_mem_of_inter_subset hw h
variable (F)
theorem universal_submodule_eq_top : F.E Set.univ = ⊤ := top_unique (le_of_test_set_subset fun w _ => F.mem_filtered_space_iff.2 (F.projection_univ w))
theorem projection_empty : F.E ∅ = ⊥ := bot_unique (le_of_test_set_subset fun w hw => mem_bot_iff_eq_zero_1.2 ((F.mem_filtered_space_iff.1 hw).symm.trans (F.prob_empty_1 w)))
theorem intersection_maps_to_infimum (A B : Set I) : F.E (A ∩ B) = F.E A ⊓ F.E B :=
  le_antisymm (le_inf (bound_mono_right Set.inter_subset_left) (bound_mono_right Set.inter_subset_right))
    (le_of_test_set_subset fun w hw => by rw [mem_filtered_space_iff, ← projection_projection_eq_inter, F.mem_filtered_space_iff.1 hw.2, F.mem_filtered_space_iff.1 hw.1])
theorem event_union_eq_sup (A B : Set I) : F.E (A ∪ B) = F.E A ⊔ F.E B := by
  refine le_antisymm (le_of_test_set_subset fun w hw => ?_)
    (sup_le (bound_mono_right Set.subset_union_left) (bound_mono_right Set.subset_union_right))
  refine exists_add_bounded_eval.2 ⟨_, projection_mem_of_inter_subset hw (B := Set.univ ∩ A) fun k _ h => h.2,
    _, projection_mem_of_inter_subset hw (B := Set.univ ∩ Aᶜ) fun k hk h => hk.resolve_left h.2, ?_⟩
  rw [prob_inter_add_inter_compl, projection_univ]
theorem projection_eq_top_of_forall_mem (h : ∀ k, k ∈ A) : F.E A = ⊤ := by rw [Set.eq_univ_of_forall h, universal_submodule_eq_top]
theorem subspace_eq_bot_of_empty (h : ∀ k, k ∉ A) : F.E A = ⊥ := by rw [Set.eq_empty_of_forall_notMem h, projection_empty]
theorem is_compl_projection_compl (A : Set I) : IsCompl (F.E A) (F.E Aᶜ) :=
  ⟨disjoint_iff.2 (by rw [← intersection_maps_to_infimum, Set.inter_compl_self, projection_empty]),
    codisjoint_iff.2 (by rw [← event_union_eq_sup, Set.union_compl_self, universal_submodule_eq_top])⟩
theorem complement_lattice_configuration (A B : Set I) : finite_lattice_configuration (F.E A) (F.E Aᶜ) (F.E B) := by
  rw [finite_lattice_configuration, ← intersection_maps_to_infimum, ← intersection_maps_to_infimum, ← event_union_eq_sup, Set.inter_union_compl]
theorem val_projection_union_le (A B : Set I) : val (F.E (A ∪ B)) ≤ val (F.E A) + val (F.E B) := by
  rw [event_union_eq_sup]
  linarith [Con_101.sym_101 (F.E A) (F.E B), CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one (F.E A ⊓ F.E B)]
theorem val_projection_diff_of_subset (h : B ⊆ A) : val (F.E (A ∩ Bᶜ)) = val (F.E A) - val (F.E B) := by
  have := Con_101.sym_101 (F.E (A ∩ Bᶜ)) (F.E B)
  rw [← event_union_eq_sup, ← intersection_maps_to_infimum, F.subspace_eq_bot_of_empty (A := _ ∩ B) (fun k hk => hk.1.2 hk.2), CompleteValuedLattice.val_bot,
    show A ∩ Bᶜ ∪ B = A by ext k; have := @h k; simp; tauto] at this
  linarith
theorem error_le_of_box_approximation {S : M.Sub Unit} (h : ∀ k ∈ A, F.E {k} ≤ S) : F.E A ≤ S := by
  classical
  refine le_of_test_set_subset fun w hw => ?_
  rw [← F.mem_filtered_space_iff.1 hw, ← F.sum_fiber_projections id]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : k ∈ A
  · exact complexity_bound_mono ((bound_mono_right fun l hl => hl.2).trans (h k hk)) (F.projection_mem_bound _ w)
  · rw [Set.eq_empty_of_forall_notMem (s := A ∩ {l | id l = k}) fun l hl => hk ((show l = k from hl.2) ▸ hl.1), prob_empty_1]
    exact Submodule.zero_mem _

def SubmoduleLimitModel (c : weighted_atlas_transform.CoreHypotheses M) (f : I → ℤ) : Prop :=
  ∀ a : ℝ, c.z.step a = F.E {k | a ≤ f k} ∧ c.z'.step a = F.E {k | a ≤ -f k}

theorem complete_filtration_of_bounded_weights {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : IsCompleteFiltration fun a : ℝ => F.E {k | a ≤ f k} := by
  refine IsCompleteFiltration.complete_filtration_of_local_constancy (fun a b h => bound_mono_right fun k hk => h.trans hk) (fun a => ?_) ⟨-R, F.projection_eq_top_of_forall_mem fun k => ?_⟩
    ⟨R + 1, F.subspace_eq_bot_of_empty fun k hk => ?_⟩
  · refine ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => congrArg F.E (Set.ext fun k => ?_)⟩
    have : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    simp only [Set.mem_ofPred_eq, ← Int.ceil_le, this]
  · exact_mod_cast (abs_le.1 (hf k)).1
  · have : (R : ℤ) + 1 ≤ f k := by exact_mod_cast hk
    linarith [(abs_le.1 (hf k)).2]
theorem bounded_filtration_of_uniform_bound {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : is_bounded_integral_filtration (F.complete_filtration_of_bounded_weights hf).adjoint_sub_eq_smul_imaginary_unit R := by
  refine ⟨fun a => congrArg F.E (Set.ext fun k => ?_), F.projection_eq_top_of_forall_mem fun k => ?_, F.subspace_eq_bot_of_empty fun k hk => ?_⟩
  · simp only [Set.mem_ofPred_eq, Int.cast_le, Int.ceil_le]
  · exact_mod_cast (abs_le.1 (hf k)).1
  · have : (R : ℤ) + 1 ≤ f k := by exact_mod_cast hk
    linarith [(abs_le.1 (hf k)).2]
theorem differential_cover_transform {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : ∃ c : weighted_atlas_transform.CoreHypotheses M, c.R = R ∧ F.SubmoduleLimitModel c f := by
  have hf' : ∀ k, |(-f) k| ≤ R := fun k => by simpa using hf k
  refine ⟨⟨_, (F.complete_filtration_of_bounded_weights hf').adjoint_sub_eq_smul_imaginary_unit, R, ?_, F.bounded_filtration_of_uniform_bound hf⟩, rfl, fun a => ⟨rfl, by simp⟩⟩
  refine Mri_100.ext (funext fun a => ?_)
  rw [((F.bounded_filtration_of_uniform_bound hf).box (F.bounded_filtration_of_uniform_bound hf')).1, (F.bounded_filtration_of_uniform_bound hf).sum_step_eq_finset_sup (F.bounded_filtration_of_uniform_bound hf'),
    Mri_100.zero_step]
  simp only [IsCompleteFiltration.step_eq_1, ← intersection_maps_to_infimum]
  split_ifs with ha
  · refine top_unique (F.universal_submodule_eq_top ▸ F.error_le_of_box_approximation fun k _ => le_iSup_of_le (f k) (bound_mono_right ?_))
    rintro l rfl
    have : ⌈a⌉ ≤ 0 := Int.ceil_le.2 (by simpa using ha)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_le, Pi.neg_apply]
    omega
  · refine bot_unique (iSup_le fun n => (F.subspace_eq_bot_of_empty fun k hk => ?_).le)
    have : 0 < ⌈a⌉ := Int.ceil_pos.2 (not_le.1 ha)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_le, Pi.neg_apply] at hk
    omega
theorem exists_lipschitz_remainder (f : I → ℤ) : ∃ R : ℕ, ∀ k, |f k| ≤ R := by
  obtain ⟨b, hb⟩ := (Set.finite_range fun k => (f k).natAbs).bddAbove
  exact ⟨b, fun k => by rw [← Int.natCast_natAbs]; exact_mod_cast hb ⟨k, rfl⟩⟩
theorem exists_submodule_limit_model_2 (f : I → ℤ) : ∃ c : weighted_atlas_transform.CoreHypotheses M, F.SubmoduleLimitModel c f :=
  (exists_lipschitz_remainder f).elim fun _ h => (F.differential_cover_transform h).imp fun _ => And.right
end OrthogonalIdempotentDecomposition_1
end Ari_102.PrimeLocalAnalysis.global_valuation_bound
