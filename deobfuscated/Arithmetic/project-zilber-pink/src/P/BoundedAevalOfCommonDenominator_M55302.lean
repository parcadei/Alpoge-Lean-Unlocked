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
theorem mem_top_evaluation (w : M.W) : w ∈ bounded_aeval_of_common_denominator (⊤ : M.Sub Unit) := Submodule.mem_top
theorem mem_bot_iff_eq_zero_1 {w : M.W} : w ∈ bounded_aeval_of_common_denominator (⊥ : M.Sub Unit) ↔ w = 0 :=
  (Submodule.mem_bot K).trans ⟨fun h => congrFun h (), fun h => h ▸ rfl⟩
theorem mem_inf_iff_2 {S T : M.Sub Unit} {w : M.W} : w ∈ bounded_aeval_of_common_denominator (S ⊓ T) ↔ w ∈ bounded_aeval_of_common_denominator S ∧ w ∈ bounded_aeval_of_common_denominator T := Iff.rfl
theorem exists_add_bounded_eval {S T : M.Sub Unit} {w : M.W} :
    w ∈ bounded_aeval_of_common_denominator (S ⊔ T) ↔ ∃ u ∈ bounded_aeval_of_common_denominator S, ∃ v ∈ bounded_aeval_of_common_denominator T, u + v = w := by
  refine ⟨fun hw => ?_, fun ⟨u, hu, v, wed_100, e⟩ => Submodule.mem_sup.2 ⟨_, hu, _, wed_100, e ▸ rfl⟩⟩
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 hw
  exact ⟨y (), hy, z (), hz, congrFun e ()⟩
theorem common_denominator_sup_le {J : Type} {s : Finset J} {A : J → M.Sub Unit} {T : Submodule K M.W}
    (h : ∀ j ∈ s, bounded_aeval_of_common_denominator (A j) ≤ T) : bounded_aeval_of_common_denominator (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S : M.Sub Unit => bounded_aeval_of_common_denominator S ≤ T) ?_ ?_ h
  · intro w hw; rw [mem_bot_iff_eq_zero_1.1 hw]; exact T.zero_mem
  · intro S hS S' hS' w hw
    obtain ⟨u, hu, v, wed_100, rfl⟩ := exists_add_bounded_eval.1 hw; exact T.add_mem (hS hu) (hS' wed_100)
theorem submodule_sum_unit (S : M.Sub Unit) : deriv_eq_sum_of_weighted_sum (fun _ : Unit => S) = S :=
  int_102.Sub.ext fun x => (mem_coordinate_product_iff _ x).trans ⟨fun h => h (), fun h _ => h⟩
theorem mem_transformed_top_iff_fixed {u : M.toint_102.admissible_endomorphisms} (hu : u * u = u) {w : M.W} :
    w ∈ bounded_aeval_of_common_denominator (int_102.Sub.transform_submodule u ⊤) ↔ u.1 w = w := by
  refine ⟨fun ⟨x, _, e⟩ => ?_, fun h => ⟨fun _ => w, Submodule.mem_top, funext fun _ => h⟩⟩
  obtain rfl : u.1 (x ()) = w := congrFun e ()
  exact LinearMap.congr_fun (congrArg Subtype.val hu) _
macro "tiles" : tactic => `(tactic| (intros; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff,
  Set.mem_compl_iff, Set.mem_univ, Pi.neg_apply, true_and] at *; omega))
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
  simp only [P, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun l _ hl => by split_ifs <;> simp [F.ske_100, hl]) (by simp)]
  split_ifs <;> simp_all [F.idem]
theorem prob_univ : F.P Set.univ = 1 := by simp [P, F.sum]
theorem prob_empty : F.P ∅ = 0 := by simp [P]
theorem measure_inter_add_compl (A B : Set I) : F.P (A ∩ B) + F.P (A ∩ Bᶜ) = F.P A := by
  classical
  simp only [P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp_all
theorem sum_measure_fibers {J : Type} (h : I → J) (s : Finset J) (A : Set I) :
    ∑ m ∈ s, F.P (A ∩ {k | h k = m}) = F.P (A ∩ {k | h k ∈ s}) := by
  classical
  simp only [P]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ A <;> simp [hk, Finset.sum_ite_eq]
theorem projection_projection_eq_inter (A B : Set I) (w : M.W) : F.p A (F.p B w) = F.p (A ∩ B) w := by
  rw [p, p, p, ← sum_compl_coordinates_mul_nonneg]; rfl
theorem projection_univ (w : M.W) : F.p Set.univ w = w := by rw [p, prob_univ]; rfl
theorem prob_empty_1 (w : M.W) : F.p ∅ w = 0 := by rw [p, prob_empty]; rfl
theorem prob_inter_add_inter_compl (A B : Set I) (w : M.W) : F.p (A ∩ B) w + F.p (A ∩ Bᶜ) w = F.p A w := by
  rw [p, p, p, ← F.measure_inter_add_compl A B]; rfl
theorem sum_fiber_projections {J : Type} [DecidableEq J] (h : I → J) (A : Set I) (w : M.W) :
    ∑ m ∈ Finset.univ.image h, F.p (A ∩ {k | h k = m}) w = F.p A w := by
  have e := F.sum_measure_fibers h (Finset.univ.image h) A
  rw [show A ∩ {k | h k ∈ Finset.univ.image h} = A by ext; simp] at e
  simp only [p, ← e, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
theorem mem_filtered_space_iff : w ∈ bounded_aeval_of_common_denominator (F.E A) ↔ F.p A w = w :=
  mem_transformed_top_iff_fixed (by rw [sum_compl_coordinates_mul_nonneg, Set.inter_self])
theorem projection_mem_bound (A : Set I) (w : M.W) : F.p A w ∈ bounded_aeval_of_common_denominator (F.E A) :=
  F.mem_filtered_space_iff.2 (by rw [projection_projection_eq_inter, Set.inter_self])
variable {F}
private theorem projection_eq_inter (hw : w ∈ bounded_aeval_of_common_denominator (F.E A)) : F.p B w = F.p (B ∩ A) w := by
  rw [← F.projection_projection_eq_inter, F.mem_filtered_space_iff.1 hw]
theorem projection_congr_on (hw : w ∈ bounded_aeval_of_common_denominator (F.E A)) {B B' : Set I} (h : ∀ k ∈ A, k ∈ B ↔ k ∈ B') :
    F.p B w = F.p B' w := by
  rw [projection_eq_inter hw, projection_eq_inter (B := B') hw, show B ∩ A = B' ∩ A from Set.ext fun k =>
    ⟨fun ⟨h1, h2⟩ => ⟨(h k h2).1 h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(h k h2).2 h1, h2⟩⟩]
theorem char_cast_eq_zero (hw : w ∈ bounded_aeval_of_common_denominator (F.E A)) (h : ∀ k ∈ A, k ∉ B) : F.p B w = 0 := by
  rw [projection_congr_on hw (B' := ∅) fun k hk => iff_false_intro (h k hk), F.prob_empty_1]
theorem projection_eq_self_of_subset (hw : w ∈ bounded_aeval_of_common_denominator (F.E A)) (h : ∀ k ∈ A, k ∈ B) : F.p B w = w := by
  rw [projection_congr_on hw (B' := Set.univ) fun k hk => iff_true_intro (h k hk), F.projection_univ]
theorem bound_mono_right (h : A ⊆ B) : F.E A ≤ F.E B :=
  le_of_test_set_subset fun _ hw => F.mem_filtered_space_iff.2 (projection_eq_self_of_subset hw fun _ hk => h hk)
theorem projection_mem_of_inter_subset (hw : w ∈ bounded_aeval_of_common_denominator (F.E A)) {B C : Set I} (h : ∀ k ∈ A, k ∈ B → k ∈ C) :
    F.p B w ∈ bounded_aeval_of_common_denominator (F.E C) := by
  rw [F.mem_filtered_space_iff, F.projection_projection_eq_inter, projection_eq_inter hw, projection_eq_inter (B := B) hw, show C ∩ B ∩ A = B ∩ A from Set.ext fun k =>
    ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h k h2 h1, h1⟩, h2⟩⟩]
theorem mem_of_projection_zero_of_diff_subset (hw : w ∈ bounded_aeval_of_common_denominator (F.E A)) (h0 : F.p B w = 0) {C : Set I}
    (h : ∀ k ∈ A, k ∉ B → k ∈ C) : w ∈ bounded_aeval_of_common_denominator (F.E C) := by
  have e : F.p Bᶜ w = w := by
    have := F.prob_inter_add_inter_compl Set.univ B w
    rwa [Set.univ_inter, Set.univ_inter, h0, zero_add, F.projection_univ] at this
  rw [F.mem_filtered_space_iff, ← e, F.projection_projection_eq_inter]
  exact projection_congr_on hw fun k hk => ⟨fun h' => h'.2, fun h' => ⟨h k hk h', h'⟩⟩
variable (F)
theorem universal_submodule_eq_top : F.E Set.univ = ⊤ := by rw [E, prob_univ, int_102.Sub.transform_submodule_one]
theorem projection_empty : F.E ∅ = ⊥ := by rw [E, prob_empty, int_102.Sub.transform_zero]
theorem intersection_maps_to_infimum (A B : Set I) : F.E (A ∩ B) = F.E A ⊓ F.E B := by
  refine le_antisymm (le_inf (bound_mono_right Set.inter_subset_left) (bound_mono_right Set.inter_subset_right)) ?_
  refine le_of_test_set_subset fun w hw => F.mem_filtered_space_iff.2 ?_
  rw [← F.projection_projection_eq_inter, F.mem_filtered_space_iff.1 (mem_inf_iff_2.1 hw).2, F.mem_filtered_space_iff.1 (mem_inf_iff_2.1 hw).1]
theorem event_union_eq_sup (A B : Set I) : F.E (A ∪ B) = F.E A ⊔ F.E B := by
  refine le_antisymm (le_of_test_set_subset fun w hw => exists_add_bounded_eval.2 ⟨_, projection_mem_of_inter_subset hw fun k _ h => h.2, _,
    projection_mem_of_inter_subset hw fun k hk h => hk.resolve_left h.2, (F.prob_inter_add_inter_compl _ A w).trans (F.mem_filtered_space_iff.1 hw)⟩)
    (sup_le (bound_mono_right Set.subset_union_left) (bound_mono_right Set.subset_union_right))
theorem projection_eq_top_of_forall_mem (h : ∀ k, k ∈ A) : F.E A = ⊤ := by rw [Set.eq_univ_of_forall h, universal_submodule_eq_top]
theorem subspace_eq_bot_of_empty (h : ∀ k, k ∉ A) : F.E A = ⊥ := by rw [Set.eq_empty_of_forall_notMem h, projection_empty]
theorem is_compl_projection_compl (A : Set I) : IsCompl (F.E A) (F.E Aᶜ) :=
  ⟨disjoint_iff.2 (by rw [← intersection_maps_to_infimum, Set.inter_compl_self, projection_empty]),
    codisjoint_iff.2 (by rw [← event_union_eq_sup, Set.union_compl_self, universal_submodule_eq_top])⟩
theorem complement_lattice_configuration (A B : Set I) : finite_lattice_configuration (F.E A) (F.E Aᶜ) (F.E B) := by
  rw [finite_lattice_configuration, ← intersection_maps_to_infimum, ← intersection_maps_to_infimum, ← event_union_eq_sup, Set.inter_union_compl]
theorem val_projection_union_le (A B : Set I) : val (F.E (A ∪ B)) ≤ val (F.E A) + val (F.E B) := by
  rw [event_union_eq_sup, ← Con_101.sym_101]; linarith [CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one (F.E A ⊓ F.E B)]
theorem val_projection_diff_of_subset (h : B ⊆ A) : val (F.E (A ∩ Bᶜ)) = val (F.E A) - val (F.E B) := by
  have e := Con_101.sym_101 (F.E B) (F.E (A ∩ Bᶜ))
  have u : B ∪ A ∩ Bᶜ = A := Set.union_diff_cancel h
  rw [← event_union_eq_sup, ← intersection_maps_to_infimum, F.subspace_eq_bot_of_empty (A := B ∩ (A ∩ Bᶜ)) fun k hk => hk.2.2 hk.1,
    CompleteValuedLattice.val_bot, u] at e
  linarith
theorem error_le_of_box_approximation {S : M.Sub Unit} (h : ∀ k ∈ A, F.E {k} ≤ S) : F.E A ≤ S := by
  classical
  refine le_of_test_set_subset fun w hw => ?_
  rw [← F.mem_filtered_space_iff.1 hw, ← F.sum_fiber_projections id A w]
  refine Submodule.sum_mem _ fun m _ => complexity_bound_mono ?_ (F.projection_mem_bound _ w)
  by_cases hm : m ∈ A
  · exact (bound_mono_right fun k hk => hk.2).trans (h m hm)
  · exact (F.subspace_eq_bot_of_empty (A := A ∩ {k | id k = m}) fun k ⟨h1, h2⟩ => hm (h2 ▸ h1)).trans_le bot_le
private theorem set_value_eq_sup_singletons (A : Set I) : F.E A = ⨆ k ∈ Finset.univ, ⨆ _ : k ∈ A, F.E {k} :=
  le_antisymm (F.error_le_of_box_approximation fun k hk => le_iSup₂_of_le k (Finset.mem_univ k) (le_iSup_of_le hk le_rfl))
    (iSup₂_le fun _ _ => iSup_le fun hk => bound_mono_right (Set.singleton_subset_iff.2 hk))

def SubmoduleLimitModel (c : weighted_atlas_transform.CoreHypotheses M) (f : I → ℤ) : Prop :=
  ∀ a : ℝ, c.z.step a = F.E {k | a ≤ f k} ∧ c.z'.step a = F.E {k | a ≤ -f k}
theorem complete_filtration_of_bounded_weights {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    IsCompleteFiltration fun a : ℝ => F.E {k | a ≤ f k} := by
  rw [show (fun a : ℝ => F.E {k | a ≤ f k}) = _ from funext fun a => F.set_value_eq_sup_singletons _]
  exact Mri_100.complete_filtration_of_finset_sup_eq_top _ _ _ (by simpa [universal_submodule_eq_top] using (F.set_value_eq_sup_singletons Set.univ).symm)
theorem bounded_filtration_of_uniform_bound {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    is_bounded_integral_filtration (F.complete_filtration_of_bounded_weights hf).adjoint_sub_eq_smul_imaginary_unit R := by
  refine ⟨fun a => ?_, F.projection_eq_top_of_forall_mem fun k => ?_, F.subspace_eq_bot_of_empty fun k => ?_⟩
  · simp only [IsCompleteFiltration.step_eq_1, Int.cast_le, Int.ceil_le]
  · simp only [Set.mem_ofPred_eq]; exact_mod_cast (abs_le.1 (hf k)).1
  · simp only [Set.mem_ofPred_eq, not_le]
    exact_mod_cast Int.lt_add_one_of_le (abs_le.1 (hf k)).2
theorem differential_cover_transform {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    ∃ c : weighted_atlas_transform.CoreHypotheses M, c.R = R ∧ F.SubmoduleLimitModel c f := by
  have hf' : ∀ k, |(-f) k| ≤ R := fun k => (abs_neg (f k)).trans_le (hf k)
  refine ⟨⟨(F.complete_filtration_of_bounded_weights hf).adjoint_sub_eq_smul_imaginary_unit, (F.complete_filtration_of_bounded_weights hf').adjoint_sub_eq_smul_imaginary_unit, R, ?_, F.bounded_filtration_of_uniform_bound hf⟩, rfl,
    fun a => ⟨rfl, by simp⟩⟩
  refine Mri_100.compatible_of_dense_complements ((Set.countable_range (Int.cast : ℤ → ℝ)).dense_compl ℝ) fun a ha => ?_
  have e : {k | -a ≤ ((-f) k : ℝ)} = {k | a ≤ (f k : ℝ)}ᶜ := Set.ext fun k => by
    simp only [Pi.neg_apply, Int.cast_neg, neg_le_neg_iff, Set.mem_ofPred_eq, Set.mem_compl_iff,
      not_le]
    exact (le_iff_lt_or_eq).trans (or_iff_left fun e => ha ⟨f k, e⟩)
  show IsCompl (F.E {k | a ≤ (f k : ℝ)}) (F.E {k | -a ≤ ((-f) k : ℝ)})
  rw [e]; exact F.is_compl_projection_compl _
theorem exists_lipschitz_remainder (f : I → ℤ) : ∃ R : ℕ, ∀ k, |f k| ≤ R := by
  refine ⟨∑ k, (f k).natAbs, fun k => ?_⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Finset.single_le_sum (f := fun k => (f k).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)
theorem exists_submodule_limit_model_2 (f : I → ℤ) : ∃ c : weighted_atlas_transform.CoreHypotheses M, F.SubmoduleLimitModel c f := by
  obtain ⟨R, hR⟩ := exists_lipschitz_remainder f
  exact (F.differential_cover_transform hR).imp fun _ h => h.2
end OrthogonalIdempotentDecomposition_1
end Ari_102.PrimeLocalAnalysis.global_valuation_bound
