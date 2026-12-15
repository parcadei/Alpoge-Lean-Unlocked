module

public import P.UniformCriterionIffCongruent_M12953

@[expose] public section

noncomputable section
namespace Ari_102.FiniteCounting_2
open coefficient_order_condition
set_option linter.unusedSectionVars false

section Swap
variable {α : Type} [DecidableEq α] [Nonempty α] {J : Finset α} {f : α → α}

def patch_permutation (J : Finset α) (f : α → α) (n : α) : α :=
  if n ∈ J then f n else if n ∈ J.image f then Function.invFunOn f J n else n

theorem patch_permutation_of_mem {n : α} (hn : n ∈ J) : patch_permutation J f n = f n := ite_eq_left hn

theorem patch_permutation_eq_self {n : α} (hn : n ∉ J ∪ J.image f) : patch_permutation J f n = n := by
  rw [Finset.notMem_union] at hn
  rw [patch_permutation, ite_eq_right hn.1, ite_eq_right hn.2]

theorem patch_permutation_apply_image (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) {n : α} (hn : n ∈ J) :
    patch_permutation J f (f n) = n := by
  have mem := Finset.mem_image_of_mem f hn
  rw [patch_permutation, ite_eq_right (Finset.disjoint_left.1 hd mem), ite_eq_left mem]
  exact hf.leftInvOn_invFunOn hn

theorem patch_permutation_involutive (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) :
    Function.Involutive (patch_permutation J f) := by
  intro n
  by_cases hn : n ∈ J ∪ J.image f
  · rcases Finset.mem_union.1 hn with hn | hn
    · rw [patch_permutation_of_mem hn, patch_permutation_apply_image hf hd hn]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      rw [patch_permutation_apply_image hf hd hm, patch_permutation_of_mem hm]
  · rw [patch_permutation_eq_self hn, patch_permutation_eq_self hn]

theorem exists_label_preserving_involution {β : Type} (label : α → β) (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J)
    (hl : ∀ n ∈ J, label (f n) = label n) : ∃ σ : Equiv.Perm α, (∀ n, label (σ n) = label n) ∧ σ * σ = 1 ∧
      (∀ n ∈ J, σ n = f n) ∧ ∀ n ∉ J ∪ J.image f, σ n = n := by
  refine ⟨(patch_permutation_involutive hf hd).toPerm, fun n => ?_, Equiv.ext (patch_permutation_involutive hf hd),
    fun n hn => patch_permutation_of_mem hn, fun n hn => patch_permutation_eq_self hn⟩
  change label (patch_permutation J f n) = label n
  by_cases hn : n ∈ J ∪ J.image f
  · rcases Finset.mem_union.1 hn with hn | hn
    · rw [patch_permutation_of_mem hn, hl n hn]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      rw [patch_permutation_apply_image hf hd hm, hl m hm]
  · rw [patch_permutation_eq_self hn]

end Swap

section AdmissibleSubobjectAction
variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {σ : Equiv.Perm N}

theorem size_symm_eq (hσ : ∀ n, SizedAtLeastTwo.size (σ n) = SizedAtLeastTwo.size n) (n : N) :
    SizedAtLeastTwo.size (σ.symm n) = SizedAtLeastTwo.size n := by
  rw [← hσ, σ.apply_symm_apply]

theorem val_congr_of_eq_on_support (ω : local_residue_space N) {m n : N} (h : m = n) : (ω m : ℕ) = ω n := by rw [h]

def residue_space_permutation (σ : Equiv.Perm N) (hσ : ∀ n, SizedAtLeastTwo.size (σ n) = SizedAtLeastTwo.size n) : Equiv.Perm (local_residue_space N) where
  toFun ω n := (ω (σ.symm n)).cast (size_symm_eq hσ n)
  invFun ω n := (ω (σ n)).cast (hσ n)
  left_inv ω := funext fun n => Fin.ext (val_congr_of_eq_on_support ω (σ.symm_apply_apply n))
  right_inv ω := funext fun n => Fin.ext (val_congr_of_eq_on_support ω (σ.apply_symm_apply n))

variable (hσ : ∀ n, SizedAtLeastTwo.size (σ n) = SizedAtLeastTwo.size n)

theorem residue_reindex_apply (ω : local_residue_space N) (n : N) : (residue_space_permutation σ hσ ω (σ n) : ℕ) = ω n :=
  val_congr_of_eq_on_support ω (σ.symm_apply_apply n)

theorem reindex_symm_apply_eq_iff {a b : local_residue_space N} {n : N} :
    (residue_space_permutation σ hσ).symm a n = (residue_space_permutation σ hσ).symm b n ↔ a (σ n) = b (σ n) :=
  (Fin.cast_injective (hσ n)).eq_iff

theorem renaming_of_fixed_complement_1 {S : Finset N} (hS : ∀ n ∉ S, σ n = n) : Renaming (residue_space_permutation σ hσ) S := by
  refine ⟨fun ω => uniform_criterion_iff_congruent.2 fun n hn => Fin.ext ?_, fun ω ω' e => invariant_pair_approximation_iff.2 fun n hn => ?_⟩
  · exact val_congr_of_eq_on_support ω (σ.symm_apply_eq.2 (hS n hn).symm)
  · have mem : σ.symm n ∈ S := by
      by_contra out
      have := hS _ out
      rw [σ.apply_symm_apply] at this
      exact out (this ▸ hn)
    exact congrArg (Fin.cast (size_symm_eq hσ n)) (invariant_pair_approximation_iff.1 e _ mem)

theorem integral_tuple_move_eq_image (I : Finset N) : (exists_integral_tuple_of_valuation_bound I).move (residue_space_permutation σ hσ) = exists_integral_tuple_of_valuation_bound (I.image σ) := by
  ext a b
  simp only [move_iff_1, invariant_pair_approximation_iff, reindex_symm_apply_eq_iff, Finset.forall_mem_image]

theorem exceptional_integer_move_eq_image (I : Finset N) : (exists_common_exceptional_integer I).move (residue_space_permutation σ hσ) = exists_common_exceptional_integer (I.image σ) := by
  ext a b
  simp only [move_iff_1, uniform_criterion_iff_congruent, reindex_symm_apply_eq_iff]
  rw [σ.surjective.forall (p := fun n => n ∉ I.image σ → a n = b n)]
  simp only [σ.injective.mem_finset_image]

end AdmissibleSubobjectAction

instance : Nonempty prime_measure_index := ⟨(0, 0)⟩

theorem exists_negating_reindexing (J A : Finset prime_measure_index) : ∃ σ : Equiv.Perm prime_measure_index, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := by
  let B := (A ∪ J).sup (fun n => n.2) + 1
  let f : prime_measure_index → prime_measure_index := fun n => (n.1, n.2 + B)
  have scaled_box_comparison : Disjoint (J.image f) (A ∪ J) := by
    refine Finset.disjoint_left.2 fun n hn hn' => ?_
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    have : m.2 + B ≤ (A ∪ J).sup fun n => n.2 := Finset.le_sup (f := fun n : prime_measure_index => n.2) hn'
    omega
  have inj : Set.InjOn f J := fun m _ n _ e =>
    Prod.ext (congrArg Prod.fst e :) (Nat.add_right_cancel (congrArg Prod.snd e :))
  obtain ⟨σ, keep, exists_weight_parity_involution, residue_permutation, fix⟩ := exists_label_preserving_involution (fun n : prime_measure_index => n.1) inj
    (scaled_box_comparison.mono_right Finset.subset_union_right) fun _ _ => rfl
  have image : J.image σ = J.image f := Finset.image_congr residue_permutation
  exact ⟨σ, keep, exists_weight_parity_involution, image ▸ scaled_box_comparison, image ▸ fix⟩

theorem exists_finite_support_extension (I : Finset prime_measure_index) (f : prime_measure_index → prime_measure_index) (hf : Set.InjOn f I)
    (hl : ∀ n ∈ I, (f n).1 = n.1) : ∃ (σ : Equiv.Perm prime_measure_index) (S : Finset prime_measure_index), (∀ n, (σ n).1 = n.1) ∧
      (∀ n ∈ I, σ n = f n) ∧ ∀ n ∉ S, σ n = n := by
  obtain ⟨σ, keep, exists_weight_parity_involution, scaled_box_comparison, fix⟩ := exists_negating_reindexing I (I.image f)
  have back (n) : σ (σ n) = n := congrArg (fun e : Equiv.Perm prime_measure_index => e n) exists_weight_parity_involution
  have image : (I.image σ).image (f ∘ σ) = I.image f := by
    rw [Finset.image_image]
    exact Finset.image_congr fun n _ => congrArg f (back n)
  have inj : Set.InjOn (f ∘ σ) (I.image σ : Finset prime_measure_index) := by
    intro m hm n hn e
    obtain ⟨m, hm', rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨n, hn', rfl⟩ := Finset.mem_image.1 hn
    simp only [Function.comp_apply, back] at e
    rw [hf hm' hn' e]
  obtain ⟨τ, h_loc_24923, -, residue_permutation, fix'⟩ := exists_label_preserving_involution (fun n : prime_measure_index => n.1) inj
    (image ▸ (scaled_box_comparison.mono_right Finset.subset_union_left).symm) fun n hn => by
      obtain ⟨n, hn', rfl⟩ := Finset.mem_image.1 hn
      rw [Function.comp_apply, back, hl n hn', keep]
  refine ⟨τ * σ, (I ∪ I.image σ) ∪ (I.image σ ∪ (I.image σ).image (f ∘ σ)), fun n => ?_, fun n hn => ?_,
    fun n hn => ?_⟩
  · exact (h_loc_24923 _).trans (keep n)
  · rw [Equiv.Perm.mul_apply, residue_permutation _ (Finset.mem_image_of_mem σ hn), Function.comp_apply, back]
  · rw [Finset.notMem_union] at hn
    rw [Equiv.Perm.mul_apply, fix n hn.1, fix' n hn.2]

end Ari_102.FiniteCounting_2
