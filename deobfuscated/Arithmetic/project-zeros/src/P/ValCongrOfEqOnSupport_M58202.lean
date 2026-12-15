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

theorem patch_permutation_of_mem {n : α} (hn : n ∈ J) : patch_permutation J f n = f n := by
  simp only [patch_permutation, hn, ↓reduceIte]

theorem patch_permutation_eq_self {n : α} (hn : n ∉ J ∪ J.image f) : patch_permutation J f n = n := by
  simp_all [patch_permutation]

theorem patch_permutation_apply_image (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) {n : α} (hn : n ∈ J) :
    patch_permutation J f (f n) = n := by
  have has_fderiv_at_im_of_has_deriv_at := Finset.mem_image_of_mem f hn
  simp only [patch_permutation, Finset.disjoint_left.1 hd has_fderiv_at_im_of_has_deriv_at, has_fderiv_at_im_of_has_deriv_at, ↓reduceIte]
  exact hf.leftInvOn_invFunOn hn

theorem patch_permutation_involutive (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) :
    Function.Involutive (patch_permutation J f) := by
  intro n
  by_cases h₁ : n ∈ J
  · rw [patch_permutation_of_mem h₁, patch_permutation_apply_image hf hd h₁]
  by_cases h₂ : n ∈ J.image f
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h₂
    rw [patch_permutation_apply_image hf hd hm, patch_permutation_of_mem hm]
  simp [patch_permutation_eq_self, h₁, h₂]

theorem exists_label_preserving_involution {β : Type} (label : α → β) (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J)
    (hl : ∀ n ∈ J, label (f n) = label n) : ∃ σ : Equiv.Perm α, (∀ n, label (σ n) = label n) ∧ σ * σ = 1 ∧
      (∀ n ∈ J, σ n = f n) ∧ ∀ n ∉ J ∪ J.image f, σ n = n := by
  have hi := patch_permutation_involutive hf hd
  refine ⟨hi.toPerm _, fun n => ?_, Equiv.ext fun n => hi n, fun n hn => patch_permutation_of_mem hn,
    fun n hn => patch_permutation_eq_self hn⟩
  show label (patch_permutation J f n) = label n
  by_cases h₁ : n ∈ J
  · rw [patch_permutation_of_mem h₁, hl n h₁]
  by_cases h₂ : n ∈ J.image f
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h₂
    rw [patch_permutation_apply_image hf hd hm, hl m hm]
  simp [patch_permutation_eq_self, h₁, h₂]

end Swap

section AdmissibleSubobjectAction
variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {σ : Equiv.Perm N}

theorem size_symm_eq (hσ : ∀ n, SizedAtLeastTwo.size (σ n) = SizedAtLeastTwo.size n) (n : N) :
    SizedAtLeastTwo.size (σ.symm n) = SizedAtLeastTwo.size n :=
  (hσ (σ.symm n)).symm.trans (congrArg SizedAtLeastTwo.size (σ.apply_symm_apply n))

theorem val_congr_of_eq_on_support (ω : local_residue_space N) {m n : N} (h : m = n) : (ω m : ℕ) = ω n := by subst h; rfl

def residue_space_permutation (σ : Equiv.Perm N) (hσ : ∀ n, SizedAtLeastTwo.size (σ n) = SizedAtLeastTwo.size n) : Equiv.Perm (local_residue_space N) where
  toFun ω n := (ω (σ.symm n)).cast (size_symm_eq hσ n)
  invFun ω n := (ω (σ n)).cast (hσ n)
  left_inv ω := funext fun n => Fin.ext (val_congr_of_eq_on_support ω (σ.symm_apply_apply n))
  right_inv ω := funext fun n => Fin.ext (val_congr_of_eq_on_support ω (σ.apply_symm_apply n))

variable (hσ : ∀ n, SizedAtLeastTwo.size (σ n) = SizedAtLeastTwo.size n)

theorem residue_reindex_apply (ω : local_residue_space N) (n : N) : (residue_space_permutation σ hσ ω (σ n) : ℕ) = ω n :=
  val_congr_of_eq_on_support ω (σ.symm_apply_apply n)

theorem reindex_symm_apply_eq_iff {a b : local_residue_space N} {n : N} :
    (residue_space_permutation σ hσ).symm a n = (residue_space_permutation σ hσ).symm b n ↔ a (σ n) = b (σ n) := by
  simp only [Fin.ext_iff]; rfl

theorem renaming_of_fixed_complement_1 {S : Finset N} (hS : ∀ n ∉ S, σ n = n) : Renaming (residue_space_permutation σ hσ) S := by
  refine ⟨fun ω => uniform_criterion_iff_congruent.2 fun n hn => Fin.ext (show (ω (σ.symm n) : ℕ) = ω n from
    val_congr_of_eq_on_support ω (σ.symm_apply_eq.2 (hS n hn).symm)), fun ω ω' e => invariant_pair_approximation_iff.2 fun n hn => ?_⟩
  have hm : σ.symm n ∈ S := by_contra fun h => h ((by simpa using hS _ h : n = σ.symm n) ▸ hn)
  exact Fin.ext (show (ω (σ.symm n) : ℕ) = ω' (σ.symm n) by rw [invariant_pair_approximation_iff.1 e _ hm])

theorem integral_tuple_move_eq_image (I : Finset N) : (exists_integral_tuple_of_valuation_bound I).move (residue_space_permutation σ hσ) = exists_integral_tuple_of_valuation_bound (I.image σ) := by
  ext a b
  rw [move_iff_1, invariant_pair_approximation_iff, invariant_pair_approximation_iff, Finset.forall_mem_image]
  simp only [reindex_symm_apply_eq_iff hσ]

theorem exceptional_integer_move_eq_image (I : Finset N) : (exists_common_exceptional_integer I).move (residue_space_permutation σ hσ) = exists_common_exceptional_integer (I.image σ) := by
  ext a b
  rw [move_iff_1, uniform_criterion_iff_congruent, uniform_criterion_iff_congruent]
  simp only [reindex_symm_apply_eq_iff hσ, ← σ.forall_congr_right (q := fun m => m ∉ I.image σ → a m = b m),
    σ.injective.mem_finset_image]

end AdmissibleSubobjectAction

instance : Nonempty prime_measure_index := inferInstanceAs (Nonempty (ℕ × ℕ))

theorem exists_negating_reindexing (J A : Finset prime_measure_index) : ∃ σ : Equiv.Perm prime_measure_index, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ, ∀ y ∈ A ∪ J, (y : ℕ × ℕ).2 ≤ S :=
    ⟨_, fun y hy => Finset.le_sup (f := fun n : prime_measure_index => (n : ℕ × ℕ).2) hy⟩
  let f : prime_measure_index → prime_measure_index := fun n => ((n : ℕ × ℕ).1, (n : ℕ × ℕ).2 + S + 1)
  have hd : Disjoint (J.image f) (A ∪ J) := Finset.disjoint_left.2 fun z hz h_loc_14058 => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
    simpa [f] using hS _ h_loc_14058
  obtain ⟨σ, hl, h_loc_11807, blo_104, hout⟩ := exists_label_preserving_involution (fun n : prime_measure_index => (n : ℕ × ℕ).1)
    fun x _ y _ h => by
      have := Prod.ext_iff.1 h
      exact Prod.ext this.1 (by simp only [f] at this; omega)
    (hd.mono_right Finset.subset_union_right) fun _ _ => rfl
  have h_loc_2541 : J.image σ = J.image f := Finset.image_congr fun n hn => blo_104 n hn
  exact ⟨σ, hl, h_loc_11807, h_loc_2541 ▸ hd, h_loc_2541 ▸ hout⟩

theorem exists_finite_support_extension (I : Finset prime_measure_index) (f : prime_measure_index → prime_measure_index) (hf : Set.InjOn f I)
    (hl : ∀ n ∈ I, (f n).1 = n.1) : ∃ (σ : Equiv.Perm prime_measure_index) (S : Finset prime_measure_index), (∀ n, (σ n).1 = n.1) ∧
      (∀ n ∈ I, σ n = f n) ∧ ∀ n ∉ S, σ n = n := by
  obtain ⟨τ, h_loc_16258, h_mem_1613, h_diff_5, h_mem_984⟩ := exists_negating_reindexing I (I ∪ I.image f)
  have hτ : ∀ n, τ (τ n) = n := DFunLike.congr_fun h_mem_1613
  have hg : Set.InjOn (fun n => f (τ n)) (I.image τ) := by
    simp only [Finset.coe_image, Set.InjOn, Set.forall_mem_image, hτ]
    exact fun a ha b hb h => congrArg τ (hf ha hb h)
  have has_fderiv_at_im_of_has_deriv_at : (I.image τ).image (fun n => f (τ n)) = I.image f := by
    simp [Finset.image_image, Function.comp_def, hτ]
  have hgd := has_fderiv_at_im_of_has_deriv_at ▸ (h_diff_5.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)).symm
  have hgl : ∀ n ∈ I.image τ, (f (τ n)).1 = n.1 := by
    simpa [Finset.forall_mem_image, hτ, h_loc_16258] using hl
  obtain ⟨ρ, h_le_5360, -, h_loc_7538, h_loc_9471⟩ := exists_label_preserving_involution (fun n : prime_measure_index => (n : ℕ × ℕ).1) hg hgd hgl
  refine ⟨ρ * τ, I ∪ I.image τ ∪ I.image f, fun n => (h_le_5360 (τ n)).trans (h_loc_16258 n), fun n hn => ?_,
    fun n hn => ?_⟩
  · simp [h_loc_7538 _ (Finset.mem_image_of_mem τ hn), hτ]
  simp only [Finset.mem_union, not_or] at hn
  rw [Equiv.Perm.mul_apply, h_mem_984 n (by simp [hn]), h_loc_9471 n (by simp [has_fderiv_at_im_of_has_deriv_at, hn])]

end Ari_102.FiniteCounting_2
