module

public import P.NonnegOfInvariantApproximation_M05191

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteCounting_1
variable {B A A' : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] {R : Set double_block_equiv} {G : ℝ} {F : Flat} {ψ : LabelledConfigurationFunctional R B G}

theorem family_value_eq_image_lift (F : Flat) (y : A → double_block_equiv) : F.g y = witt_lift_binary_variable_weight (Set.range y) := by
  cases isEmpty_or_nonempty A
  · rw [MonotoneTensorFunctional.g, F.number_field_polynomial_of_local_data _ y isEmptyElim, zero_div, ← half_support_integral_eq_range,
      Subsingleton.elim y fun _ => 0, half_support_integral_const]
  · rw [F.eval_eq_half_support_integral, half_support_integral_eq_range]

theorem monotone_of_range_subset (ψ : LabelledConfigurationFunctional R B G) (b : B) {pos : A → R} {pos' : A' → R}
    (h : Set.range pos ⊆ Set.range pos') :
    ψ.I b pos ≤ ψ.I b pos' := by
  obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 h
  exact ψ.functional_comp_le b pos' f

section
variable (hG : 0 < G) (h : ψ.edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id)
include hG h

private theorem index_le_of_insert [Nonempty A] (b : B) (pos : A → R) (q : R) {pos' : A' → R}
    (hp : Set.range pos' ⊆ insert q (Set.range pos)) :
    ψ.I b pos' ≤ ψ.I b pos +
      (witt_lift_binary_variable_weight (Subtype.val '' insert q (Set.range pos)) - witt_lift_binary_variable_weight (Subtype.val '' Set.range pos)) := by
  have e : Set.range (fun o : Option A => o.elim q pos) = insert q (Set.range pos) :=
    Option.range_eq _
  have h1 := ψ.labelled_value_option_le hG (F := F.toMonotoneTensorFunctional.exi_108 Subtype.val) (fun T y => h T y) b pos q
  simp only [MonotoneTensorFunctional.pullback_function_apply, family_value_eq_image_lift, Set.range_comp, e] at h1
  linarith [monotone_of_range_subset ψ b (pos' := fun o : Option A => o.elim q pos) (e ▸ hp)]

private theorem index_le_of_finite_union [Nonempty A'] (b : B) (pos' : A' → R) (Z : Finset R) :
    ∀ (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), Set.range pos ⊆ Set.range pos' ∪ Z →
      ψ.I b pos ≤ ψ.I b pos' +
        (witt_lift_binary_variable_weight (Subtype.val '' (Set.range pos' ∪ Z)) - witt_lift_binary_variable_weight (Subtype.val '' Set.range pos')) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro A _ _ pos hp
    simpa using monotone_of_range_subset ψ b (pos' := pos') (hp.trans (by simp))
  | insert q Z _ ih =>
    intro A _ _ pos hp
    rw [Finset.coe_insert, Set.union_insert] at hp ⊢
    have e0 : Set.range (Sum.elim pos' (Subtype.val : Z → R)) = Set.range pos' ∪ ↑Z := by
      simp [Set.Sum.elim_range]
    have h2 := index_le_of_insert hG h b (Sum.elim pos' (Subtype.val : Z → R)) q (pos' := pos) (e0 ▸ hp)
    rw [e0] at h2
    linarith [ih _ _ e0.le]

theorem integral_le_cutoff_plus_remainder [Nonempty A'] (b : B) {K : Set double_block_equiv} (hK : Bornology.IsBounded K)
    (pos : A → R) (hp : ∀ a, (pos a : double_block_equiv) ∈ K) (pos' : A' → R) (hp' : ∀ a, (pos' a : double_block_equiv) ∈ K) :
    ψ.I b pos ≤ witt_lift_binary_variable_weight K + (ψ.I b pos' - witt_lift_binary_variable_weight (Set.range (Subtype.val ∘ pos'))) := by
  classical
  have h2 : witt_lift_binary_variable_weight (Subtype.val '' (Set.range pos' ∪ ↑(univ.image pos))) ≤ witt_lift_binary_variable_weight K :=
    bounded_set_bound_mono (Set.image_subset_iff.2 (Set.union_subset (Set.range_subset_iff.2 hp')
      fun x hx => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx; exact hp a)) hK
  rw [Set.range_comp]
  linarith [index_le_of_finite_union hG h b pos' (univ.image pos) A pos
    fun x hx => Or.inr (by simpa using hx)]

theorem index_le_of_dist_le (b : B) (pos pos' : A → R) {δ : ℝ}
    (hd : ∀ a, dist (pos a : double_block_equiv) (pos' a) ≤ δ) :
    ψ.I b pos ≤ ψ.I b pos' + Fintype.card A * δ := by
  have h1 := ψ.functional_le_add_sum_dist hG (F := F.toMonotoneTensorFunctional.exi_108 Subtype.val) (fun T y => h T y) b pos' pos
  simp [F.distance_eq_dist] at h1
  have h2 := Finset.sum_le_card_nsmul univ (fun a => dist (pos' a : double_block_equiv) (pos a)) δ
    fun a _ => by rw [dist_comm]; exact hd a
  simp at h2
  linarith
end

end Ari_102.FiniteConfigurations.FiniteCounting_1
