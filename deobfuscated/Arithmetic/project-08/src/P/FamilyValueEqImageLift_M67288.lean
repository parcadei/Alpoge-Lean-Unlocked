module

public import P.NonnegOfInvariantApproximation_M05191

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteCounting_1
variable {B A A' : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  {R : Set double_block_equiv} {G : ℝ} {F : Flat} {ψ : LabelledConfigurationFunctional R B G}

theorem family_value_eq_image_lift (F : Flat) (y : A → double_block_equiv) : F.g y = witt_lift_binary_variable_weight (Set.range y) := by
  rw [← half_support_integral_eq_range]
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [MonotoneTensorFunctional.g, F.number_field_polynomial_of_local_data _ _ fun u => hA.elim u, zero_div, Subsingleton.elim y fun _ => 0, half_support_integral_const]
  · exact F.eval_eq_half_support_integral y

theorem monotone_of_range_subset (ψ : LabelledConfigurationFunctional R B G) (b : B) {pos : A → R} {pos' : A' → R} (h : Set.range pos ⊆ Set.range pos') :
    ψ.I b pos ≤ ψ.I b pos' := by
  choose f hf using fun a => h ⟨a, rfl⟩
  have := ψ.functional_comp_le b pos' f
  rwa [show pos' ∘ f = pos from funext hf] at this

section
variable (hG : 0 < G) (h : ψ.edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id)
include hG h

private theorem index_le_of_insert [Nonempty A] (b : B) (pos : A → R) (q : R) {pos' : A' → R}
    (hp : Set.range pos' ⊆ insert q (Set.range pos)) :
    ψ.I b pos' ≤ ψ.I b pos +
      (witt_lift_binary_variable_weight (Subtype.val '' insert q (Set.range pos)) - witt_lift_binary_variable_weight (Subtype.val '' Set.range pos)) := by
  have ht := ψ.labelled_value_option_le hG (F := F.toMonotoneTensorFunctional.exi_108 Subtype.val) (fun T y => h T y) b pos q
  have hr : Set.range (fun o : Option A => o.elim q pos) = insert q (Set.range pos) := by
    ext p
    simp [Option.exists, eq_comm]
  rw [MonotoneTensorFunctional.pullback_function_apply, MonotoneTensorFunctional.pullback_function_apply, family_value_eq_image_lift, family_value_eq_image_lift, Set.range_comp, Set.range_comp, hr] at ht
  exact (monotone_of_range_subset ψ b (hp.trans hr.ge)).trans ht

private theorem index_le_of_finite_union [Nonempty A'] (b : B) (pos' : A' → R) (Z : Finset R) :
    ∀ (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), Set.range pos ⊆ Set.range pos' ∪ Z →
      ψ.I b pos ≤ ψ.I b pos' + (witt_lift_binary_variable_weight (Subtype.val '' (Set.range pos' ∪ Z)) - witt_lift_binary_variable_weight (Subtype.val '' Set.range pos')) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro A _ _ pos hp
    simpa using monotone_of_range_subset ψ b (by simpa using hp)
  | insert q Z _ ih =>
    intro A _ _ pos hp
    let h_loc_21165 : A' ⊕ Z → R := Sum.elim pos' Subtype.val
    have hr : Set.range h_loc_21165 = Set.range pos' ∪ Z := by
      rw [Set.Sum.elim_range, Subtype.range_val]
    rw [coe_insert, Set.union_insert] at hp ⊢
    have h1 := index_le_of_insert hG h b h_loc_21165 q (hr ▸ hp)
    have h2 := ih _ h_loc_21165 hr.le
    rw [hr] at h1
    linarith

theorem integral_le_cutoff_plus_remainder [Nonempty A'] (b : B) {K : Set double_block_equiv} (hK : Bornology.IsBounded K) (pos : A → R)
    (hp : ∀ a, (pos a : double_block_equiv) ∈ K) (pos' : A' → R) (hp' : ∀ a, (pos' a : double_block_equiv) ∈ K) :
    ψ.I b pos ≤ witt_lift_binary_variable_weight K + (ψ.I b pos' - witt_lift_binary_variable_weight (Set.range (Subtype.val ∘ pos'))) := by
  classical
  have h1 := index_le_of_finite_union hG h b pos' (univ.image pos) A pos (by simp)
  have h2 : witt_lift_binary_variable_weight (Subtype.val '' (Set.range pos' ∪ (univ.image pos : Finset R))) ≤ witt_lift_binary_variable_weight K := by
    refine bounded_set_bound_mono ?_ hK
    rintro _ ⟨p, ⟨a, rfl⟩ | hp₀, rfl⟩
    · exact hp' a
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hp₀
      exact hp a
  rw [Set.range_comp]
  linarith

theorem index_le_of_dist_le (b : B) (pos pos' : A → R) {δ : ℝ} (hd : ∀ a, dist (pos a : double_block_equiv) (pos' a) ≤ δ) :
    ψ.I b pos ≤ ψ.I b pos' + Fintype.card A * δ := by
  have hm := ψ.functional_le_add_sum_dist hG (F := F.toMonotoneTensorFunctional.exi_108 Subtype.val) (fun T y => h T y) b pos' pos
  refine hm.trans (add_le_add le_rfl ?_)
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun a _ => ?_
  rw [MonotoneTensorFunctional.pullback_distance, F.distance_eq_dist, dist_comm]
  exact hd a
end

end Ari_102.FiniteConfigurations.FiniteCounting_1
