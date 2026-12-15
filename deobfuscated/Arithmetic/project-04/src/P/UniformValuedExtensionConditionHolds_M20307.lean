import P.ProjectiveSpecializationBound_M89480
import P.FieldProductUniformBound_M27908
import P.AlgebraicIndependentOfAdjoinEqTop_M08883

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.IntermediateFieldPolynomial_1
open Filter MvPolynomial Set IntermediateField GT UniformBounds_1.PrimeIdealExtensions

theorem uniform_valued_extension_condition_holds : UniformBounds_1.finite_general_type_subfields_of_descent := by
  intro sub _ pro_100 embedding_comparison_of_general_type germ_rigidity_of_local_constancy k K _ _ _ _ _ fg
  by_contra H
  obtain ⟨V, v, hV⟩ := embedding_comparison_of_general_type k K inferInstance fg
  obtain ⟨σ, _, ξ, top, le⟩ := exists_finite_bihomogeneous_relations fg v
  obtain ⟨W, inj, inv_mem_and_exists_lift, eventually_zero_of_wronskian_eq_zero⟩ : ∃ W : ℕ → IntermediateField k K, W.Injective ∧ (∀ n, GeneralType_1 k (W n)) ∧ ∀ n, W n ≠ ⊥ := by
    have e := (Set.Infinite.diff H (finite_singleton ⊥)).natEmbedding
    exact ⟨fun n => e n, Subtype.val_injective.comp e.injective, fun n => (e n).2.1, fun n => (e n).2.2⟩
  choose a b ha hb exi_122 hW using fun n => (hV (W n) (inv_mem_and_exists_lift n)).elim fun E p => polynomial_expression_bound_map_of_monomials (p.1.trans le) p.2 (eventually_zero_of_wronskian_eq_zero n)
  obtain ⟨δ, d, T, hT, hξ⟩ := exists_equations_for_evaluation_kernel (k := k) ξ
  obtain ⟨F, G, E, _, _, _, _, _, _, _, π, ϖ, ρ, y, l, length_sq_le, h, hk, hy, top'⟩ := exists_fields_with_algebra_structures k (B := fun _ => K) fun _ => ξ
  have harnack_imaginary_part (n) (o : Option σ) : (o.elim 1 (a n)).totalDegree ≤ δ := by
    cases o
    exacts [totalDegree_one.trans_le δ.zero_le, (ha n _).trans d]
  have hb1 (n) := (hb n).trans d
  obtain ⟨η, hη⟩ := lattice_product_comparison (B := fun _ => K) (ξ := fun _ => ξ) length_sq_le ρ h harnack_imaginary_part hb1 exi_122 hy
  have f := exists_nearby_value_with_bounded_finset (B := fun _ => K) (ξ := fun _ => ξ) (Y := fun _ => {x | ∀ A ∈ T, eval x A = 0}) l ρ h (fun _ => hξ) (T := fun _ => T) (fun _ => hT) (fun _ => rfl) harnack_imaginary_part hb1 exi_122 none
    (fun _ => rfl) hη
  have g := field_product_uniform_bound (B := fun _ => K) sub pro_100 l length_sq_le ρ h hk hη f (fun i => .inr (some i)) hW inv_mem_and_exists_lift
  obtain ⟨j, hj, fr⟩ := exists_index_of_adjoin_eq_top l length_sq_le ρ h hk top hy top'
  obtain ⟨C, e⟩ := germ_rigidity_of_local_constancy k F E K j inferInstance fg fr _ g
  obtain ⟨C', e⟩ := sta_101 l length_sq_le ρ h j hj (w := fun n i => aeval ξ (a n i) / aeval ξ (b n)) (fun i => hη (.inr (some i))) e
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m p n q => inj ?_) e
  exact (hW m).trans ((Eq.trans p (Eq.symm q)).trans (hW n).symm)
end UniformBounds_1.IntermediateFieldPolynomial_1
