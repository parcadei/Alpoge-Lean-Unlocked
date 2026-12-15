module

public import P.FlatTensorRepresentation_M30288
public import P.ScaledPairSumEqIff_M89896
import P.EventuallyPosAndGe_M79016

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {F : Flat} {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ}

section context
open FiniteConfigurations_2
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
private theorem normalized_gap_basis_sum_1 {Q : configuration_space indexed_three_by_three_matrix → Prop} {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (hs : s.theta_value_entry_nonvanishing Q)
    (hs' : s'.theta_value_entry_nonvanishing Q) : (s.pol_100 s').theta_value_entry_nonvanishing Q := by
  refine ⟨Sum.rec hs.1 hs'.1, Sum.rec (fun r => ?_) fun r => ?_⟩
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, hi]⟩

private theorem local_zero_of_positive (hE : ∀ a ∈ E, 0 < a) : Local_1 I E configuration_space.exists_bounded_local_ideal_expansion :=
  ⟨⟨⟨∅, coefficient_order_condition.empty_configuration_filtration⟩, fun t ht => by rw [coefficient_order_condition.configuration_step_apply, ite_eq_left ht]⟩,
    coefficient_order_condition.finite_left_continuous_filtration_mono_1 coefficient_order_condition.empty_configuration_filtration (empty_subset _), hE, fun s t hs hst _ => by
      rw [coefficient_order_condition.configuration_step_apply, coefficient_order_condition.configuration_step_apply, ite_eq_right hs.not_ge, ite_eq_right (hs.trans_le hst).not_ge]⟩

private theorem add_zero_configuration (x : configuration_space indexed_three_by_three_matrix) : x.add configuration_space.exists_bounded_local_ideal_expansion = x := funext fun t => by
  rw [configuration_space.add, coefficient_order_condition.configuration_step_apply]
  split_ifs
  exacts [sup_bot_eq _, inf_top_eq _]

private theorem FlatTensorRepresentation.representation_tensor_moment (Φ : FlatTensorRepresentation F I E) (p : ℕ × ℕ) : tensor_moment_formula (Φ.Φ p) p.2 p.1 := fun S hS =>
  have : Nonempty S := ⟨⟨_, hS⟩⟩
  (Φ.prod_scaled_conjugates_eq_minpoly p S).trans (F.eval_eq_half_support_integral _)

private theorem FlatTensorRepresentation.disjoint_tensor_comparison {I₁ I₂ : Finset indexed_three_by_three_matrix} (hd : Disjoint I₁ I₂) (Φ : FlatTensorRepresentation F (I₁ ∪ I₂) E)
    {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (hs : s.theta_value_entry_nonvanishing (Local_1 (I₁ ∪ I₂) E)) (hs' : s'.theta_value_entry_nonvanishing (Local_1 (I₁ ∪ I₂) E))
    (h : s.power_series_evaluation_condition I₁) {x' x'' : configuration_space indexed_three_by_three_matrix} (hx' : Local_1 (I₁ ∪ I₂) E x') (h' : x'.FiniteLeftContinuousFiltration I₂)
    (hx'' : Local_1 (I₁ ∪ I₂) E x'') (h'' : x''.FiniteLeftContinuousFiltration I₂) :
    Tendsto (fun p : ℕ × ℕ => theta_tensor_bound (Φ.Φ p) ((s.transform_theta_relations fun x => x.add x').pol_100 s') (I₁ ∪ I₂) p.2 p.1 -
      theta_tensor_bound (Φ.Φ p) ((s.transform_theta_relations fun x => x.add x'').pol_100 s') (I₁ ∪ I₂) p.2 p.1) model_lifting_principles_1 (𝓝 0) := by
  rcases isEmpty_or_nonempty (ρ ⊕ ρ') with hρ | hρ
  · simp only [theta_tensor_bound, Fintype.card_eq_zero, Nat.cast_zero, zero_mul, sub_zero, tendsto_const_nhds]
  obtain ⟨K₁, K₁', h₁⟩ := exists_common_filtration_refinement (ρ := ρ) hd hs.1 hx' h h'
  obtain ⟨K₂, K₂', h₂⟩ := exists_common_filtration_refinement (ρ := ρ) hd hs.1 hx'' h h''
  have hlo_101 := ((tendsto_model_error_zero K₁ K₁').add (tendsto_model_error_zero K₂ K₂')).const_mul (Fintype.card (ρ ⊕ ρ') : ℝ)
  rw [add_zero, mul_zero] at hlo_101
  refine squeeze_zero_norm' ((eventually_pos_and_ge (#(I₁ ∪ I₂) + 1)).mono fun p ⟨hL, hj⟩ => ?_) hlo_101
  have hj' : #(I₁ ∪ I₂) ≤ p.2 := by omega
  have eva_108 : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (theta_direction_system s' (I₁ ∪ I₂) E p.2).c u ≠ 0 := by
    obtain ⟨r | r⟩ := hρ
    · obtain ⟨i, hi⟩ := hs.2 r
      exact .inl ⟨r, i, by simp [hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 r
      exact .inr ⟨(r, i, (CMFieldProperties_1.nonempty_blowup_comparison hj').some), by simp [theta_direction_system, hi]⟩
  have e₁ := h₁ p.2 p.1 (theta_block_matrix_model (Φ.Φ p) s.v s' _ p.2 eva_108) s.β hj (by exact_mod_cast hL) (Φ.representation_tensor_moment p)
  have e₂ := h₂ p.2 p.1 (theta_block_matrix_model (Φ.Φ p) s.v s' _ p.2 eva_108) s.β hj (by exact_mod_cast hL) (Φ.representation_tensor_moment p)
  rw [theta_tensor_bound, theta_tensor_bound, ← mul_sub, sub_sub_sub_cancel_right, Real.norm_eq_abs, abs_mul, Nat.abs_cast,
    theta_error_of_filtration_sum _ (s.transform_theta_relations _) s' hj' eva_108, theta_error_of_filtration_sum _ (s.transform_theta_relations _) s' hj' eva_108]
  exact mul_le_mul_of_nonneg_left ((abs_sub_le ..).trans (add_le_add e₁ ((abs_sub_comm ..).trans_le e₂)))
    (Nat.cast_nonneg _)

end context

theorem FlatTensorRepresentation.flat_tensor_finite_condition (Φ : FlatTensorRepresentation F I E) : theta_pair_translation_invariance I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h hx' h' hd h₁ h₂
  obtain ⟨I', hI', hd', rfl⟩ : ∃ I', I₁ ⊆ I' ∧ Disjoint I' I₂ ∧ I' ∪ I₂ = I :=
    ⟨I \ I₂, subset_sdiff.2 ⟨h₁, hd⟩, sdiff_disjoint, sdiff_union_of_subset h₂⟩
  have h0 := Φ.disjoint_tensor_comparison hd' hs hs' (fun i => coefficient_order_condition.finite_left_continuous_filtration_mono_1 (h i) hI') hx' h' (local_zero_of_positive hx'.2.2.1)
    (coefficient_order_condition.finite_left_continuous_filtration_mono_1 coefficient_order_condition.empty_configuration_filtration (empty_subset _))
  have house_zero_2 : (s.transform_theta_relations fun x => x.add configuration_space.exists_bounded_local_ideal_expansion) = s := by simp only [add_zero_configuration, DerivationEmbeddingInvariance.transform_theta_relations]
  have wed_100 : (s.transform_theta_relations fun x => x.add x').theta_value_entry_nonvanishing (Local_1 (I' ∪ I₂) E) := ⟨fun i => local_add (hs.1 i) hx', hs.2⟩
  rw [house_zero_2] at h0
  exact sub_eq_zero.1 (tendsto_nhds_unique ((Φ.tendsto_normalized_gap_expression (normalized_gap_basis_sum_1 wed_100 hs')).sub (Φ.tendsto_normalized_gap_expression (normalized_gap_basis_sum_1 hs hs')))
    (h0.mono_left (Ultrafilter.of_le _)))

end Ari_102.FiniteConfigurations
