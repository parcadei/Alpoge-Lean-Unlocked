module

public import P.FlatTensorRepresentation_M30288
public import P.ScaledPairSumEqIff_M89896
import P.EventuallyPosAndGe_M79016
import P.NormalizedGapBasisSum_M46504

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {F : Flat} {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ}

section context
open FiniteConfigurations_2
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ']

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
private theorem normalized_gap_basis_sum_1 {Q : configuration_space indexed_three_by_three_matrix → Prop} {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'}
    (hs : s.theta_value_entry_nonvanishing Q) (hs' : s'.theta_value_entry_nonvanishing Q) : (s.pol_100 s').theta_value_entry_nonvanishing Q :=
  FiniteProductBounds.normalized_gap_basis_sum_1 hs hs'

private theorem local_zero_of_positive (hE : ∀ a ∈ E, 0 < a) : Local_1 I E configuration_space.exists_bounded_local_ideal_expansion :=
  ⟨⟨⟨∅, coefficient_order_condition.empty_configuration_filtration⟩, fun t ht => by simp [coefficient_order_condition.configuration_step_apply, ht]⟩,
    coefficient_order_condition.finite_left_continuous_filtration_mono_1 coefficient_order_condition.empty_configuration_filtration (empty_subset I), hE,
    fun s t hs hst _ => by simp [coefficient_order_condition.configuration_step_apply, hs.not_ge, (hs.trans_le hst).not_ge]⟩

private theorem add_zero_configuration (x : configuration_space indexed_three_by_three_matrix) : x.add configuration_space.exists_bounded_local_ideal_expansion = x := by
  funext t
  by_cases ht : t ≤ 0 <;> simp [configuration_space.add, coefficient_order_condition.configuration_step_apply, ht]

private theorem FlatTensorRepresentation.representation_tensor_moment (Φ : FlatTensorRepresentation F I E) (p : ℕ × ℕ) : tensor_moment_formula (Φ.Φ p) p.2 p.1 := by
  intro S hS
  have : Nonempty S := ⟨⟨_, hS⟩⟩
  exact (Φ.prod_scaled_conjugates_eq_minpoly p S).trans (F.eval_eq_half_support_integral _)

private theorem FlatTensorRepresentation.disjoint_tensor_comparison {I₁ I₂ : Finset indexed_three_by_three_matrix} (hd : Disjoint I₁ I₂)
    (Φ : FlatTensorRepresentation F (I₁ ∪ I₂) E) {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'}
    (hs : s.theta_value_entry_nonvanishing (Local_1 (I₁ ∪ I₂) E)) (hs' : s'.theta_value_entry_nonvanishing (Local_1 (I₁ ∪ I₂) E))
    (h : s.power_series_evaluation_condition I₁) {x' x'' : configuration_space indexed_three_by_three_matrix} (hx' : Local_1 (I₁ ∪ I₂) E x') (h' : x'.FiniteLeftContinuousFiltration I₂)
    (hx'' : Local_1 (I₁ ∪ I₂) E x'') (h'' : x''.FiniteLeftContinuousFiltration I₂) :
    Tendsto (fun p : ℕ × ℕ =>
      theta_tensor_bound (Φ.Φ p) ((s.transform_theta_relations fun x => x.add x').pol_100 s') (I₁ ∪ I₂) p.2 p.1 -
      theta_tensor_bound (Φ.Φ p) ((s.transform_theta_relations fun x => x.add x'').pol_100 s') (I₁ ∪ I₂) p.2 p.1)
      model_lifting_principles_1 (𝓝 0) := by
  rcases isEmpty_or_nonempty (ρ ⊕ ρ') with hr | hr
  · exact tendsto_const_nhds.congr fun p => by simp [theta_tensor_bound]
  have eva_108 : ∀ j, #(I₁ ∪ I₂) ≤ j →
      (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (theta_direction_system s' (I₁ ∪ I₂) E j).c u ≠ 0 := by
    intro j hj
    rcases hr with ⟨r | r⟩
    · obtain ⟨i, hi⟩ := hs.2 r
      exact .inl ⟨r, i, by simp [hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 r
      exact .inr ⟨(r, i, (CMFieldProperties_1.nonempty_blowup_comparison hj).some), by simp [theta_direction_system, hi]⟩
  have key : ∀ {a a' b b' m X e e' : ℝ}, a = a' → b = b' → |a' - m| ≤ e → |b' - m| ≤ e' →
      ‖(Fintype.card (ρ ⊕ ρ') : ℝ) * (a - X) - Fintype.card (ρ ⊕ ρ') * (b - X)‖ ≤
        Fintype.card (ρ ⊕ ρ') * (e + e') := by
    rintro a _ b _ m X e e' rfl rfl h1 h2
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, Nat.abs_cast, sub_sub_sub_cancel_right]
    gcongr
    exact (abs_sub_le a m b).trans (add_le_add h1 (abs_sub_comm m b ▸ h2))
  obtain ⟨K₁, K₁', h₁⟩ := exists_common_filtration_refinement (ρ := ρ) hd hs.1 hx' h h'
  obtain ⟨K₂, K₂', h₂⟩ := exists_common_filtration_refinement (ρ := ρ) hd hs.1 hx'' h h''
  have hc := ((tendsto_model_error_zero K₁ K₁').add (tendsto_model_error_zero K₂ K₂')).const_mul
    (Fintype.card (ρ ⊕ ρ') : ℝ)
  rw [add_zero, mul_zero] at hc
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [eventually_pos_and_ge (#(I₁ ∪ I₂) + 1)] with p ⟨hL, hj⟩
  have hj' : #(I₁ ∪ I₂) ≤ p.2 := by omega
  exact key (theta_error_of_filtration_sum _ (s.transform_theta_relations fun x => x.add x') s' hj' (eva_108 _ hj'))
    (theta_error_of_filtration_sum _ (s.transform_theta_relations fun x => x.add x'') s' hj' (eva_108 _ hj'))
    (h₁ p.2 p.1 _ s.β hj (Nat.cast_pos.2 hL) (Φ.representation_tensor_moment p))
    (h₂ p.2 p.1 _ s.β hj (Nat.cast_pos.2 hL) (Φ.representation_tensor_moment p))

end context

theorem FlatTensorRepresentation.flat_tensor_finite_condition (Φ : FlatTensorRepresentation F I E) : theta_pair_translation_invariance I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h hx' h' hd h1 h2
  obtain ⟨K, rfl, hK, hK'⟩ : ∃ K, K ∪ I₂ = I ∧ Disjoint K I₂ ∧ I₁ ⊆ K :=
    ⟨I \ I₂, sdiff_union_of_subset h2, sdiff_disjoint, subset_sdiff.2 ⟨h1, hd⟩⟩
  have e : s.transform_theta_relations (fun x => x.add configuration_space.exists_bounded_local_ideal_expansion) = s := by
    cases s
    simp [DerivationEmbeddingInvariance.transform_theta_relations, add_zero_configuration]
  have wed_100 : (s.transform_theta_relations fun x => x.add x').theta_value_entry_nonvanishing (Local_1 (K ∪ I₂) E) :=
    ⟨fun i => local_add (hs.1 i) hx', hs.2⟩
  have t := Φ.disjoint_tensor_comparison hK hs hs' (fun i => coefficient_order_condition.finite_left_continuous_filtration_mono_1 (h i) hK') hx' h'
    (local_zero_of_positive hx'.2.2.1) (coefficient_order_condition.finite_left_continuous_filtration_mono_1 coefficient_order_condition.empty_configuration_filtration (empty_subset _))
  rw [e] at t
  exact sub_eq_zero.1 (tendsto_nhds_unique ((Φ.tendsto_normalized_gap_expression (normalized_gap_basis_sum_1 wed_100 hs')).sub
    (Φ.tendsto_normalized_gap_expression (normalized_gap_basis_sum_1 hs hs'))) (t.mono_left (Ultrafilter.of_le _)))

end Ari_102.FiniteConfigurations
