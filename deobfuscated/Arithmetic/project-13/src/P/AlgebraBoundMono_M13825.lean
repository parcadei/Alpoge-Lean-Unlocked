module

public import P.FlatTensorRepresentation_M30288
import P.ImageCardEqOfMatchingFibers_M76029
import P.NormalizedGapBasisSum_M46504

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
open FiniteProductBounds FiniteConfigurations_2
variable {F : Flat} {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ}

theorem Local_1.move {x : configuration_space indexed_three_by_three_matrix} (hx : Local_1 I E x) {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)} (hg : Renaming g I) :
    Local_1 I E (x.move g) := locality_of_renaming hx hg

section aux
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

private theorem theta_tensor_bound_mono_add {φ : BoundedTensorFunctional (real_matrix_index E)} {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} {j : ℕ} {L c : ℝ}
    (hc : Fintype.card ρ' = Fintype.card ρ) (h : Nonempty ρ → theta_tensor_value φ s' I j ≤ theta_tensor_value φ s I j + c) :
    theta_tensor_bound φ s' I j L ≤ theta_tensor_bound φ s I j L + Fintype.card ρ * c := by
  rw [theta_tensor_bound, theta_tensor_bound, hc, ← mul_add]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · exact mul_le_mul_of_nonneg_left (by linarith [h hρ]) (Nat.cast_nonneg _)

private theorem theta_tensor_bound_congr {φ : BoundedTensorFunctional (real_matrix_index E)} {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} {j : ℕ} {L : ℝ}
    (hc : Fintype.card ρ' = Fintype.card ρ) (h : Nonempty ρ → theta_tensor_value φ s' I j = theta_tensor_value φ s I j) :
    theta_tensor_bound φ s' I j L = theta_tensor_bound φ s I j L := by
  rw [theta_tensor_bound, theta_tensor_bound, hc]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · exact congrArg (fun a => _ * (a - _)) (h hρ)

private theorem theta_tensor_value_upper_bound [Nonempty ρ] (φ : BoundedTensorFunctional (real_matrix_index E)) (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (j : ℕ) (L : ℝ) : theta_tensor_value φ s I j =
    theta_tensor_bound φ s I j L / Fintype.card ρ + L * (Real.log (Fintype.card ρ) + CompatibleLieEmbedding I j) := by
  rw [theta_tensor_bound, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), sub_add_cancel]

variable [DecidableEq ρ] [DecidableEq ρ'] (Φ : FlatTensorRepresentation F I E)

private theorem FlatTensorRepresentation.quadratic_form_zero_of_normalized_basis [IsEmpty ρ] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) : Φ.q s = 0 :=
  limit_eq_of_eventually_eq_1 (Φ.tendsto_normalized_gap_expression hs) tendsto_const_nhds (.of_forall fun _ => by simp [theta_tensor_bound])

private theorem FlatTensorRepresentation.witt_filtration_add {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (hs : s.theta_value_entry_nonvanishing (Local_1 I E))
    (hs' : s'.theta_value_entry_nonvanishing (Local_1 I E)) (h : IsEmpty ρ ∨ IsEmpty ρ') : Φ.q (s.pol_100 s') = Φ.q s + Φ.q s' := by
  rcases h with h | h
  · rw [Φ.quadratic_form_zero_of_normalized_basis hs, zero_add]
    refine limit_eq_of_eventually_eq_1 (Φ.tendsto_normalized_gap_expression (normalized_gap_basis_sum_1 hs hs')) (Φ.tendsto_normalized_gap_expression hs')
      ((eventually_pos_and_ge #I).mono fun p hp => theta_tensor_bound_congr (by simp) fun _ => ?_)
    rw [← theta_tensor_value_zero_left _ s (normalized_gap_basis_ne_zero hs') hp.2, ← Subsingleton.elim s.v 0]
    rfl
  · rw [Φ.quadratic_form_zero_of_normalized_basis hs', add_zero]
    refine limit_eq_of_eventually_eq_1 (Φ.tendsto_normalized_gap_expression (normalized_gap_basis_sum_1 hs hs')) (Φ.tendsto_normalized_gap_expression hs)
      ((eventually_pos_and_ge #I).mono fun p hp => theta_tensor_bound_congr (by simp) fun _ => ?_)
    rw [← theta_tensor_value_zero_right _ s' (normalized_gap_basis_ne_zero hs) hp.2, ← Subsingleton.elim s'.v 0]
    rfl

end aux

namespace FlatTensorRepresentation
variable (Φ : FlatTensorRepresentation F I E)

theorem algebra_bound_mono : integral_matrix_criterion I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' p p' q hs hs' h h' wed_100 hq
  have hc : Fintype.card ρ' = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rwa [h, h', Matrix.trace_one, Matrix.trace_one, Nat.cast_inj] at this
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have : IsEmpty ρ' := Fintype.card_eq_zero_iff.1 (hc.trans Fintype.card_eq_zero)
    exact ((Φ.quadratic_form_zero_of_normalized_basis hs').trans (Φ.quadratic_form_zero_of_normalized_basis hs).symm).le
  have : Nonempty ρ' := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
  obtain ⟨K, hK⟩ := functional_coordinate_bound Φ (gap_basis_pos hs)
  refine le_of_eventual_error_bound (Φ.tendsto_normalized_gap_expression hs') (Φ.tendsto_normalized_gap_expression hs) (Fintype.card ρ * (Real.log (Fintype.card κ') * K)) 0
    ((eventually_pos_and_ge #I).mono fun r hr => ?_)
  rw [zero_div, add_zero, mul_assoc, mul_assoc]
  refine theta_tensor_bound_mono_add hc fun _ => (theta_comparison_of_matrix _ p q wed_100 hq (normalized_gap_basis_ne_zero hs) (normalized_gap_basis_ne_zero hs') hr.2).trans ?_
  linarith [mul_le_mul_of_nonneg_left (hK r) (Real.log_natCast_nonneg (Fintype.card κ'))]

theorem theta_matrix_property : normalized_gap_basis_inequality I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s u s' hs hs' hu
  have hsum := normalized_gap_basis_sum_1 hs hs'
  refine le_of_tendsto_of_tendsto (Φ.tendsto_normalized_gap_expression hsum) (Φ.tendsto_normalized_gap_expression hu)
    (((eventually_pos_and_ge #I).mono fun p hp => ?_).filter_mono (Ultrafilter.of_le _))
  simpa using theta_tensor_bound_mono_add (c := 0) rfl fun _ =>
    (theta_sum_le_balanced (Φ.Φ p) s u s' (normalized_gap_basis_ne_zero hsum) hp.2).trans_eq (add_zero _).symm

theorem theta_finite_comparison : theta_pair_renaming_invariance I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' g hs hs' hg
  have hm : (s.transform_theta_relations (configuration_space.move g)).theta_value_entry_nonvanishing (Local_1 I E) := ⟨fun i => (hs.1 i).move hg, hs.2⟩
  refine limit_eq_of_eventually_eq_1 (Φ.tendsto_normalized_gap_expression (normalized_gap_basis_sum_1 hm hs')) (Φ.tendsto_normalized_gap_expression (normalized_gap_basis_sum_1 hs hs'))
    ((eventually_pos_and_ge #I).mono fun p hp => theta_tensor_bound_congr rfl fun hρ => theta_move_sum_eq _ s s' hg ?_ hp.2)
  rcases nonempty_sum.1 hρ with _ | _
  exacts [.inl (normalized_gap_basis_ne_zero hs), .inr (normalized_gap_basis_ne_zero hs')]

theorem quadratic_sub_le : matrix_integral_condition I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' hs hs'
  by_cases hρ : IsEmpty ρ ∨ IsEmpty ρ'
  · exact (Φ.witt_filtration_add hs hs' hρ).le
  obtain ⟨_, _⟩ : Nonempty ρ ∧ Nonempty ρ' := by simpa [not_or] using hρ
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  obtain ⟨K', hK'⟩ := Φ.bdd s' hs'
  obtain ⟨C, hC⟩ := exists_uniform_linear_error_bound Φ (gap_basis_pos hs)
  set B : ℝ := Fintype.card ρ + Fintype.card ρ'
  have hb : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have hb' : (1 : ℝ) ≤ Fintype.card ρ' := Nat.one_le_cast.2 Fintype.card_pos
  have hB : 0 ≤ B * Real.log B := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  refine le_of_eventual_error_bound (Φ.tendsto_normalized_gap_expression (normalized_gap_basis_sum_1 hs hs')) ((Φ.tendsto_normalized_gap_expression hs).add (Φ.tendsto_normalized_gap_expression hs'))
    (B * Real.log B * C) (2 * max K K' ^ 2) ?_
  filter_upwards [eventually_pos_and_ge #I, hK, hK', tendsto_model_first_at_top.eventually_ge_atTop (max K K')] with p hp h1 h2 hL
  have h_lt_325 : (0 : ℝ) < p.1 := Nat.cast_pos.2 hp.1
  obtain ⟨hG, hG'⟩ := hC p hp.1
  have h := exp_theta_sum_le (Φ.Φ p) (normalized_gap_basis_ne_zero hs) (normalized_gap_basis_ne_zero hs') hp.2 (h_lt_325.trans_le hG)
  rw [theta_tensor_value_upper_bound _ s _ p.1, theta_tensor_value_upper_bound _ s' _ p.1] at h
  have h3 := exp_normalized_bound h_lt_325 hG hL hb hb' (h1.trans (le_max_left ..)) (h2.trans (le_max_right ..)) h
  rw [theta_tensor_bound, Fintype.card_sum, Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hG') hB]

theorem theta_sum_property : theta_self_pair_eq_twice I E Φ.q := by
  intro ρ κ _ _ _ s hs
  refine le_antisymm ((Φ.quadratic_sub_le s s hs hs).trans_eq (two_mul _).symm) ?_
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ((Φ.witt_filtration_add hs hs (.inl hρ)).trans (two_mul _).symm).ge
  obtain ⟨C, hC⟩ := exists_uniform_linear_error_bound Φ (gap_basis_pos hs)
  refine le_of_tendsto_of_tendsto ((Φ.tendsto_normalized_gap_expression hs).const_mul 2) (Φ.tendsto_normalized_gap_expression (normalized_gap_basis_sum_1 hs hs))
    (((eventually_pos_and_ge #I).mono fun p hp => ?_).filter_mono (Ultrafilter.of_le _))
  have hb : (0 : ℝ) < Fintype.card ρ := Nat.cast_pos.2 Fintype.card_pos
  have h := theta_double (Φ.Φ p) (normalized_gap_basis_ne_zero hs) hp.2
  have h2 := mul_le_mul_of_nonneg_left (hC p hp.1).1 (mul_nonneg hb.le (Real.log_nonneg one_le_two))
  rw [theta_tensor_value, theta_tensor_value, functional_univ_eq_total Φ hp.1] at h
  simp only [theta_tensor_bound, h, Fintype.card_sum, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hb.ne']
  linarith

theorem theta_scaling_of_val {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (h : ∀ p : ℕ × ℕ, 0 < p.1 → ∀ {X : real_matrix_index E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      (Φ.Φ p).val ((ℓ : ℚ) • T) = (Φ.Φ p).val T - 1) : integral_matrix_level_condition_1 I E Φ.q ℓ := by
  intro ρ κ _ _ _ _ s i hs hs'
  exact limit_eq_of_eventually_eq_1 (Φ.tendsto_normalized_gap_expression hs') (Φ.tendsto_normalized_gap_expression hs) ((eventually_pos_and_ge #I).mono fun p hp =>
    theta_tensor_bound_congr rfl fun _ => theta_coordinate_normalization _ s i ℓ (Nat.cast_ne_zero.2 hℓ) (h p hp.1) (normalized_gap_basis_ne_zero hs)
      (normalized_gap_basis_ne_zero hs') hp.2)

end FlatTensorRepresentation
end Ari_102.FiniteConfigurations
