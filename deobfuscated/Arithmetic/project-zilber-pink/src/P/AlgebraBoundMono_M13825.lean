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

theorem Local_1.move {x : configuration_space indexed_three_by_three_matrix} (hx : Local_1 I E x) {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)}
    (hg : Renaming g I) :
    Local_1 I E (x.move g) :=
  locality_of_renaming hx hg

section aux
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

private theorem theta_tensor_bound_mono_add {φ : BoundedTensorFunctional (real_matrix_index E)} {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} {j : ℕ}
    {L c : ℝ} (hc : Fintype.card ρ' = Fintype.card ρ)
    (h : Nonempty ρ → theta_tensor_value φ s' I j ≤ theta_tensor_value φ s I j + c) :
    theta_tensor_bound φ s' I j L ≤ theta_tensor_bound φ s I j L + Fintype.card ρ * c := by
  unfold theta_tensor_bound
  rw [hc, ← mul_add]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · have := h hρ
    dsimp only [theta_tensor_value] at this
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

private theorem theta_tensor_bound_congr {φ : BoundedTensorFunctional (real_matrix_index E)} {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} {j : ℕ}
    {L : ℝ} (hc : Fintype.card ρ' = Fintype.card ρ)
    (h : Nonempty ρ → theta_tensor_value φ s' I j = theta_tensor_value φ s I j) :
    theta_tensor_bound φ s' I j L = theta_tensor_bound φ s I j L := by
  unfold theta_tensor_bound
  rw [hc]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · congr 2
    exact h hρ

private theorem theta_tensor_value_upper_bound [Nonempty ρ] (φ : BoundedTensorFunctional (real_matrix_index E)) (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (j : ℕ) (L : ℝ) :
    theta_tensor_value φ s I j =
    theta_tensor_bound φ s I j L / Fintype.card ρ + L * (Real.log (Fintype.card ρ) + CompatibleLieEmbedding I j) := by
  rw [theta_tensor_bound, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  ring

variable [DecidableEq ρ] [DecidableEq ρ'] (Φ : FlatTensorRepresentation F I E)

private theorem FlatTensorRepresentation.quadratic_form_zero_of_normalized_basis [IsEmpty ρ] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) :
    Φ.q s = 0 :=
  limit_eq_of_eventually_eq_1 (Φ.tendsto_normalized_gap_expression hs) tendsto_const_nhds (.of_forall fun _ => by simp [theta_tensor_bound])

private theorem FlatTensorRepresentation.witt_filtration_add {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'}
    (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) (hs' : s'.theta_value_entry_nonvanishing (Local_1 I E)) (h : IsEmpty ρ ∨ IsEmpty ρ') :
    Φ.q (s.pol_100 s') = Φ.q s + Φ.q s' := by
  have hss := normalized_gap_basis_sum_1 hs hs'
  rcases h with hρ | hρ
  · have wed_100 : s.v = 0 := Subsingleton.elim _ _
    rw [Φ.quadratic_form_zero_of_normalized_basis hs, zero_add]
    refine limit_eq_of_eventually_eq_1 (Φ.tendsto_normalized_gap_expression hss) (Φ.tendsto_normalized_gap_expression hs') ?_
    filter_upwards [eventually_pos_and_ge #I] with p hp
    refine theta_tensor_bound_congr (by simp [Fintype.card_sum]) fun hn => ?_
    rw [← theta_tensor_value_zero_left _ s (normalized_gap_basis_ne_zero hs') hp.2, ← wed_100]
    rfl
  · have wed_100 : s'.v = 0 := Subsingleton.elim _ _
    rw [Φ.quadratic_form_zero_of_normalized_basis hs', add_zero]
    refine limit_eq_of_eventually_eq_1 (Φ.tendsto_normalized_gap_expression hss) (Φ.tendsto_normalized_gap_expression hs) ?_
    filter_upwards [eventually_pos_and_ge #I] with p hp
    refine theta_tensor_bound_congr (by simp [Fintype.card_sum]) fun hn => ?_
    rw [← theta_tensor_value_zero_right _ s' (normalized_gap_basis_ne_zero hs) hp.2, ← wed_100]
    rfl

end aux

namespace FlatTensorRepresentation
variable (Φ : FlatTensorRepresentation F I E)

theorem algebra_bound_mono : integral_matrix_criterion I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' p p' q hs hs' hpp hpp' wed_100 hq
  beta_reduce
  have hc := Matrix.square_of_invertible p p' hpp hpp'
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have := Fintype.card_eq_zero_iff.1 (hc.trans Fintype.card_eq_zero)
    rw [Φ.quadratic_form_zero_of_normalized_basis hs', Φ.quadratic_form_zero_of_normalized_basis hs]
  have : Nonempty ρ' := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
  obtain ⟨K₀, hK₀⟩ := functional_coordinate_bound Φ (gap_basis_pos hs)
  refine le_of_eventual_error_bound (Φ.tendsto_normalized_gap_expression hs') (Φ.tendsto_normalized_gap_expression hs)
    (Fintype.card ρ * (Real.log (Fintype.card κ') * K₀)) 0 ?_
  filter_upwards [eventually_pos_and_ge #I] with n hp
  have := theta_tensor_bound_mono_add (L := n.1) hc fun _ =>
    theta_comparison_of_matrix (Φ.Φ n) p q wed_100 hq (normalized_gap_basis_ne_zero hs) (normalized_gap_basis_ne_zero hs') hp.2
  rw [zero_div, add_zero]
  nlinarith [hK₀ n,
    mul_nonneg (Nat.cast_nonneg (Fintype.card ρ)) (Real.log_natCast_nonneg (Fintype.card κ'))]

theorem theta_matrix_property : normalized_gap_basis_inequality I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s u s' hs hs' hb
  refine le_of_eventual_error_bound (Φ.tendsto_normalized_gap_expression (normalized_gap_basis_sum_1 hs hs')) (Φ.tendsto_normalized_gap_expression hb) 0 0 ?_
  filter_upwards [eventually_pos_and_ge #I] with p hp
  have := theta_tensor_bound_mono_add (c := 0) (L := p.1) rfl fun _ =>
    (theta_sum_le_balanced (Φ.Φ p) s u s' (normalized_gap_basis_ne_zero (normalized_gap_basis_sum_1 hs hs')) hp.2).trans_eq (add_zero _).symm
  rw [zero_div]
  linarith

theorem theta_finite_comparison : theta_pair_renaming_invariance I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' g hs hs' hg
  have hm : (s.transform_theta_relations (configuration_space.move g)).theta_value_entry_nonvanishing (Local_1 I E) := ⟨fun i => (hs.1 i).move hg, hs.2⟩
  refine limit_eq_of_eventually_eq_1 (Φ.tendsto_normalized_gap_expression (normalized_gap_basis_sum_1 hm hs')) (Φ.tendsto_normalized_gap_expression (normalized_gap_basis_sum_1 hs hs')) ?_
  filter_upwards [eventually_pos_and_ge #I] with p hp
  refine theta_tensor_bound_congr rfl fun hn => theta_move_sum_eq _ s s' hg ?_ hp.2
  rcases nonempty_sum.1 hn with h | h
  exacts [.inl (normalized_gap_basis_ne_zero hs), .inr (normalized_gap_basis_ne_zero hs')]

theorem quadratic_sub_le : matrix_integral_condition I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' hs hs'
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact (Φ.witt_filtration_add hs hs' (.inl hρ)).le
  rcases isEmpty_or_nonempty ρ' with h_loc_17569 | h_loc_17569
  · exact (Φ.witt_filtration_add hs hs' (.inr h_loc_17569)).le
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  obtain ⟨K', hK'⟩ := Φ.bdd s' hs'
  obtain ⟨C, hC⟩ := exists_uniform_linear_error_bound Φ (gap_basis_pos hs)
  have hb : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have hb' : (1 : ℝ) ≤ Fintype.card ρ' := Nat.one_le_cast.2 Fintype.card_pos
  have hB := Real.mul_log_nonneg (show (1 : ℝ) ≤ Fintype.card ρ + Fintype.card ρ' by linarith)
  refine le_of_eventual_error_bound (Φ.tendsto_normalized_gap_expression (normalized_gap_basis_sum_1 hs hs'))
    ((Φ.tendsto_normalized_gap_expression hs).add (Φ.tendsto_normalized_gap_expression hs'))
    (((Fintype.card ρ : ℝ) + Fintype.card ρ') *
      Real.log ((Fintype.card ρ : ℝ) + Fintype.card ρ') * C) (2 * max K K' ^ 2) ?_
  filter_upwards [eventually_pos_and_ge #I, hK, hK', tendsto_model_first_at_top.eventually_ge_atTop (max K K')]
    with p hp ht ht' hM
  have hL : (0 : ℝ) < p.1 := Nat.cast_pos.2 hp.1
  obtain ⟨h_loc_10339, analytic_polynomial_condition_13⟩ := hC p hp.1
  have parabolic_lie_automorphism_exp_of_nilpotent_ad :=
    exp_theta_sum_le (Φ.Φ p) (normalized_gap_basis_ne_zero hs) (normalized_gap_basis_ne_zero hs') hp.2 (hL.trans_le h_loc_10339)
  rw [theta_tensor_value_upper_bound _ s _ p.1, theta_tensor_value_upper_bound _ s' _ p.1] at parabolic_lie_automorphism_exp_of_nilpotent_ad
  have key := exp_normalized_bound hL h_loc_10339 hM hb hb' (ht.trans (le_max_left _ _))
    (ht'.trans (le_max_right _ _)) parabolic_lie_automorphism_exp_of_nilpotent_ad
  dsimp only [theta_tensor_value] at key
  rw [theta_tensor_bound, Fintype.card_sum, Nat.cast_add]
  linarith [mul_nonneg hB (sub_nonneg.2 analytic_polynomial_condition_13)]

theorem theta_sum_property : theta_self_pair_eq_twice I E Φ.q := by
  intro ρ κ _ _ _ s hs
  beta_reduce
  refine le_antisymm ((Φ.quadratic_sub_le s s hs hs).trans_eq (two_mul _).symm) ?_
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Φ.witt_filtration_add hs hs (.inl hρ), two_mul]
  obtain ⟨C, hC⟩ := exists_uniform_linear_error_bound Φ (gap_basis_pos hs)
  refine le_of_eventual_error_bound ((Φ.tendsto_normalized_gap_expression hs).const_mul 2) (Φ.tendsto_normalized_gap_expression (normalized_gap_basis_sum_1 hs hs)) 0 0 ?_
  filter_upwards [eventually_pos_and_ge #I] with p hp
  have hd := theta_double (Φ.Φ p) (normalized_gap_basis_ne_zero hs) hp.2
  rw [functional_univ_eq_total Φ hp.1] at hd
  dsimp only [theta_tensor_value] at hd
  rw [theta_tensor_bound, theta_tensor_bound, Fintype.card_sum, hd, zero_div, zero_mul, add_zero, add_zero, Nat.cast_add,
    ← two_mul, Real.log_mul two_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  nlinarith [(hC p hp.1).1,
    mul_nonneg (Nat.cast_nonneg (Fintype.card ρ)) (Real.log_nonneg one_le_two)]

theorem theta_scaling_of_val {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (h : ∀ p : ℕ × ℕ, 0 < p.1 → ∀ {X : real_matrix_index E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ),
      T ≠ 0 → (Φ.Φ p).val ((ℓ : ℚ) • T) = (Φ.Φ p).val T - 1) : integral_matrix_level_condition_1 I E Φ.q ℓ := by
  intro ρ κ _ _ _ _ s i hs hs'
  refine limit_eq_of_eventually_eq_1 (Φ.tendsto_normalized_gap_expression hs') (Φ.tendsto_normalized_gap_expression hs) ?_
  filter_upwards [eventually_pos_and_ge #I] with p hp
  refine theta_tensor_bound_congr rfl fun _ => theta_coordinate_normalization _ s i ℓ (by exact_mod_cast hℓ) (fun T hT => ?_)
    (normalized_gap_basis_ne_zero hs) (normalized_gap_basis_ne_zero hs') hp.2
  rw [Int.cast_natCast]
  exact h p hp.1 T hT

end FlatTensorRepresentation
end Ari_102.FiniteConfigurations
