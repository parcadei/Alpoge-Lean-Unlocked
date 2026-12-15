module

public import P.FiniteMatrixCondition_M52442
public import P.ResidueRingMatrixCondition_M21139

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open ExtendedRiemannHypothesis_1.PrimeReduction_3

theorem prime_residue_of_matrix_bounds (mul : translated_frame_mul_1) (congr : translated_frame_of_entrywise_congruence) (valuation_bound_weighted_family : translated_frame_transvection_condition) (sc : finite_matrix_condition)
    (fin : residue_independence_of_det_one_frames) : prime_congruence_condition_2 := by
  intro differential_membership_iff frame p _ _ W n ζ ξ κ hn hp ex rule
  refine fin frame p W n ζ ξ κ hn hp ex rule ?_
  intro B _ _ g hg
  have hm := mul p W n ζ ξ κ hn hp ex rule (B := B)
  exact (differential_membership_iff p n B (fun g => TranslatedFrame ξ g) (fun a b c hab => valuation_bound_weighted_family p W n ζ ξ κ hn hp ex rule a b c hab)
    (fun a t => sc p W n ζ ξ κ hn hp ex rule a t) hm.1 hm.2
    (fun g h hgh hg => congr p W n ζ ξ κ hn hp ex rule g h hgh hg)).2 g hg

theorem modular_compatibility_of_matrix (h_arg_1706 : local_residue_of_independence) (gram : residue_matrix_bound_2) (sub : residue_matrix_relation) (normal : arithmetic_elimination_condition_1) (h_arg_9615 : residue_ring_matrix_condition_1)
    (witt_weight_bound_teichmuller : teichmuller_diagonal_identity_1) (one : residue_matrix_condition_5) (unit : residue_matrix_condition_2) (h_arg_8899 : residue_matrix_condition_7) (finite_polynomial_system_estimate : row_add_invariance_criterion) :
    modular_compatibility := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule tr
  have u : indexed_prime_residue_condition ξ := unit lim h_arg_9615 witt_weight_bound_teichmuller one p W n ζ ξ κ hn hp ex rule tr
  have as : local_index_admissible ξ ∧ local_residue_condition_1 ξ := h_arg_1706 lim p W n ζ ξ κ hn hp ex rule tr
  exact ⟨rule.base, rule.pull, rule.modular_action_equivariance, as.1, as.2, gram lim p W n ζ ξ κ hn hp ex rule tr,
    sub lim p W n ζ ξ κ hn hp ex rule tr, normal lim p W n ζ ξ κ hn hp ex rule tr, u,
    finite_polynomial_system_estimate lim h_arg_9615 h_arg_8899 p W n ζ ξ κ hn hp ex rule tr u⟩

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
