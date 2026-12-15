import P.LatticePairComparisonLeIterate_M01878
import P.CombineIterateBounds_M64447
import P.ExplicitNumberFieldMatrixBound_M83392
import P.IterateAckLeSucc_M12325

namespace w_arith.NatBounds.FiniteEnumeration_12

open w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.PolynomialRelations_11 w_arith.AbelianHeights_1.RankOneRootRelations w_arith.V.EffectiveForm_1 w_arith.NatBounds.CommonModulusApproximation_1 NumberFieldEmbeddings_1
open w_arith.number_field_absolute_value_condition_33 (projective_image_extension_degree_bound field_bound_le_ack_iterate)

variable {m m' c b x : ℕ}

theorem iterate_ack_mono (h : m ≤ m') (i b : ℕ) : (ack m)^[i] b ≤ (ack m')^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ack_mono_right m ih).trans (ack_mono_left _ h)

theorem prime_power_window_ack (hm : 4 ≤ m) : Num_100 (ack m)^[5] :=
  ⟨(ack_mono_right m).iterate 5, fun b => (field_bound_le_ack_iterate b).trans (iterate_ack_mono hm 5 b)⟩

theorem ackermann_iterate_absorption (hm : 4 ≤ m) (hx : x ≤ ((ack m)^[5])^[c] b) (hc : c ≤ 10 ^ 9) : x ≤ (ack (m + 1))^[5] b :=
  have h := prime_power_window_ack hm
  hx.trans ((h.iterate_le_jump_2 (h.up (hc.trans (h.third_iterate_lower_bound b)) (by omega))).trans
    (jump_le_iterate_ack hm (fun _ => le_rfl) b))

theorem packing_bound_le_pow_two (k : ℕ) : E.constantZero_1 k ≤ (ack 5)^[5] k := by
  have h := prime_power_window_ack (le_refl 4)
  have small : E.finite_set_log_bound.rooted_direction_relation 0 (k + 20) 0 k :=
    E.finite_set_log_bound.filtered_model_lift_of_le_pow (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have h₁ : E.constantZero_1 k ≤ ack 4 (8 + (k + 20 + 130)) :=
    le_trans (E.finite_set_log_bound.filtered_model_lift_zero (by omega) small) (tower_le_ack 8 (k + 20 + 130))
  have h₂ : k + 158 ≤ ((ack 4)^[5])^[2 + 1] k := h.lev_100 (h.le_iterate_of_growth 2 k) (parameter_expression_le_pow h (by omega) le_rfl)
  have h₃ : ∀ t, ack 4 t ≤ (ack 4)^[5] t := fun t => Function.id_le_iterate_of_id_le
    (fun s => (lt_ack_right 4 s).le) 4 (ack 4 t)
  refine ackermann_iterate_absorption le_rfl (c := 2 + 1 + 1) (h₁.trans ?_) (by omega)
  rw [show 8 + (k + 20 + 130) = k + 158 by omega]
  exact growth_of_pointwise_le h h₃ h₂

theorem integral_bound_le_iterated_ackermann (t : ℕ) : projective_image_extension_degree_bound t ≤ (ack 10)^[5] t := iterate_jump_le_ack field_bound_le_ack_iterate 6 t

theorem matrix_bound_le_iterate_ack (t : ℕ) : degree_bound_sequence (height_slope_bound matrix_differential_bound) t ≤ (ack 14)^[5] t := by
  have h := prime_power_window_ack (show 4 ≤ 10 by omega)
  have base : ∀ b, projective_image_extension_degree_bound b + ∑ j ∈ Finset.range (b + 1), height_slope_bound matrix_differential_bound j ≤ (ack 11)^[5] b :=
    fun b => ackermann_iterate_absorption (by omega) (h.lev_100 (h.up (i := 1) (integral_bound_le_iterated_ackermann b) (by omega))
      (bound_of_disjoint_prime_supports h (n := 2 + 1) 4992 (h.lev_100 (h.le_iterate_of_growth 2 b) (parameter_expression_le_pow h (by omega) le_rfl)) fun _ hi =>
        slope_bound_le_iterate h (fun _ _ _ hx hy => h.up (matrix_differential_le_iterate h hx hy) (by omega)) hi)) (by omega)
  have h₁ := jump_le_iterate_ack (by omega) base
  have h₂ := jump_le_iterate_ack (by omega) h₁
  have h₃ := jump_le_iterate_ack (by omega) h₂ t
  rwa [degree_bound_sequence, Function.iterate_succ_apply' jump_1, Function.iterate_succ_apply' jump_1, Function.iterate_one]

section
variable {H S G G₁ : ℕ → ℕ} {n y z u : ℕ} (h : Num_100 H)
include h

theorem computable_bound_le_iterate (hS : growth_condition_for_two_sequences H b 4 S) (hB : growth_condition_for_two_sequences H b 1 E.constantZero_1) (hG : growth_condition_for_two_sequences H b 1 G) (hG₁ : growth_condition_for_two_sequences H b 1 G₁)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    composite_growth_bound_1 S G G₁ x y z u ≤ H^[n + 6806] b := by
  unfold composite_growth_bound_1
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply hS
    | apply hB | apply hG | apply hG₁ | apply matrix_aux_growth_le_iterate h | apply ternary_bound_le_iterate h
    | apply polynomial_functional_bound_le_iterate h | apply core_growth_le_iterate h | apply primitive_recursive_iterate_bound h
    | apply h.lev_100 | apply h.mat_101

theorem binary_bound_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) : binary_growth_function x y ≤ H^[n + 604] b := by
  unfold binary_growth_function generator_index
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega)
    | apply matrix_pair_aux_bound_le_iterate h | apply signed_level_le_iterate h | apply genus_bound_le_iterate h | apply h.lev_100 | apply h.mat_101

end

theorem growth_le_ackermann (g n : ℕ) : binary_growth_function g n ≤ ack 6 (g + n + 5) := by
  rw [Nat.add_comm]
  exact (ackermann_iterate_absorption le_rfl (binary_bound_le_iterate (prime_power_window_ack le_rfl) (n := 0) (Nat.le_add_right g n)
    (Nat.le_add_left n g)) (by omega)).trans (iterate_ack_le_succ 5 5 _)

theorem complexity_le_ack (g n M d : ℕ) : recursive_parameter_bound g n M d ≤ ack 16 (g + n + M + d + 5) := by
  have h := prime_power_window_ack (show 4 ≤ 14 by omega)
  have le : ∀ {t : ℕ}, t ≤ g + n + M + d → t ≤ ((ack 14)^[5])^[0] (g + n + M + d) := id
  rw [Nat.add_comm]
  refine (ackermann_iterate_absorption (by omega) (computable_bound_le_iterate h (fun _ _ hx => ?_)
    (growth_of_pointwise_le h fun t => (packing_bound_le_pow_two t).trans (iterate_ack_mono (by omega) 5 t))
    (growth_of_pointwise_le h fun t => (integral_bound_le_iterated_ackermann t).trans (iterate_ack_mono (by omega) 5 t))
    (growth_of_pointwise_le h fun t => (jump_le_iterate_ack (m := 11) (by omega) (jump_le_iterate_ack (by omega) integral_bound_le_iterated_ackermann) t).trans
      (iterate_ack_mono (by omega) 5 t))
    (le (by omega)) (le (by omega)) (le (by omega)) (le (by omega))) (by omega)).trans (iterate_ack_le_succ 15 5 _)
  exact h.mat_101 (parameter_expression_le_pow h (by omega) (by omega)) (h.up (growth_of_pointwise_le h matrix_bound_le_iterate_ack hx) (by omega))

theorem computable_nat_bound_1 : Computable₂ binary_growth_function :=
  computable_binary_auxiliary_size_bound computable_four_mul_signed_level (.const 4) computable_genus_bound

theorem matrix_bound_of_ackermann : uniform_polynomial_bounds_1 binary_growth_function fun g n M d => ack 16 (g + n + M + d + 5) := fun g n =>
  ⟨(explicit_number_field_matrix_bound g n).1, fun M hM hd d τ hτ L _ _ i y hL hy =>
    ((explicit_number_field_matrix_bound g n).2 M hM hd d τ hτ L i y hL hy).trans
      (add_le_add le_rfl (Nat.cast_le.2 (complexity_le_ack g n M d)))⟩

end w_arith.NatBounds.FiniteEnumeration_12
