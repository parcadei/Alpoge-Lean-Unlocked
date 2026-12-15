import P.ShiftedCommutatorSandwichEqZero_M07823
import P.FgAdjoinAndIsTranscendenceBasis_M77592

namespace ind_102.ListEncoding

theorem parameters_eq_of_evaluation_eq {b t b' t' : ℕ} {e e' : RationalMatrixAlgebraConditions} (h : bounded_aeval_of_common_denominator b t e = bounded_aeval_of_common_denominator b' t' e') :
    b = b' ∧ t = t' ∧ e = e' := by
  simp only [bounded_aeval_of_common_denominator, Nat.add_right_cancel_iff, Nat.pair_eq_pair, Encodable.encode_inj] at h
  exact ⟨h.1.1, h.1.2, Prod.ext h.2.1 h.2.2⟩

theorem list_get_default_lt_evaluation_bound (b t : ℕ) (e : RationalMatrixAlgebraConditions) (i : ℕ) : e.1.getD i e.2 < bounded_aeval_of_common_denominator b t e := by
  refine Nat.lt_succ_of_le (le_trans ?_ (Nat.right_le_pair _ _))
  by_cases h : i < e.1.length
  · refine le_trans ?_ ((ComputablePrimePolynomials.get_d_le_encode e.1 i).trans (Nat.left_le_pair _ _))
    rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]
    exact Nat.right_le_pair _ _

variable {Ω : Type} [Field Ω] (P O : Set Ω)

theorem exists_eval_encoding : ∃ ι : ℕ → Ω, (∀ (s : RingExpr) e, ι (bounded_aeval_of_common_denominator 0 s.exists_bounded_projection_code e) = s.eval (quadratic_growth_remainder_bounds ι e)) ∧
    ∀ (φ : FormalPointLift) e, (∃ x, φ.PolynomialTraceRealization P O fun i => Nat.casesOn i x (quadratic_growth_remainder_bounds ι e)) →
      φ.PolynomialTraceRealization P O fun i => Nat.casesOn i (ι (bounded_aeval_of_common_denominator 1 φ.exists_bounded_projection_code e)) (quadratic_growth_remainder_bounds ι e) := by
  classical
  have : Inhabited Ω := ⟨0⟩
  obtain ⟨ι, h⟩ := exists_sequence_of_prefix_dependence (X := Ω) (fun n f =>
    if h : ∃ y : RingExpr × RationalMatrixAlgebraConditions, n = bounded_aeval_of_common_denominator 0 y.1.exists_bounded_projection_code y.2 then h.choose.1.eval (quadratic_growth_remainder_bounds f h.choose.2) else
    if h : ∃ y : FormalPointLift × RationalMatrixAlgebraConditions, n = bounded_aeval_of_common_denominator 1 y.1.exists_bounded_projection_code y.2 then Classical.epsilon fun x =>
      h.choose.1.PolynomialTraceRealization P O fun i => Nat.casesOn i x (quadratic_growth_remainder_bounds f h.choose.2) else 0) (by
      intro n f g H
      have key : ∀ b t e, n = bounded_aeval_of_common_denominator b t e → quadratic_growth_remainder_bounds f e = quadratic_growth_remainder_bounds g e := fun b t e hn =>
        funext fun i => H _ (hn ▸ list_get_default_lt_evaluation_bound b t e i)
      split_ifs with h1 h2
      · rw [key _ _ _ h1.choose_spec]
      · rw [key _ _ _ h2.choose_spec]
      · rfl)
  refine ⟨ι, fun s e => ?_, fun φ e H => ?_⟩
  · have h1 : ∃ y : RingExpr × RationalMatrixAlgebraConditions, bounded_aeval_of_common_denominator 0 s.exists_bounded_projection_code e = bounded_aeval_of_common_denominator 0 y.1.exists_bounded_projection_code y.2 := ⟨(s, e), rfl⟩
    obtain ⟨-, a, b⟩ := parameters_eq_of_evaluation_eq h1.choose_spec
    rw [h, dif_pos h1, ← b, ← RingExpr.binary_encoding_inj_on a]
  · have h1 : ∃ y : FormalPointLift × RationalMatrixAlgebraConditions, bounded_aeval_of_common_denominator 1 φ.exists_bounded_projection_code e = bounded_aeval_of_common_denominator 1 y.1.exists_bounded_projection_code y.2 := ⟨(φ, e), rfl⟩
    obtain ⟨-, a, b⟩ := parameters_eq_of_evaluation_eq h1.choose_spec
    rw [h (bounded_aeval_of_common_denominator 1 φ.exists_bounded_projection_code e), dif_neg fun ⟨_, h2⟩ => one_ne_zero (parameters_eq_of_evaluation_eq h2).1, dif_pos h1, ← b,
      ← FormalPointLift.binary_encoding_inj_on a]
    exact Classical.epsilon_spec H

set_option linter.unusedSimpArgs false in
theorem sound {affine_relation_system_and : ℕ → FormalPointLift} {φ : FormalPointLift} (h1 : ∀ n v, (affine_relation_system_and n).PolynomialTraceRealization P O v)
    (h2 : ¬ φ.PolynomialTraceRealization P O fun _ => 0) :
    ∃ τ, ∀ k, SubspaceDivisorData (fun n => (affine_relation_system_and n).exists_bounded_projection_code) φ.exists_bounded_projection_code k → IsSaturated_1 τ k := by
  obtain ⟨ι, a, b⟩ := exists_eval_encoding P O
  let τ : U → Prop := fun u => ∃ ψ : FormalPointLift, ψ.exists_bounded_projection_code = u.1 ∧ ψ.PolynomialTraceRealization P O (quadratic_growth_remainder_bounds ι u.2)
  have t : ∀ (ψ : FormalPointLift) e, τ (ψ.exists_bounded_projection_code, e) ↔ ψ.PolynomialTraceRealization P O (quadratic_growth_remainder_bounds ι e) := fun ψ e =>
    ⟨fun ⟨_, h, h'⟩ => FormalPointLift.binary_encoding_inj_on h ▸ h', fun h => ⟨ψ, rfl, h⟩⟩
  have q : ∀ x y, τ (Q x y) ↔ ι x = ι y := fun x y => t _ _
  have p : ∀ x, τ (laurent_series_compatible x) ↔ ι x ∈ P := fun x => t _ _
  have o : ∀ x, τ (nat_code x) ↔ ι x ∈ O := fun x => t _ _
  have a1 : ∀ x y, ι (A x y) = ι x + ι y := fun x y => a _ _
  have a2 : ∀ x y, ι (M x y) = ι x * ι y := fun x y => a _ _
  have a3 : ∀ x, ι (N x) = -ι x := fun x => a _ _
  have le_one_sub_inv_mul : ∀ x, ι (I x) = (ι x)⁻¹ := fun x => a _ _
  have iterate_two_pow_le_ack : ι Z = 0 := (a _ _).trans Nat.cast_zero
  have iterate_ack_le_higher_ack : ι E = 1 := (a _ _).trans Nat.cast_one
  refine ⟨τ, saturation_of_divisor_data.2 ⟨fun x y z w => ?_, fun s s' x e => ?_, fun ψ χ x l e => ?_,
    fun n e => (t _ _).2 (h1 n _), fun h => h2 ?_⟩⟩
  · simp only [word_pairs, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      saturated_cons_iff, saturated_empty_iff_false, saturated_singleton_iff, saturated_pair_iff, com_109, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, pair_eq_code_of_equality, coordinate_reduction_hom, coordinate_reduction_map, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, q, p, o, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  · simp only [matrix_word_pairs, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      saturated_cons_iff, saturated_empty_iff_false, saturated_singleton_iff, saturated_pair_iff, com_109, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, pair_eq_code_of_equality, coordinate_reduction_hom, coordinate_reduction_map, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, q, p, o, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a, t,
      RingExpr.eval, FormalPointLift.PolynomialTraceRealization]
    simp [quadratic_growth_remainder_bounds]
  · simp only [matrix_word_pairs_aux, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      saturated_cons_iff, saturated_empty_iff_false, saturated_singleton_iff, saturated_pair_iff, com_109, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, pair_eq_code_of_equality, coordinate_reduction_hom, coordinate_reduction_map, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, t, FormalPointLift.PolynomialTraceRealization, environment_cons_eq_cases, remainder_bounds_map_getD]
    exact ⟨fun h h' => h h', fun h => h, fun h => h.1, fun h => h.2, fun h h' => ⟨h, h'⟩,
      fun h => ⟨_, h⟩, b ψ e, id, id⟩
  · have : quadratic_growth_remainder_bounds ι ([], Z) = fun _ => 0 := funext fun _ => iterate_two_pow_le_ack
    rwa [t, this] at h

end ind_102.ListEncoding
