import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem finite_support_valuation_bound : polynomial_vanishing_condition_14 := by
  intro cl hK hSK analytic_condition_12 derivation_mem_2 h_loc_24376 h_loc_1261 k F _ _ _ _ X hg Q hS Δ hΔ o m i hm s hs hs0 P hP
  have exists_map_of_projective_relations := (hK k F X).2
  obtain ⟨inj, lie_comparison_of_sequence_inclusion, -⟩ := analytic_condition_12 k F X hg Q
  obtain ⟨K0, -, unit, -⟩ := (hSK k F X hg Q).2 P hP
  have bracket_eq_zero_of_fixed_by_pow := (derivation_mem_2 k F X hg Q Δ hΔ i).1
  have hg' : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry k F := by exact_mod_cast hg
  have hι : Q.ι s ≠ 0 := (map_ne_zero_iff _ inj).2 hs0
  have reg : ∀ R, Q.four_term_relation R → ∀ t, R.finrank_le_sum_local_contributions 0 (Q.ι t) := fun R hR t => box_induction (p := fun t => R.finrank_le_sum_local_contributions 0 (Q.ι t))
    (fun u _ q _ => by simpa [Q.tensor_embedding_apply] using R.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (R.constant_regular_at_place cl.field_algebra_condition (Q.i u)) (hR q))
    (fun s s' h h' => by rw [map_add]; exact cl.to_add_valuation_1 _ _ R 0 _ _ h h') (mem_box_top t)
  have lift : ∀ (n : ℤ) (E : CartierDivisor k F), ∀ t ∈ box (galois_double_theta_translate k E) (galois_double_theta_translate k E), prime_matrix_condition_of_siegel_geometry k F + E.finrank_adjoin_le_card_of_galois_labels ≤ n * (2 * prime_matrix_condition_of_siegel_geometry k F - 2) →
      Δ.finrank_le_sum_local_contributions i (Q.ι t) → Q.ι t ≠ 0 → ∃ s' ∈ rel_101 X n n i, s' ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (Q.ι s') = P.valuation_pow_degree_le_of_total_degree_le (Q.ι t) := by
    intro n E t ht hd h1 h2
    obtain ⟨η, hη, hlt_103⟩ := (exists_map_of_projective_relations (n • X.K + 0 - E)).2.2.2.1 (by rw [total_degree_aeval_le_of_affine_1, add_zero, galois_rank_mul, cl.algebraic_extension_condition_2]; omega)
    have mul : ∀ f ∈ galois_double_theta_translate k E, η * f ∈ X.R n 0 := fun f hf => by
      simpa only [sub_add_cancel, Frame.R] using (exists_map_of_projective_relations _).2.1 E η hη f hf
    have h3 : Q.j η ≠ 0 := by simpa using hlt_103
    have h4 : Q.i η ≠ 0 := by simpa using hlt_103
    refine ⟨η ⊗ₜ η * t, ⟨tmul_mul_mem_box mul mul ht, (bracket_eq_zero_of_fixed_by_pow _).2 ?_⟩, fun h => ?_, ?_⟩
    · simpa only [map_mul, zero_add] using Δ.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (reg Δ hΔ.1 (η ⊗ₜ η)) h1
    · have := congrArg Q.ι h
      simp [Q.tensor_embedding_apply, hlt_103, h2] at this
    · rw [map_mul, Q.tensor_embedding_apply, mul_assoc, P.valuation_mul_constant cl.intermediate_field_polynomial_condition_holds_6 cl.field_algebra_condition h4, cl.intermediate_field_polynomial_condition_holds_6 _ _ P _ _ h3 h2, unit,
        zero_add]
  have low := (P.filtration_iff_le_valuation hι).1 (reg P hP s)
  have high : P.valuation_pow_degree_le_of_total_degree_le (Q.ι s) ≤ 6 * prime_matrix_condition_of_siegel_geometry k F - 6 := by
    obtain ⟨s', h1, h2, h3⟩ := lift 3 _ s hs.1 (by rw [weight_single_1]; omega) ((bracket_eq_zero_of_fixed_by_pow _).1 hs.2) hι
    have := ((hK _ _ Q.Y).2 _).2.2.2.2.2.1 _ (lie_comparison_of_sequence_inclusion 3 s' (box_mono_2 le_top le_rfl h1.1))
      ((map_ne_zero_iff _ inj).2 h2) {P}
    rw [Finset.sum_singleton, add_zero, galois_rank_mul, cl.algebraic_extension_condition_2, Q.integral_basis_comparison, Finsupp.smul_apply, K0, smul_zero, h3] at this
    omega
  refine ⟨⟨low, high⟩, lift 12 _ s hs.1 (by rw [weight_single_1]; omega) ((bracket_eq_zero_of_fixed_by_pow _).1 hs.2) hι, fun eva_108 => ?_⟩
  obtain ⟨tan, cross⟩ := h_loc_1261 k F X hg Q Δ hΔ
  obtain ⟨y, hy⟩ := cross P hP eva_108
  obtain ⟨d, a, ha⟩ := hS y
  obtain ⟨a', A, hA⟩ := Q.aev_100 d a ha.1
  have iter : ∀ n : ℕ, n ≤ P.valuation_pow_degree_le_of_total_degree_le (Q.ι s) → ∃ t ∈ box (galois_double_theta_translate k (.single o (m + n) + .single y (2 * n)))
      (galois_double_theta_translate k (.single o (m + n) + .single y (2 * n))),
        Δ.finrank_le_sum_local_contributions i (Q.ι t) ∧ Q.ι t ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (Q.ι t) = P.valuation_pow_degree_le_of_total_degree_le (Q.ι s) - n := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨s, by simpa using hs.1, (bracket_eq_zero_of_fixed_by_pow _).1 hs.2, hι, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨t, ht, h1, h2, h3⟩ := ih (by omega)
      obtain ⟨t', ht', e⟩ := h_loc_24376 k F X hg Q o y d a a' A ha hA _ _ t ht
      obtain ⟨h4, h5⟩ := hy d a a' A ha hA (Q.ι t) (by omega)
      refine ⟨t', ?_, e ▸ tan a a' A hA _ _ h1, e ▸ h4, by rw [e]; omega⟩
      simpa only [Nat.cast_succ, mul_add, mul_one, add_assoc] using ht'
  obtain ⟨t, ht, h1, h2, h3⟩ := iter (P.valuation_pow_degree_le_of_total_degree_le (Q.ι s)).toNat (by omega)
  obtain ⟨s', h4, h5, abv_100⟩ := lift 12 _ t ht (by rw [support_partial_degree_add, weight_single_1, weight_single_1]; omega) h1 h2
  exact ⟨s', h4, h5, by omega⟩

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
