import P.BihomogeneousAtlasHypotheses_M32477

set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1.D

theorem period_coordinate_list.exists_curve_derivation_bound {E ι : Type} [Field E] [CharZero E] {t : ℕ} (x : ι → E) (ψ : Fin t → MvPolynomial ι ℚ) :
    ∃ 𝒯 : Set (Set E), 𝒯.Finite ∧ ∀ O : ValuationSubring E, Over ℚ O → ((∃ T ∈ 𝒯, T ⊆ O) ↔ Num_100 ψ O x) := by
  refine ⟨(fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, (Set.toFinite _).image _,
    fun O exists_invariant_of_bounded_degree => ⟨?_, fun ⟨h, l, e⟩ => ⟨_, ⟨l, fun z => ?_, rfl⟩, Set.insert_subset ?_ (Set.range_subset_iff.2 h)⟩⟩⟩
  · rintro ⟨_, ⟨l, n, rfl⟩, h⟩
    have m : ∀ i, x i ∈ O := fun i => h (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have a : ∀ P : MvPolynomial ι ℚ, aeval x P ∈ O := fun P => by
      induction P using MvPolynomial.induction_on with
      | C c => rw [aeval_C]; exact exists_invariant_of_bounded_degree c
      | add p q hp hq => rw [map_add]; exact O.add_mem _ _ hp hq
      | mul_X p i hp => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hp (m i)
    have b := (O.valuation_le_one_iff _).2 (h (Set.mem_insert _ _))
    rw [map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 n)] at b
    exact ⟨m, l, le_antisymm ((O.valuation_le_one_iff _).2 (a _)) b⟩
  · rw [z, map_zero] at e
    exact zero_ne_one e
  · exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, e, inv_one])

theorem period_coordinate_list.reindex_modular_coordinates {L : Type} [Field L] (i i' : Algebra ℚ L) (S : Set L) (x : L)
    (h : letI := i; IsAlgebraic (IntermediateField.adjoin ℚ S) x) :
    letI := i'; IsAlgebraic (IntermediateField.adjoin ℚ S) x := by
  obtain rfl : i = i' := Subsingleton.elim _ _
  exact h

attribute [local irreducible] relation_monomials matrix_action_on_polynomial sum_relation_monomials

theorem polynomial_bound_of_rational_matrix_bound : BihomogeneousAtlasHypotheses → (∀ a, 0 < a → rational_matrix_bound a 0) → chart_compatibility_of_local_smoothness → ProjectiveVarieties_1.PointSubgroupData → polynomial_derivation_value_compatibility → ∀ a, 0 < a → valuation_index_relation a 0 := by
  intro o hm cl fib sum_range_mul_projector a ha s N n d t E _ _ x ψ top exists_iterate_stable_prime_subset g_of_lefschetz_and_symmetric_operators
  obtain ⟨𝒯, fin, hT⟩ := period_coordinate_list.exists_curve_derivation_bound x ψ
  obtain ⟨c', θ, mul_idempotent_both, tor⟩ := hm a ha N n d (PairedCoordinateIndices s N d)
  obtain ⟨𝒞, hC⟩ := cl _ _ _ _ _ _ θ tor
  obtain ⟨p, m, τ, f, g, definable_formula_forall_of_reindex, pair_eq_code_of_equality, ga, fr⟩ := fib _ _ _ _ _ _ c' θ 𝒞 mul_idempotent_both ℚ E (sum_relation_monomials x) 𝒯 ((hC E _).2 exists_iterate_stable_prime_subset) fin
    fun T q O exists_invariant_of_bounded_degree l => ⟨_, 1, g_of_lefschetz_and_symmetric_operators O ((hT O exists_invariant_of_bounded_degree).1 ⟨T, q, l⟩), (o.matrix_action_on_polynomial _ _ _ _).1.symm⟩
  exact ⟨p, τ, g, sum_range_mul_projector E _ t p m x ψ τ f top definable_formula_forall_of_reindex pair_eq_code_of_equality fun O exists_invariant_of_bounded_degree => by simpa only [hT O exists_invariant_of_bounded_degree] using fr O exists_invariant_of_bounded_degree,
    fun α => period_coordinate_list.reindex_modular_coordinates _ _ _ _ (ga α)⟩

end ProjectiveVarieties_1.D
