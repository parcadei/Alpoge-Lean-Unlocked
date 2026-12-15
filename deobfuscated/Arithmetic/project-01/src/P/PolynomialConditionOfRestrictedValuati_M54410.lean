import P.IntegralValuationPresentation_M93984
import P.ExistsBoundedConjugateFields_M06252
set_option autoImplicit false
open IntermediateField Set
namespace ProjectiveVarieties_1.B
open binary_relation_polynomials

theorem polynomial_condition_of_restricted_valuation : ArithmeticAtlasHypotheses → field_extension_and_tuple_algebraicity → homogeneous_test_restricted_valuation_condition → polynomial_coordinate_height_comparison := fun o bounded_complexity_of_uniform_implication de n K R R' _ _ _ _ _ _ j fg ge hn li => by
  classical
  have : CharZero R' := charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure K) R').injective
  let _ : Algebra K R' := ((algebraMap (AlgebraicClosure K) R').comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R' := .of_algebraMap_eq fun _ => rfl
  let j' : R →ₐ[K] R' := ⟨j, li.1⟩
  have hn' := li.2.2.trans hn
  have ex : ∃ q, ∃ τ : Fin q → AlgebraicClosure K, field_tuple_condition_2 n R' τ := by
    obtain ⟨s, hs⟩ := fg
    obtain ⟨m, g, e⟩ := s.finite_toSet.fin_embedding
    obtain ⟨q, τ, η, h⟩ := exists_nonzero_generators_with_one hn' (j ∘ g)
    refine ⟨q, τ, m, j ∘ g, η, top_unique (li.2.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun r => ?_))), h⟩
    refine (adjoin_le_iff (T := ((adjoin (AlgebraicClosure K) (range (j ∘ g))).restrictScalars K).comap j')).2 (fun u m => ?_) (hs.ge (mem_top (x := r)))
    obtain ⟨l, rfl⟩ := e.ge m
    exact subset_adjoin (AlgebraicClosure K) _ ⟨l, rfl⟩
  obtain ⟨t, ht⟩ := Nat.find_spec ex
  have le : field_extension_parameter_condition n (Nat.find ex) (AlgebraicClosure K) R' := fun q τ h => Nat.find_min' ex ⟨τ, h⟩
  have := conjugate_field_is_alg_closed (S := range t)
  obtain ⟨R₀, _, _, j₀, f₀, l₀, -⟩ := de n _ (exists_bounded_conjugate_fields (range t)) _ R' (fun a => ⟨t a, dependent_of_mem_1 ⟨a, rfl⟩⟩) hn' ht
  obtain ⟨d1, d2⟩ := bounded_complexity_of_uniform_implication (exists_bounded_conjugate_fields (range t)) _ R₀ R' j₀ f₀ l₀ n (Nat.find ex)
  obtain ⟨m, w, η, top, al⟩ := ht
  obtain ⟨q, qp, τ, i, h⟩ := exists_independent_descent (K := K) t fun s a => by
    obtain ⟨α, a1, a2⟩ := (o.exists_ring_model_of_product_independence.1 K _ R' R j' fg ge li.2).2.2 _ R' j' s li.2
    have mp : ∀ y, α y ∈ adjoin (AlgebraicClosure K) (range (α ∘ w)) := fun y => by
      induction top.ge (mem_top (x := y)) using adjoin_induction with
      | mem _ m =>
        obtain ⟨l, rfl⟩ := m
        exact subset_adjoin _ _ ⟨l, rfl⟩
      | algebraMap c =>
        rw [a2]
        exact IntermediateField.algebraMap_mem _ _
      | add _ _ _ _ p q =>
        rw [map_add]
        exact add_mem p q
      | mul _ _ _ _ p q =>
        rw [map_mul]
        exact mul_mem p q
      | inv _ _ p =>
        rw [map_inv₀]
        exact inv_mem p
    refine dependent_of_is_algebraic (d2 (s ∘ t) (d1.2 le) ⟨m, α ∘ w, α ∘ η, top_unique (li.2.1.ge.trans (adjoin_le_iff.2
      (range_subset_iff.2 fun r => ?_))), fun l => (dependent_map α.toRingHom (al l)).trans ?_⟩ a)
    · have := mp (j' r)
      rwa [a1] at this
    · rintro _ ⟨_, ⟨b, rfl⟩ | ⟨b, rfl⟩, rfl⟩
      exacts [dependent_of_mem_1 (.inl ⟨b, (a2 _).symm⟩), dependent_of_mem_1 (.inr ⟨b, rfl⟩)]
  refine ⟨q, τ, i, ⟨m, w, η, top, fun l => is_dependent_over_set.trans (al l) ?_⟩, fun r u d => qp.trans (le r u d)⟩
  rintro _ (⟨b, rfl⟩ | y)
  · refine (dependent_map (algebraMap (AlgebraicClosure K) R') (h b)).trans ?_
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact dependent_of_mem_1 (.inl ⟨c, rfl⟩)
  · exact dependent_of_mem_1 (.inr y)

end ProjectiveVarieties_1.B
