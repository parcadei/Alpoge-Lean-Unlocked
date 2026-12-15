import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem divisor_polynomial_criterion : polynomial_integrality_condition_1 := by
  intro cl hK k F _ _ _ _ X A B M h_mem_252 hbase exists_weighted_homogeneous_monic_relation f hf
  have hinf : Infinite k := by
    have := (‹IsCurveFunctionField k F›).field_identity_eq
    exact Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have : Infinite (Place_1 k F) := cl.algebraic_field_condition_1 k F
  obtain ⟨P0⟩ : Nonempty (Place_1 k F) := inferInstance
  obtain ⟨s, h_mem_1607, hs0, -⟩ := hbase P0
  have hsA := h_mem_252 h_mem_1607
  have h_finite_104 : {P : Place_1 k F | P.valuation_pow_degree_le_of_total_degree_le s + A P ≠ 0}.Finite := by
    refine ((cl.algebraic_relation k F s hs0).union A.support.finite_toSet).subset fun P hP => ?_
    simp only [Set.mem_setOf_eq] at hP
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
      not_not] at h
    obtain ⟨h1, h2⟩ := h
    exact hP (by omega)
  let p : Option (Place_1 k F) → Submodule k M := fun i =>
    i.elim ⊥ fun P => (galois_double_theta_translate k (A - Finsupp.single P 1)).comap M.subtype
  have hp : ∀ i, p i ≠ ⊤ := by
    rintro (_ | P)
    · intro h
      have hmem : (⟨s, h_mem_1607⟩ : M) ∈ p none := by
        rw [h]
        exact Submodule.mem_top
      change (⟨s, h_mem_1607⟩ : M) ∈ (⊥ : Submodule k M) at hmem
      rw [Submodule.mem_bot] at hmem
      exact hs0 (congrArg Subtype.val hmem)
    · intro h
      obtain ⟨s', h_arg_9790, h_ne_zero_1008, h_mem_1560⟩ := hbase P
      have hmem : (⟨s', h_arg_9790⟩ : M) ∈ p (some P) := by
        rw [h]
        exact Submodule.mem_top
      change s' ∈ galois_double_theta_translate k (A - Finsupp.single P 1) at hmem
      rw [cl.algebraic_extension_condition_1] at hmem
      have h1 := (P.filtration_iff_le_valuation h_ne_zero_1008).1 (hmem P)
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h1
      omega
  have hcard : (((insert none (h_finite_104.toFinset.map Function.Embedding.some)).card : ℕ) : ℕ∞) < ENat.card k := by
    rw [ENat.card_eq_top_of_infinite]
    exact ENat.coe_lt_top _
  obtain ⟨t, -, ht⟩ := Set.exists_of_ssubset
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt _ p hp hcard)
  have ht' : ∀ i ∈ insert none (h_finite_104.toFinset.map Function.Embedding.some), t ∉ p i :=
    fun i hi hti => ht (Set.mem_iUnion₂.2 ⟨i, hi, hti⟩)
  have exc_101 : (t : F) ≠ 0 := by
    intro h0
    apply ht' none (Finset.mem_insert_self _ _)
    change t ∈ (⊥ : Submodule k M)
    rw [Submodule.mem_bot]
    exact Subtype.ext h0
  have htA := h_mem_252 t.2
  have h_loc_2107 : ∀ P : Place_1 k F, P.valuation_pow_degree_le_of_total_degree_le s + A P = 0 ∨ P.valuation_pow_degree_le_of_total_degree_le (t : F) + A P = 0 := by
    intro P
    by_cases hP : P.valuation_pow_degree_le_of_total_degree_le s + A P = 0
    · exact Or.inl hP
    right
    have h_loc_3635 : P ∈ h_finite_104.toFinset := h_finite_104.mem_toFinset.2 hP
    have hn : (t : F) ∉ galois_double_theta_translate k (A - Finsupp.single P 1) := fun hmem => ht' (some P)
      (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ h_loc_3635)) hmem
    rw [cl.algebraic_extension_condition_1] at hn
    obtain ⟨Q, hQ⟩ := not_forall.1 hn
    have h_mem_922 := htA
    rw [cl.algebraic_extension_condition_1] at h_mem_922
    have hQP : Q = P := by
      by_contra eva_108
      apply hQ
      simpa [Finsupp.single_apply, Ne.symm eva_108] using h_mem_922 Q
    subst hQP
    have h1 := (Q.filtration_iff_le_valuation exc_101).1 (h_mem_922 Q)
    have h2 : ¬ (-((A - Finsupp.single Q 1 : CartierDivisor k F) Q) ≤ Q.valuation_pow_degree_le_of_total_degree_le (t : F)) := fun h => hQ (Or.inr h)
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
    omega
  obtain ⟨u, hu, v, wed_100, rfl⟩ := cl.algebra_condition_11 k F A B s t hsA htA hs0 exc_101 h_loc_2107 exists_weighted_homogeneous_monic_relation f hf
  exact Submodule.add_mem _ (Submodule.mul_mem_mul h_mem_1607 hu) (Submodule.mul_mem_mul t.2 wed_100)

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
