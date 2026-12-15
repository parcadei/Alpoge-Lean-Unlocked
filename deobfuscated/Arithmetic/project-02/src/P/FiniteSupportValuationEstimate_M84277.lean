import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem finite_support_valuation_estimate : simple_root_condition := by
  intro cl hK hN hI hF k F _ _ _ _ X hg E E' i s hs hs0
  obtain ⟨hloc, exists_map_of_projective_relations⟩ := hK k F X
  obtain ⟨r, u, q, hu, hq, h_mem_758, h_loc_22238, rfl⟩ := hN k F F _ _ s hs.1
  have := cl.algebraic_field_condition_1 k F
  obtain ⟨l₀, -⟩ := Finset.nonempty_of_sum_ne_zero hs0
  obtain ⟨Q, hQ⟩ := (Set.finite_iUnion fun l => cl.algebraic_relation k F _ (hq.ne_zero l)).exists_notMem
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at hQ
  have hg0 : ∑ l, Q.val (q l) • u l ≠ 0 := fun h =>
    (Q.value_ne_zero_iff_order_eq_zero cl (hq.ne_zero l₀) (Or.inr (hQ l₀).ge)).2 (hQ l₀) (Fintype.linearIndependent_iff.1 hu _ h l₀)
  obtain ⟨P, hP⟩ := (((Set.finite_iUnion fun l => cl.algebraic_relation k F _ (hu.ne_zero l)).union
    (cl.algebraic_relation k F _ hg0)).insert Q).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_not] at hP
  obtain ⟨σ, hσ, T, hT, hfix⟩ := hI k F X hg P Q hP.1
  have common_divisor_coordinates : Algebra.TensorProduct.productMap (AlgHom.id k F) (σ : F →ₐ[k] F) (∑ l, u l ⊗ₜ[k] q l) =
      ∑ l, u l * σ (q l) := by simp
  have h0 : ∑ l, u l * σ (q l) ≠ 0 := fun h => by
    have : P.finrank_le_sum_local_contributions 1 (∑ l, u l * σ (q l) - ∑ l, Q.val (q l) • u l) := by
      rw [← Finset.sum_sub_distrib]
      refine P.local_bound_sum cl.to_add_valuation_1 _ _ _ fun l _ => ?_
      have h1 : P.finrank_le_sum_local_contributions 1 (σ (q l - algebraMap k F (Q.val (q l)))) :=
        (Q.vanishing_order_sub_value cl (Or.inr (hQ l).ge)).imp (fun h => by rw [h, map_zero]) fun h => by rwa [hσ]
      have h2 := P.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (Or.inr (hP.2.1 l).ge) h1
      rwa [zero_add, map_sub, σ.commutes, mul_sub, mul_comm _ (algebraMap k F _), ← Algebra.smul_def] at h2
    rw [h, zero_sub, P.filtration_iff_le_valuation (neg_ne_zero.2 hg0), P.valuation_neg cl.intermediate_field_polynomial_condition_holds_6, hP.2.2] at this
    omega
  let φ : SemilinearFieldEquiv k F F := ⟨σ.toRingEquiv, .refl k, σ.commutes⟩
  let τ := Equiv.ofBijective _ (Place_1.place_map_bijective φ)
  have tr : ∀ R f, (τ R).valuation_pow_degree_le_of_total_degree_le (σ f) = R.valuation_pow_degree_le_of_total_degree_le f := fun R f => (cl.intermediate_algebra_condition k F F φ R f).1
  have mem : ∑ l, u l * σ (q l) ∈ galois_double_theta_translate k (E + E'.equivMapDomain τ) := sum_mem fun l _ =>
    (exists_map_of_projective_relations E).2.1 _ _ (h_mem_758 l) _ ((cl.algebraic_extension_condition_1 k F _ _).2 fun R => by
      obtain ⟨R, rfl⟩ := τ.surjective R
      rw [Finsupp.equivMapDomain_apply, τ.symm_apply_apply]
      exact Or.inr (tr R _ ▸ (R.filtration_iff_le_valuation (hq.ne_zero l)).1 ((cl.algebraic_extension_condition_1 k F _ _).1 (h_loc_22238 l) R)))
  have bound := (exists_map_of_projective_relations _).2.2.2.2.2.1 _ mem h0 T
  have deg : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (E'.equivMapDomain τ) = E'.finrank_adjoin_le_card_of_galois_labels := Finsupp.sum_equivMapDomain _ _ _
  rw [support_partial_degree_add, deg] at bound
  refine le_trans ?_ ((Finset.card_nsmul_le_sum T _ (i : ℤ) fun R hR => ?_).trans bound)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (by positivity)
  · have e : τ R = R := place_ext_of_ring_eq (by
      ext f
      obtain ⟨f, rfl⟩ := σ.surjective f
      rw [cl.field_algebra_condition_4, cl.field_algebra_condition_4, Place_1.finrank_le_sum_local_contributions, Place_1.finrank_le_sum_local_contributions, tr, hfix R hR])
    have := hF k F X σ R (-E R) (-E' R) i (hfix R hR) _ ⟨box_mono_2
      (fun f hf => (hloc _ _ _).2 ((cl.algebraic_extension_condition_1 k F _ _).1 hf R))
      (fun f hf => (hloc _ _ _).2 ((cl.algebraic_extension_condition_1 k F _ _).1 hf R)) hs.1, hs.2⟩
    rw [common_divisor_coordinates, R.filtration_iff_le_valuation h0] at this
    rw [Finsupp.add_apply, Finsupp.equivMapDomain_apply, τ.symm_apply_eq.2 e.symm]
    omega

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
