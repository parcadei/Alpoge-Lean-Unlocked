import P.ExistsColumnChoiceForDetProduct_M66384

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6.polynomial_identity_property_1
open MvPolynomial IntermediateField rational_matrix_subspace_power_bounds
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {m : ℕ} {s s' : Set Ω}

theorem is_algebraic_of_field_inclusion {κ : Type} [Field κ] [Algebra κ Ω] {K : IntermediateField k Ω} {K' : IntermediateField κ Ω}
    (h : ∀ a ∈ K, a ∈ K') {a : Ω} (ha : IsAlgebraic K a) : IsAlgebraic K' a :=
  IsAlgebraic.ringHom_of_comp_eq (f := (algebraMap K Ω).codRestrict K' fun x => h _ x.2) (g := RingHom.id Ω) ha
    (RingHom.injective _) (by ext; rfl)
theorem algebraic_over_adjoin_1 {κ : Type} [Field κ] [Algebra κ Ω] {K : IntermediateField k Ω} {K' : IntermediateField κ Ω}
    (h : ∀ b ∈ K', IsAlgebraic K b) {a : Ω} (ha : IsAlgebraic K' a) : IsAlgebraic K a :=
  (is_algebraic_of_field_inclusion (K' := algebraicClosure K Ω) (fun b hb => mem_algebraicClosure_iff.2 (h b hb)) ha).restrictScalars K
theorem algebraic_on_adjoin {K : IntermediateField k Ω} (h : ∀ b ∈ s, IsAlgebraic K b) : ∀ b ∈ adjoin k s, IsAlgebraic K b :=
  fun _ hb => mem_algebraic_closure_iff_2.1 ((adjoin_le_iff.2 fun a ha => mem_algebraic_closure_iff_2.2 (h a ha) : adjoin k s ≤ vanishing_of_monomial_relations K) hb)
theorem is_algebraic_of_mem_2 {K : IntermediateField k Ω} {a : Ω} (h : a ∈ K) : IsAlgebraic K a :=
  isAlgebraic_algebraMap (⟨a, h⟩ : K)
theorem is_algebraic_of_subalgebra_inclusion {E E' : IntermediateField k Ω} (h : E ≤ E') (ha : Algebra.IsAlgebraic E Ω) : Algebra.IsAlgebraic E' Ω :=
  ⟨fun a => is_algebraic_of_field_inclusion h (ha.1 a)⟩
theorem adjoin_subset_adjoin_over (E : IntermediateField k Ω) (s : Set Ω) : ∀ a ∈ adjoin k s, a ∈ adjoin E s := fun _ ha =>
  (adjoin_le_iff.2 (subset_adjoin E s) : adjoin k s ≤ (adjoin E s).restrictScalars k) ha
theorem algebraic_of_integral_over_coordinates {t : ι → Ω} {a : Ω} (h : IsIntegral (weierstrass_invariants_and_torsion_mem k t) a) : IsAlgebraic (fderiv_block_component k t) a :=
  isAlgebraic_adjoin_iff.2 h.isAlgebraic
theorem mem_generated_algebra_iff_aeval {t : ι → Ω} {a : Ω} : a ∈ weierstrass_invariants_and_torsion_mem k t ↔ ∃ P : MvPolynomial ι k, aeval t P = a := by
  rw [weierstrass_invariants_and_torsion_mem, Algebra.adjoin_range_eq_range_aeval]; rfl
theorem algebraic_over_invariant_field {t : ι → Ω} (h : Algebra.IsAlgebraic (fderiv_block_component k t) Ω) : Algebra.IsAlgebraic (weierstrass_invariants_and_torsion_mem k t) Ω :=
  ⟨fun a => isAlgebraic_adjoin_iff.1 (h.1 a)⟩

theorem trdeg_eq_of_algebraic_extension (κ K L : Type) [Field κ] [Field K] [Field L] [Algebra κ K] [Algebra K L] [Algebra κ L]
    [IsScalarTower κ K L] [Algebra.IsAlgebraic K L] : Algebra.trdeg κ K = Algebra.trdeg κ L := by
  have := trdeg_add_eq κ K (A := L)
  rwa [trdeg_eq_zero (A := L), add_zero] at this
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem range_valuation_eq (z : ι → Ω) : Algebra.trdeg k (MvPolynomial ι k ⧸ eval_eq_zero_of_mapped_theta_vanishing k z) = Algebra.trdeg k (weierstrass_invariants_and_torsion_mem k z) ∧
    Algebra.trdeg k (weierstrass_invariants_and_torsion_mem k z) = trdeg_of_independent_coordinate_polynomials k (Set.range z) := by
  constructor
  · rw [weierstrass_invariants_and_torsion_mem, Algebra.adjoin_range_eq_range_aeval]
    exact (Ideal.quotientKerEquivRange (aeval z : MvPolynomial ι k →ₐ[k] Ω)).trdeg_eq
  · have := trdeg_add_eq k (weierstrass_invariants_and_torsion_mem k z) (A := fderiv_block_component k z)
    rwa [trdeg_eq_zero (A := fderiv_block_component k z), add_zero] at this
theorem valuation_comparison_of_local_agreement (h : ∀ a ∈ s, IsAlgebraic (adjoin k s') a) : trdeg_of_independent_coordinate_polynomials k s ≤ trdeg_of_independent_coordinate_polynomials k s' :=
  (trdeg_le_of_injective (inclusion (adjoin_le_iff.2 fun a ha => mem_algebraic_closure_iff_2.2 (h a ha) : adjoin k s ≤ vanishing_of_monomial_relations (adjoin k s')))
    (RingHom.injective _)).trans_eq (trdeg_eq_of_algebraic_extension k (adjoin k s') (algebraicClosure (adjoin k s') Ω)).symm
theorem range_rank_of_algebraic_independent {w : ι → Ω} (hw : AlgebraicIndependent k w) : trdeg_of_independent_coordinate_polynomials k (Set.range w) = Cardinal.mk ι := by
  rw [← (range_valuation_eq w).2, ← hw.aevalEquiv.trdeg_eq, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id]
theorem exists_filtered_section_pair (k : Type) [Field k] [Algebra k Ω] (s : Set Ω) : ∃ t ⊆ s, AlgebraicIndependent k ((↑) : t → Ω) ∧
    (∀ a ∈ s, IsAlgebraic (adjoin k t) a) ∧ trdeg_of_independent_coordinate_polynomials k s = Cardinal.mk t := by
  obtain ⟨t, ht⟩ := (AlgebraicIndependent.matroid k Ω).exists_isBasis s (Set.subset_univ _)
  obtain ⟨h1, h2, h3⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 ht
  have h4 : ∀ a ∈ s, IsAlgebraic (adjoin k t) a := fun a ha => isAlgebraic_adjoin_iff.2 (h3 a ha)
  have h5 : AlgebraicIndependent k ((↑) : t → Ω) := h1
  refine ⟨t, h2, h5, h4, ?_⟩
  rw [← range_rank_of_algebraic_independent h5, Subtype.range_coe]
  exact le_antisymm (valuation_comparison_of_local_agreement h4) (valuation_comparison_of_local_agreement fun a ha => is_algebraic_of_mem_2 (subset_adjoin _ _ (h2 ha)))
theorem exists_spanning_selection {x : ι → Ω} (h : (m : Cardinal) ≤ trdeg_of_independent_coordinate_polynomials k (Set.range x)) :
    ∃ u : Fin m → ι, AlgebraicIndependent k (x ∘ u) := by
  obtain ⟨t, h1, h2, -, h3⟩ := exists_filtered_section_pair k (Set.range x)
  rw [h3, ← Cardinal.mk_fin] at h
  obtain ⟨f⟩ := (Cardinal.le_def _ _).1 h
  choose u hu using fun a => h1 (f a).2
  exact ⟨u, by rw [show x ∘ u = _ from funext hu]; exact h2.comp f f.injective⟩
theorem algebraic_over_generating_family {w : Fin m → Ω} (hw : AlgebraicIndependent k w) (h : trdeg_of_independent_coordinate_polynomials k s = m) (hs : ∀ i, w i ∈ s) {a : Ω}
    (ha : a ∈ s) : IsAlgebraic (fderiv_block_component k w) a := by
  by_contra hn
  have h1 := range_rank_of_algebraic_independent (AlgebraicIndependent.option_iff.2 ⟨hw, transcendental_adjoin_iff.1 hn⟩)
  have h2 := h1.ge.trans ((valuation_comparison_of_local_agreement (s' := s) (by
    rintro _ ⟨_ | i, rfl⟩
    exacts [is_algebraic_of_mem_2 (subset_adjoin _ _ ha), is_algebraic_of_mem_2 (subset_adjoin _ _ (hs i))])).trans_eq h)
  rw [Cardinal.mk_option, Cardinal.mk_fin] at h2
  have : m + 1 ≤ m := by exact_mod_cast h2
  omega
theorem algebraic_independent_of_trdeg_bound {w : Fin m → Ω} (h : (m : Cardinal) ≤ trdeg_of_independent_coordinate_polynomials k (Set.range w)) : AlgebraicIndependent k w := by
  obtain ⟨u, hu⟩ := exists_spanning_selection h
  obtain ⟨v, wed_100⟩ := (Finite.injective_iff_surjective.1 hu.injective.of_comp).hasRightInverse
  have := hu.comp v wed_100.injective
  rwa [Function.comp_assoc, wed_100.comp_eq_id] at this

theorem exists_hom_of_period_map {R L : Type} [CommRing R] [CommRing L] (f : R →+* L) (P : MvPolynomial ι L)
    (h : ∀ α, ∃ r, f r = P.coeff α) : ∃ P₀, MvPolynomial.map f P₀ = P := by
  refine mem_range_map_iff_coeffs_subset.2 fun c hc => ?_
  obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 hc
  exact h α
theorem chain_matrix_conditions_iff_descends {E : IntermediateField k Ω} {P : MvPolynomial ι Ω} :
    ChainMatrixConditions P E ↔ ∃ P₀ : MvPolynomial ι E, MvPolynomial.map (algebraMap E Ω) P₀ = P :=
  ⟨fun h => exists_hom_of_period_map _ P fun α => ⟨⟨_, h α⟩, rfl⟩, by rintro ⟨P, rfl⟩ α; rw [coeff_map]; exact (P.coeff α).2⟩
theorem eval_map_algebra_map_eq_aeval {R : Type} [CommRing R] [Algebra R Ω] (y : ι → Ω) (P : MvPolynomial ι R) :
    eval y (MvPolynomial.map (algebraMap R Ω) P) = aeval y P := by rw [eval_map, aeval_def]
theorem eval_map_automorphism (τ : Ω ≃ₐ[k] Ω) (x : ι → Ω) (P : MvPolynomial ι Ω) :
    eval (τ ∘ x) (MvPolynomial.map (τ : Ω →+* Ω) P) = τ (eval x P) :=
  (MvPolynomial.map_eval (τ : Ω →+* Ω) x P).symm

theorem exists_coefficient_linear_projection (l : Ω →ₗ[k] k) : ∃ Λ : MvPolynomial ι Ω →+ MvPolynomial ι k, (∀ c, Λ (C c) = C (l c)) ∧
    ∀ a g, Λ (a * MvPolynomial.map (algebraMap k Ω) g) = Λ a * g := by
  classical
  have H : ∀ P : MvPolynomial ι Ω, ∃ Q : MvPolynomial ι k, ∀ α, Q.coeff α = l (P.coeff α) := fun P =>
    ⟨∑ α ∈ P.support, monomial α (l (P.coeff α)), fun α => by
      simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [notMem_support_iff.1 h, map_zero]⟩
  choose Λ hΛ using H
  refine ⟨AddMonoidHom.mk' Λ fun a b => ?_, fun c => ?_, fun a g => ?_⟩ <;> ext α
  · simp [hΛ]
  · simp only [AddMonoidHom.mk'_apply, hΛ, coeff_C]; split_ifs <;> simp
  · simp only [AddMonoidHom.mk'_apply, hΛ, coeff_mul, map_sum, coeff_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

end
end ValuedFieldExtensions_6.polynomial_identity_property_1
