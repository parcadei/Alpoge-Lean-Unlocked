import P.ModelLiftingPrinciples_M55303

noncomputable section
namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor
open CategoryTheory AlgebraicGeometry Module NumberField Height IntermediateField Filter witt_homogeneous_certificate

open MvPolynomial in
theorem number_field_extension_principle_1 : derivation_compatibility_condition_1 := by
  intro g lc weierstrass_invariants_and_torsion_mem Φ χ u n N f exists_valuation_comparison_family
  by_contra! c
  choose E L _ _ _ _ q W p z G a α h1 h2 h3 h4 h5 using c
  obtain ⟨⟨K, _, e, he⟩, m⟩ := g.witt_field_condition_3 (hyperfilter ℕ) E
  have := (m E K K e e (fun _ => .id _) he he).1 fun _ => inferInstance
  obtain ⟨L', _, _, q', W', p', z', G', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := lc Φ χ u n N _ E L K e q W p z G a he fun k => ⟨h1 k, h2 k, h3 k⟩
  let S := (Finsupp.finite_of_degree_le (σ := Fin 2) N).toFinset
  let w : S ⊕ Fin (n + 1) → ∀ k, E k := Sum.elim (fun m k => (G k).coeff m) fun j k => a k j
  obtain ⟨P, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1⟩ := g.number_field_integrality_21 _ K (e ∘ w) (e α) (weierstrass_invariants_and_torsion_mem Φ n K L' q' W' p' shifted_commutator_sandwich_eq_zero exists_valuation_comparison_family (.closure (Set.range (e ∘ w))) N z' G' _ mul_106 (fun m => by
    by_cases v : m ∈ S
    · exact Subfield.subset_closure ⟨.inl ⟨m, v⟩, (ad_mul_vec_eq_inclusion_mul_ad_mul_projection m).symm⟩
    · exact coeff_eq_zero_of_totalDegree_lt (mul_106.1.2.2.2.trans_lt (not_le.1 fun z => v ((Set.Finite.mem_toFinset _).2 z))) ▸ zero_mem _)
    (fun j => Subfield.subset_closure ⟨.inr j, rfl⟩) _ ⟨f, (scaled_product_le_scaled_sq.2 f α).2 (.of_forall h4)⟩)
  obtain ⟨c, hc⟩ := g.number_field_polynomial_data_4 _ P
  have cm : ∀ {F : Type} [Field F] (s : (∀ k, E k) →+* F),
      eval₂Hom (Int.castRingHom F) (s ∘ w) = s.comp (eval₂Hom (Int.castRingHom _) w) := fun s => ringHom_ext (by simp) (by simp)
  obtain ⟨i, scaled_corrections_mem_valuation_subring⟩ := not_forall.1 (mt Polynomial.ext scaled_corrections_mem_valuation_subring)
  rw [cm, Polynomial.coeff_map, Polynomial.coeff_zero, RingHom.comp_apply, he.2, ← Ultrafilter.eventually_not] at scaled_corrections_mem_valuation_subring
  rw [cm, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.hom_eval₂, he.2] at BinaryPolynomial_1
  obtain ⟨k, v1, v2, v3⟩ := (scaled_corrections_mem_valuation_subring.and (BinaryPolynomial_1.and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop c).filter_mono
    Nat.hyperfilter_le_atTop))).exists
  refine (h5 k).not_ge ((hc (E k) (Pi.evalRingHom E k ∘ w) (Pi.evalRingHom E k α) (fun v => v1 ?_) ?_).trans (mul_le_mul v3 ?_
    (by positivity) k.cast_nonneg))
  · have := congrArg (Polynomial.coeff · i) v
    rwa [cm, Polynomial.coeff_map] at this
  · rwa [cm, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.hom_eval₂]
  · rw [Fintype.sum_sum_type]
    refine add_le_add_left (add_le_add ((S.sum_coe_sort fun m => logHeight₁ ((G k).coeff m)).trans_le ?_) le_rfl) _
    rw [← Finset.sum_filter_ne_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun m v => mem_support_iff.2 fun z => (Finset.mem_filter.1 v).2 (by simp [z]))
      fun _ _ _ => zero_le_logHeight₁ _

end w_arith.SmoothCurve_1.CyclicInvariantDivisor
