import P.RadicalModuleHypotheses_M20782

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties_1

theorem analytic_differential_of_tangent : RadicalModuleHypotheses → number_field_valuation_bound_1 → cone_transform_of_field_points → Tangent_1 → analytic_curve_with_prescribed_derivation → evaluation_derivative_linear_combination → analytic_evaluation_condition_1 → chart_compatibility_of_local_smoothness := by
  intro exists_map_of_projective_relations admissible_polynomial_family_estimate gg tg fl definable_of_prime_presentations ga s N n d a b θ tor
  obtain ⟨⟨e, -, he⟩, tb⟩ := exists_map_of_projective_relations.exists_ratio_generators s N d
  have bounded_polynomial_projection : ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A] (D : Derivation k A A) (F : matrix_coordinate_polynomial s N A) β α,
      (exists_ratio_generators d (derive_matrix_polynomial D F) β).coeff α = D (F.coeff (e β α)) := fun k A _ _ _ D F β α =>
    (he A _ β α).trans (((exists_map_of_projective_relations.matrix_action_on_polynomial s N A F).2.2.2.2.2.2.2.2.2 k D).1 _)
  refine ⟨⟨fun _ _ F => cone_transform_condition n d a b F, fun _ _ F h => ⟨h.multiadditive_extension, h.nice.1, h.trans⟩,
    fun L _ _ F g h => (((admissible_polynomial_family_estimate s N n d a b L F).1 h).1 g).1, fun K L _ _ _ φ F => (admissible_polynomial_family_estimate s N n d a b K F).2 L φ,
    fun A E _ _ _ _ _ _ F h => (gg s N n d a b A E F h).imp fun u x => ⟨x.1, fun L _ φ y _ => x.2 L φ y⟩,
    fun p k E _ _ _ _ F₀ δ₀ exists_iterate_stable_prime_subset hyp => ?_⟩, fun _ _ _ => Iff.rfl⟩
  haveI : CharZero k := (algebraMap k ℂ).charZero
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨T₁, f₁, h₁⟩ := exists_map_of_projective_relations.residue_field_data N d p E _ (exists_ratio_generators d F₀) (fun i => exists_ratio_generators d (derive_matrix_polynomial (δ₀ i) F₀))
    (fun β => ⟨(tb E F₀ exists_iterate_stable_prime_subset.multiadditive_extension).1 β, fun i =>
      (tb E _ (((exists_map_of_projective_relations.matrix_action_on_polynomial s N E F₀).2.2.2.2.2.2.2.2.2 k (δ₀ i)).2.1 d exists_iterate_stable_prime_subset.multiadditive_extension)).1 β⟩) (fun v wed_100 => by
    have e1 : ∑ i, v i • exists_ratio_generators d (derive_matrix_polynomial (δ₀ i) F₀) = exists_ratio_generators d (derive_matrix_polynomial (∑ i, v i • δ₀ i) F₀) := funext fun β =>
      MvPolynomial.ext _ _ fun α => by
        rw [Finset.sum_apply, coeff_sum, bounded_polynomial_projection]
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
          (map_sum ((Pi.evalAddMonoidHom (fun _ : E => E) (F₀.coeff (e β α))).comp Derivation.coeFnAddMonoidHom) _ _).symm
        rw [Pi.smul_apply, coeff_smul, bounded_polynomial_projection]
        rfl
    obtain ⟨Y, hY⟩ := tg s N n d a b k E F₀ _ exists_iterate_stable_prime_subset (e1 ▸ wed_100)
    exact hyp v Y hY)
  obtain ⟨T₂, f₂, h₂⟩ := exists_map_of_projective_relations.finite_field_of_ideal_conditions N n d a b E _ (exists_ratio_generators d F₀) exists_iterate_stable_prime_subset.nice.1
  refine ⟨T₁ ∪ T₂, f₁.union f₂, fun A F δ fg hT hF hδ φ => ?_⟩
  subst hF
  have sub : ∀ x ∈ T₁ ∪ T₂, x ∈ Set.range (A.val : A →+* E) := fun x m => ⟨⟨x, hT m⟩, rfl⟩
  have c1 : eval_eq_zero_of_aeval_eq_zero_of_indep (A.val : A →+* E) (exists_ratio_generators d F) = exists_ratio_generators d (map (A.val : A →+* E) F) := funext fun β =>
    MvPolynomial.ext _ _ fun α => by rw [eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map, he, he, coeff_map]
  have c2 : ∀ i, eval_eq_zero_of_aeval_eq_zero_of_indep (A.val : A →+* E) (exists_ratio_generators d (derive_matrix_polynomial (δ i) F)) = exists_ratio_generators d (derive_matrix_polynomial (δ₀ i) (map (A.val : A →+* E) F)) := fun i =>
    funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map, bounded_polynomial_projection, bounded_polynomial_projection, coeff_map]
      exact hδ i _
  have pro_100 := h₂ A _ (exists_ratio_generators d F) Subtype.val_injective (fun x m => sub x (.inr m)) c1
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 fg
  refine Fintype.linearIndependent_iff.2 fun v wed_100 => congrFun (h₁ A _ (exists_ratio_generators d F) (fun i => exists_ratio_generators d (derive_matrix_polynomial (δ i) F))
    Subtype.val_injective (fun x m => sub x (.inl m)) c1 c2 ℂ (φ : A →+* ℂ) v ?_)
  obtain ⟨r, Φ, tendsto_inv_pow_at_top_zero, rfl, hΦ⟩ := fl p k A δ φ v
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := definable_of_prime_presentations s N n d a b 1 k A F _ Φ pro_100 Metric.isOpen_ball fun x => (hΦ x).1
  replace definable_formula_exists_arrays := definable_formula_exists_arrays p δ v 0 (fun _ => 1) fun x => (hΦ x).2
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2⟩ := tor 1 _ _ bracket_quadratic_form_le 0 (Metric.mem_ball_self tendsto_inv_pow_at_top_zero) (fun _ => 1) (by
    rw [exists_rational_intertwiner_of_weight_vanishing, definable_formula_exists_arrays, map_sum]
    simpa only [map_smul, derivation_parameter] using wed_100)
  rw [definable_formula_exists_arrays] at y2
  have exists_valuation_comparison_family := ((exists_map_of_projective_relations.gen N A _ (exists_ratio_generators d F)).2.2.2 ℂ (Φ 0 : A →+* ℂ)).2.2.2 n d a b pro_100
  exact ga N _ d _ _ _ Y exists_valuation_comparison_family.1 exists_valuation_comparison_family.2.1 mixed_anticommutator_eq_scaled_delta y2

end ProjectiveVarieties_1
