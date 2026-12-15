import P.ExistsBoundedDegreeMap_M97223
import P.MatrixBoundsOfEntrywiseApprox_M65103
set_option autoImplicit false

open MvPolynomial
namespace SmoothHypersurfaces_1
open ValuedHypersurfaces
theorem ValuedHypersurfaces.tendsto_of_flat_valuation_transfer (el : arithmetic_action_intermediate_valuation) (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) (gi : valuation_restriction_condition_88) (matrix_transform_bound_mono_1 : intermediate_valuation_condition_1) (sl : valued_field_extension_condition_3) {n d : ℕ} {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [IsAlgClosed L]
    [Algebra k L] (j : K →+* L) {F : MvPolynomial (Fin n) L} (d3 : 3 ≤ d) (hF : F.IsHomogeneous d) {O : ValuationSubring L} (o : Over k O) {F' : MvPolynomial (Fin n) K} {g' : GL (Fin n) L}
    (g_of_lefschetz_and_symmetric_operators : iterated_derivative_bound (O.comap j) F') (e : map j F' = subst g'.val F) : ∃ (g : GL (Fin n) L) (B : Set L), (∃ I, integral_substitution_with_unit_det k ⊤ F g I) ∧ B.Finite ∧ B ⊆ O ∧
      ∀ O' : ValuationSubring L, Over k O' → B ⊆ O' → iterated_derivative_bound O' (subst g.val F) ∧ ∃ (q' : ℕ) (z : Fin q' → K), (∀ i, (O'.comap j).valuation (z i) = 1) ∧
        ∀ α, ∃ c : Fin q' → L, (∀ i, c i ∈ O') ∧ ∀ D : Derivation k L L, D ((subst g.val F).coeff α) = ∑ i, c i * (D (j (z i)) / j (z i)) := by
  obtain ⟨ε⟩ := el n d
  have exists_monic_division_degree_bound : ∀ O : ValuationSubring L, Over k O → O.valuation (d : L) = 1 := fun O o => by
    rw [← map_natCast (algebraMap k L)]
    exact exists_adjoin_coeffs_of_valuation_cover.2 ⟨(_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 (by omega)), o _, (congrArg (· ∈ O) (map_inv₀ _ _)).mp (o _)⟩
  have h1 : (map j F').IsHomogeneous d := e ▸ (exists_subst_hom_preserving_constant n L F).2.2.1 _ d hF
  obtain ⟨F₀, e₀, s₀⟩ : iterated_derivative_bound O (map j F') := by
    obtain ⟨F₀, rfl, s₀⟩ := g_of_lefschetz_and_symmetric_operators
    exact ⟨map ((j.comp (O.comap j).subtype).codRestrict O fun a => a.2) F₀, by rw [map_map, map_map]; rfl, ((exists_subst_hom_preserving_constant n _ F₀).2.2.2.2.2.1 _ _).2.2.2.2 s₀⟩
  obtain ⟨g, I, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := matrix_transform_bound_mono_1 n d k L O _ d3 o h1 ⟨F₀, e₀, s₀⟩
  have h2 := (exists_subst_hom_preserving_constant n L _).2.2.1 g.val d h1
  obtain ⟨g₀, eg⟩ := admissible_polynomial_family_estimate s1
  obtain ⟨c2, l, hl⟩ := (gi n d ε L O _ h2 (exists_monic_division_degree_bound O o)).1 ⟨subst g₀.val F₀, by rw [((exists_subst_hom_preserving_constant n _ F₀).2.2.2.2.2.1 _ _).1, eg, e₀], (exists_subst_hom_preserving_constant n _ F₀).2.2.2.2.1 g₀ s₀⟩
  have h_loc_16674 : subst (g' * g).val F = subst g.val (map j F') := by rw [e, (exists_subst_hom_preserving_constant n L F).2.1, Units.val_mul]
  obtain ⟨a0, a1, a2⟩ := exists_adjoin_coeffs_of_valuation_cover.1 mul_vec_eq_zero_of_det_ne_zero
  obtain ⟨exi_122, evr_100, blm_100⟩ := exists_adjoin_coeffs_of_valuation_cover.1 hl
  refine ⟨g' * g, (Set.range (fun α => (map j F').coeff α) ∪ Set.range fun α => (subst g.val (map j F')).coeff α) ∪
      (Set.range (fun p : _ × _ => g.val p.1 p.2) ∪ Set.range fun p : _ × _ => (g⁻¹).val p.1 p.2) ∪ ({_, _} ∪ {_, _}),
    ⟨I, fun _ _ => ⟨trivial, trivial⟩, by rw [h_loc_16674]; exact s2, by rw [h_loc_16674]; exact exists_adjoin_coeffs_of_valuation_cover.2 ⟨a0, trivial, trivial⟩⟩,
    (((fin _).union (fin _)).union ((Set.finite_range _).union (Set.finite_range _))).union ((Set.toFinite _).union (Set.toFinite _)),
    Set.union_subset (Set.union_subset (Set.union_subset (Set.range_subset_iff.2 ((gi n d ε L O _ h1 (exists_monic_division_degree_bound O o)).1 ⟨F₀, e₀, s₀⟩).1) (Set.range_subset_iff.2 c2))
      (Set.union_subset (Set.range_subset_iff.2 fun p => (s1 _ _).1) (Set.range_subset_iff.2 fun p => (s1 _ _).2))) (Set.union_subset (Set.pair_subset a1 a2) (Set.pair_subset evr_100 blm_100)),
    fun O' o' m => ?_⟩
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.pair_subset_iff] at m
  obtain ⟨⟨⟨m1, dot_product_singleton_words⟩, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩, core_condition_22, linear_independence_eq⟩ := m
  rw [h_loc_16674]
  obtain ⟨q, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_valuation_unit_family (k := k) (O := O') j (map j F').support (a := fun β => F'.coeff β) fun β => (congrArg (· ∈ O') (coeff_map j F' β)).mp (m1 β)
  refine ⟨(gi n d ε L O' _ h2 (exists_monic_division_degree_bound O' o')).2 ⟨dot_product_singleton_words, l, exists_adjoin_coeffs_of_valuation_cover.2 ⟨exi_122, linear_independence_eq⟩⟩, q, z, map_zeta_ratio_inv_action, fun α => ?_⟩
  obtain ⟨c, u, w⟩ := (sl n k L O' _ g I ⟨fun a b => ⟨ad_cube_apply_eq_ad_apply (a, b), number_field_polynomial_data_2 (a, b)⟩, s2, exists_adjoin_coeffs_of_valuation_cover.2 ⟨a0, core_condition_22⟩⟩ m1).1 α
  exact (determinant_product_equations_of_fintype c u).imp fun c' h => ⟨h.1, fun D => (w D).trans ((Finset.sum_congr rfl fun β _ => by rw [coeff_map]).trans (h.2 D))⟩

theorem valuation_field_of_hypersurface : arithmetic_action_intermediate_valuation → substitution_and_coefficient_derivation_laws → valuation_restriction_condition_88 → intermediate_valuation_condition_1 → valued_field_extension_condition_3 → valuation_subring_finite_subcover → number_field_valuation_bound_3 := by
  intro el exists_subst_hom_preserving_constant gi matrix_transform_bound_mono_1 sl norm_sub_real_le_one_add_im n d k K _ _ _ _ F 𝒯 d3 hF f h
  have := fun O : {O : ValuationSubring (AlgebraicClosure K) // Over k O ∧ extension_height_condition (O.comap (algebraMap K _)) F} =>
    ValuedHypersurfaces.tendsto_of_flat_valuation_transfer el exists_subst_hom_preserving_constant gi matrix_transform_bound_mono_1 sl (algebraMap K (AlgebraicClosure K)) d3 (hF.map _) O.2.1 O.2.2.choose_spec.choose_spec.1 O.2.2.choose_spec.choose_spec.2
  choose g B h1 h2 h3 h4 using this
  obtain ⟨q, e, he⟩ := exists_ring_model_of_galois_rat_func f (fun T (O : ValuationSubring (AlgebraicClosure K)) =>
      Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T ⊆ O) (fun i O => B i ⊆ O) fun T m => by
    refine norm_sub_real_le_one_add_im _ _ (Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T) B h2 fun O u => ?_
    rw [Set.union_subset_iff, Set.range_subset_iff, Set.image_subset_iff] at u
    exact ⟨⟨O, u.1, h T m _ (fun a => (congrArg (· ∈ O) (IsScalarTower.algebraMap_apply k K _ a)).mp (u.1 a)) u.2⟩, h3 _⟩
  exact ⟨q, fun j => g (e j), fun j => h1 _, fun O o ⟨T, m, u⟩ =>
    (he O T m (Set.union_subset (Set.range_subset_iff.2 o) (Set.image_subset_iff.2 u))).imp fun j b => h4 _ O o b⟩
end SmoothHypersurfaces_1
