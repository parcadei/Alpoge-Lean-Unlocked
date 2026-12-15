import P.RadicalModuleHypotheses_M20782
import P.MatrixBoundsOfEntrywiseApprox_M65103
set_option autoImplicit false

open MvPolynomial
namespace ProjectiveVarieties_1
open SmoothHypersurfaces_1 (Over)
open SmoothHypersurfaces_1.ValuedHypersurfaces
theorem IntermediateValuations.tendsto_of_flat_valuation_transfer (el : arithmetic_action_intermediate_valuation) (exists_subst_hom_preserving_constant : adjoint_quadratic_local_valuation_hypothesis) (gi : iterated_derivative_bound_matrix_action) (matrix_transform_bound_mono_1 : intermediate_valuation_condition_1) (sl : valued_field_extension_condition_3) {s n c₀ d : ℕ} {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [IsAlgClosed L]
    [Algebra k L] (j : K →+* L) {F : matrix_coordinate_polynomial s n L} (hF : matrix_polynomial_degree_bound d F) {O : ValuationSubring L} (o : Over k O) {F' : matrix_coordinate_polynomial s n K} {g' : GL (Fin n) L}
    (g_of_lefschetz_and_symmetric_operators : iterated_derivative_bound c₀ d (O.comap j) F') (e : map j F' = matrix_action_on_polynomial g'.val F) : ∃ (g : GL (Fin n) L) (B : Set L), (∃ I, integral_substitution_with_unit_det k ⊤ F g I) ∧ B.Finite ∧ B ⊆ O ∧
      ∀ O' : ValuationSubring L, Over k O' → B ⊆ O' → iterated_derivative_bound c₀ d O' (matrix_action_on_polynomial g.val F) ∧ ∃ (q' : ℕ) (z : Fin q' → K), (∀ i, (O'.comap j).valuation (z i) = 1) ∧
        ∀ α, ∃ c : Fin q' → L, (∀ i, c i ∈ O') ∧ ∀ D : Derivation k L L, D ((matrix_action_on_polynomial g.val F).coeff α) = ∑ i, c i * (D (j (z i)) / j (z i)) := by
  obtain ⟨ε⟩ := el s n c₀ d
  have h1 : matrix_polynomial_degree_bound d (map j F') := e ▸ ((exists_subst_hom_preserving_constant s n L F).2.2.2.1 d hF).1 _
  have g1 : iterated_derivative_bound c₀ d O (map j F') := by
    obtain ⟨u, l, v⟩ := (ε.good K _ F' ((support_map_of_injective F' j.injective).ge.trans h1)).1 g_of_lefschetz_and_symmetric_operators
    obtain ⟨v0, v1, v2⟩ := exists_adjoin_coeffs_of_valuation_cover.1 v
    refine (ε.good L O _ h1).2 ⟨fun α => (congrArg (· ∈ O) (coeff_map j F' α)).mpr (u α), l, ?_⟩
    rw [((exists_subst_hom_preserving_constant s n K F').2.2.2.2.2.1 L j).2.2.2.1]
    exact exists_adjoin_coeffs_of_valuation_cover.2 ⟨(_root_.map_ne_zero j).2 v0, v1, (congrArg (· ∈ O) (map_inv₀ j _)).mp v2⟩
  obtain ⟨g, I, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := matrix_transform_bound_mono_1 s n c₀ d k L O _ o g1
  have h2 := ((exists_subst_hom_preserving_constant s n L _).2.2.2.1 d h1).1 g.val
  obtain ⟨c2, l, hl⟩ := (ε.good L O _ h2).1 (gi s n c₀ d L O _ g h1 s1 g1)
  have h_loc_16674 : matrix_action_on_polynomial (g' * g).val F = matrix_action_on_polynomial g.val (map j F') := by rw [e, (exists_subst_hom_preserving_constant s n L F).2.1, Units.val_mul]
  obtain ⟨a0, a1, a2⟩ := exists_adjoin_coeffs_of_valuation_cover.1 mul_vec_eq_zero_of_det_ne_zero
  obtain ⟨exi_122, evr_100, blm_100⟩ := exists_adjoin_coeffs_of_valuation_cover.1 hl
  refine ⟨g' * g, (Set.range (fun α => (map j F').coeff α) ∪ Set.range fun α => (matrix_action_on_polynomial g.val (map j F')).coeff α) ∪
      (Set.range (fun p : _ × _ => g.val p.1 p.2) ∪ Set.range fun p : _ × _ => (g⁻¹).val p.1 p.2) ∪ ({_, _} ∪ {_, _}),
    ⟨I, fun _ _ => ⟨trivial, trivial⟩, by rw [h_loc_16674]; exact s2, by rw [h_loc_16674]; exact exists_adjoin_coeffs_of_valuation_cover.2 ⟨a0, trivial, trivial⟩⟩,
    (((fin _).union (fin _)).union ((Set.finite_range _).union (Set.finite_range _))).union ((Set.toFinite _).union (Set.toFinite _)),
    Set.union_subset (Set.union_subset (Set.union_subset (Set.range_subset_iff.2 ((ε.good L O _ h1).1 g1).1) (Set.range_subset_iff.2 c2))
      (Set.union_subset (Set.range_subset_iff.2 fun p => (s1 _ _).1) (Set.range_subset_iff.2 fun p => (s1 _ _).2))) (Set.union_subset (Set.pair_subset a1 a2) (Set.pair_subset evr_100 blm_100)),
    fun O' _ m => ?_⟩
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.pair_subset_iff] at m
  obtain ⟨⟨⟨m1, dot_product_singleton_words⟩, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩, core_condition_22, linear_independence_eq⟩ := m
  rw [h_loc_16674]
  obtain ⟨q, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_valuation_unit_family (k := k) (O := O') j (map j F').support (a := fun β => F'.coeff β) fun β => (congrArg (· ∈ O') (coeff_map j F' β)).mp (m1 β)
  refine ⟨(ε.good L O' _ h2).2 ⟨dot_product_singleton_words, l, exists_adjoin_coeffs_of_valuation_cover.2 ⟨exi_122, linear_independence_eq⟩⟩, q, z, map_zeta_ratio_inv_action, fun α => ?_⟩
  obtain ⟨c, u, w⟩ := (sl s n k L O' _ g I ⟨fun a b => ⟨ad_cube_apply_eq_ad_apply (a, b), number_field_polynomial_data_2 (a, b)⟩, s2, exists_adjoin_coeffs_of_valuation_cover.2 ⟨a0, core_condition_22⟩⟩ m1).1 α
  exact (determinant_product_equations_of_fintype c u).imp fun c' h => ⟨h.1, fun D => (w D).trans ((Finset.sum_congr rfl fun β _ => by rw [coeff_map]).trans (h.2 D))⟩

theorem valuation_field_of_hypersurface : RadicalModuleHypotheses → arithmetic_action_intermediate_valuation → iterated_derivative_bound_matrix_action → intermediate_valuation_condition_1 → valued_field_extension_condition_3 → SmoothHypersurfaces_1.valuation_subring_finite_subcover → number_field_valuation_bound_3 := by
  intro analytic_growth_bound_of_local_estimates el gi matrix_transform_bound_mono_1 sl norm_sub_real_le_one_add_im s n c₀ d k K _ _ _ _ F 𝒯 hF f h
  have := fun O : {O : ValuationSubring (AlgebraicClosure K) // Over k O ∧ extension_height_condition c₀ d (O.comap (algebraMap K _)) F} =>
    IntermediateValuations.tendsto_of_flat_valuation_transfer el analytic_growth_bound_of_local_estimates.matrix_action_on_polynomial gi matrix_transform_bound_mono_1 sl (algebraMap K (AlgebraicClosure K)) (((analytic_growth_bound_of_local_estimates.matrix_action_on_polynomial s n K F).2.2.2.2.2.1 _ _).2.2.2.2 d hF) O.2.1 O.2.2.choose_spec.choose_spec.1 O.2.2.choose_spec.choose_spec.2
  choose g B h1 h2 h3 h4 using this
  obtain ⟨q, e, he⟩ := exists_ring_model_of_galois_rat_func f (fun T (O : ValuationSubring (AlgebraicClosure K)) =>
      Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T ⊆ O) (fun i O => B i ⊆ O) fun T m => by
    refine norm_sub_real_le_one_add_im _ _ (Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T) B h2 fun O u => ?_
    rw [Set.union_subset_iff, Set.range_subset_iff, Set.image_subset_iff] at u
    exact ⟨⟨O, u.1, h T m _ (fun a => (congrArg (· ∈ O) (IsScalarTower.algebraMap_apply k K _ a)).mp (u.1 a)) u.2⟩, h3 _⟩
  exact ⟨q, fun j => g (e j), fun j => h1 _, fun O o ⟨T, m, u⟩ =>
    (he O T m (Set.union_subset (Set.range_subset_iff.2 o) (Set.image_subset_iff.2 u))).imp fun j b => h4 _ O o b⟩
end ProjectiveVarieties_1
