import P.PrimeConditionIffIntegralBasis_M73222
import P.ValuationMonomialLtComparison_M47524

namespace NumberFieldEmbeddings_1.polynomial_degree_condition

open ComplexArithmetic.K Matrix Eff_100 ind_102.val_166 IntermediateField

variable {α : Type} [Primcodable α] [Primcodable Alg_100] [ComputableAlgebraicArithmetic] {g k m r s : α → ℕ} {β δ : α → Alg_100}
  {C : α → List ℕ} {W V F : α → List (List Alg_100)} {ν O : α → List Alg_100} (hg : Computable g) (hδ : Computable δ)
include hg hδ

attribute [local irreducible] equivariant_coordinate_condition algebraic_orbit_condition

theorem adjoint_parity_image (hν : Computable ν) : ComputablePred fun a => ∀ x y : FiniteRelationWitnesses (Fin (g a)) 8,
    algebraic_orbit_condition (δ a) (relative_differential_annulus_bound (relation_witness_equiv_fin (g a) 8) (ν a) x)
      (relative_differential_annulus_bound (relation_witness_equiv_fin (g a) 8) (ν a) '' {b' | ∃ t, AdjointGeneratingTriple.up b' = AdjointGeneratingTriple.up y + 2 • t}) := by
  classical
  have c := computable_power_square_range hg (const 8)
  have p := computable_pred_lift_congruence (hg.comp (exists_level_three_translate (Computable.fst (α := α × ℕ)))) (const 8) (const 8) .snd (snd .fst)
    (const 1) (const 2)
  have L := computable_list_map_3 (computable_filter_of_computable_pred (c.comp .fst) p) (computable_list_get_default (hν.comp (exists_level_three_translate .fst)) .snd (const 0))
  have q := comp_pow_eq_pow_comp computable_algebraic_orbit
    (exi_114 (hδ.comp (exists_level_three_translate .fst)) (exi_114 (computable_list_get_default (hν.comp (exists_level_three_translate .fst)) .snd (const 0)) (L.comp .fst)))
  refine (computable_pred_forall_mem (computable_pred_forall_mem q (c.comp .fst)) c).of_eq fun a => ?_
  simp only [← forall_equiv_range (relation_witness_equiv_fin _ _), ← exists_fin_iff_mem_range (relation_witness_equiv_fin _ _), ← polarized_period_transport, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

theorem computable_relation_witness_predicate (hk : Computable k) (hm : Computable m) (hr : Computable r) (hs : Computable s)
    (hβ : Computable β) (hC : Computable C) (hV : Computable V) :
    ComputablePred fun a => ∀ l z, (relation_witness_equiv_fin (g a) (k a) z : ℕ) ∈ C a →
      ∀ t : (Fin (g a) → ℤ) × (Fin (g a) → ℤ), AdjointGeneratingTriple.up l = r a • (AdjointGeneratingTriple.up z + k a • t) →
        ∀ i j : Fin (m a), equivariant_coordinate_condition ℚ⟮β a⟯ (δ a)
          (relative_differential_annulus_bound (relation_witness_equiv_fin (g a) (s a)) ((V a).getD i []) l / relative_differential_annulus_bound (relation_witness_equiv_fin (g a) (s a)) ((V a).getD j []) l) := by
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := exists_level_three_translate .fst
  have e : Computable fun x : ((α × ℕ) × ℕ) × ℕ =>
      ((V x.1.1.1).getD x.1.2 []).getD x.1.1.2 0 / ((V x.1.1.1).getD x.2 []).getD x.1.1.2 0 :=
    computable_div (computable_list_get_default (computable_list_get_default (hV.comp (exists_level_three_translate (exists_level_three_translate .fst))) (snd .fst) (const [])) (snd (exists_level_three_translate .fst)) (const 0))
      (computable_list_get_default (computable_list_get_default (hV.comp (exists_level_three_translate (exists_level_three_translate .fst))) .snd (const [])) (snd (exists_level_three_translate .fst)) (const 0))
  have u := comp_pow_eq_pow_comp (computable_prime_condition_1 ⟨ComputableAlgebraicArithmetic.add, ComputableAlgebraicArithmetic.mul⟩)
    (exi_114 (hβ.comp (exists_level_three_translate (exists_level_three_translate .fst))) (exi_114 (hδ.comp (exists_level_three_translate (exists_level_three_translate .fst))) e))
  have q := computable_pred_forall_mem (computable_pred_forall_mem u (exists_preimage_of_polynomial_relation (hm.comp π))) (exists_preimage_of_polynomial_relation (hm.comp .fst))
  refine (computable_pred_forall_mem (computable_pred_forall_mem (computable_pred_imp (eval_pair_mem_of_variables_mem .snd (hC.comp π)) (computable_pred_imp
    (computable_pred_lift_congruence (hg.comp π) (hs.comp π) (hk.comp π) (snd .fst) .snd (hr.comp π) (hk.comp π))
      (comp_pow_eq_pow_comp q .fst))) ((computable_power_square_range hg hk).comp .fst)) (computable_power_square_range hg hs)).of_eq fun a => ?_
  simp only [← forall_equiv_range (relation_witness_equiv_fin _ _), ← forall_equiv_range (Equiv.refl (Fin (m a))), ← polarized_period_transport,
    relative_differential_annulus_bound, Equiv.refl_apply, forall_exists_index]

theorem theta_value_compatibility_of_family (hk : Computable k) (hm : Computable m) (hβ : Computable β) (hC : Computable C)
    (hV : Computable V) (hν : Computable ν) : ComputablePred fun a =>
      (theta_table_of_lists (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).ThetaValueCompatibility ℚ⟮β a⟯ (δ a) :=
  (eventually_mono (adjoint_parity_image hg hδ hν) (computable_relation_witness_predicate hg hδ hk hm
    (mul (const 4) (computable_extension_degree_bound_1 hg hk)) (mul (mul (const 16) hk) (computable_extension_degree_bound_1 hg hk)) hβ hC hV)).of_eq
      fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.eventual_prime_sum_estimate, h.fixed⟩⟩

end polynomial_degree_condition

open polynomial_degree_condition Eff_100 ind_102.val_166 IntermediateField

theorem computable_tests_of_decidable_tables (h : ∀ [Primcodable Alg_100], algebraic_numbers_coding_condition → DecidableAlgebraicTables) : number_field_subextension_condition_3 := by
  intro _ c
  classical
  have : ComputableAlgebraicArithmetic := ⟨c.1, c.2⟩
  obtain ⟨S, hS, s⟩ := ind_102.PolynomialExtensions.exists_computable_algebraic_enumeration
  have π : Computable fun x : (((Alg_100 × Alg_100) × ℕ) × ℕ × ℕ) × ℕ × ℕ × ℕ => x.1.2.1 := exists_level_three_translate (snd .fst)
  have T := pow (mul (mul (const 16) (exists_level_three_translate .snd)) (computable_extension_degree_bound_1 π (exists_level_three_translate .snd))) π
  have H := exists_preimage_of_polynomial_relation (add (snd (Computable.snd (α := (Alg_100 × Alg_100) × ℕ) (β := ℕ × ℕ))) (const 1))
  have L := computable_flat_map_2 (computable_list_product H (computable_list_product H H)) (computable_algebraic_search_list π
    (exists_level_three_translate .snd) (exists_level_three_translate (snd .snd)) (snd (snd .snd)) (mul T T) (computable_polynomial_level_bound_1 π (exists_level_three_translate .snd)) (hS.comp (snd (snd .fst))))
  have x : Computable fun x : (((Alg_100 × Alg_100) × ℕ) × ℕ × ℕ) × Sea_100 => x.2.2 := snd .snd
  have v : ComputablePred fun x : (((Alg_100 × Alg_100) × ℕ) × ℕ × ℕ) × Sea_100 =>
      (prime_level_slice x.1.2.1 x.2).theta_value_entry_nonvanishing ℚ⟮x.1.1.1.1⟯ x.1.1.2 :=
    normalized_gap_basis_of_search (h c) (exists_level_three_translate (snd .fst)) (exists_level_three_translate (exists_level_three_translate .snd)) (snd (exists_level_three_translate .snd)) (snd (exists_level_three_translate .fst)) (exists_level_three_translate (exists_level_three_translate x))
      (exists_level_three_translate (snd (exists_level_three_translate x))) (exists_level_three_translate (snd x)) (snd (snd (snd x))) (snd (snd (exists_level_three_translate x))) (exists_level_three_translate (snd (snd x)))
        (exists_level_three_translate (exists_level_three_translate (exists_level_three_translate .fst)))
  have w : ComputablePred fun x : (((Alg_100 × Alg_100) × ℕ) × ℕ × ℕ) × Sea_100 =>
      (prime_level_slice x.1.2.1 x.2).ThetaValueCompatibility ℚ⟮x.1.1.1.1⟯ x.1.1.1.2 :=
    theta_value_compatibility_of_family (exists_level_three_translate (snd .fst)) (snd (exists_level_three_translate (exists_level_three_translate .fst))) (exists_level_three_translate (exists_level_three_translate .snd)) (snd (exists_level_three_translate .snd))
      (exists_level_three_translate (exists_level_three_translate (exists_level_three_translate .fst))) (exists_level_three_translate (exists_level_three_translate x)) (exists_level_three_translate (snd x)) (snd (snd (exists_level_three_translate x)))
  refine ⟨_, computable_list_map_3 (computable_filter_of_computable_pred L (eventually_mono (eventually_mono v w) (computable_pred_eq (tuple_height (exists_level_three_translate (snd (snd x)))) (snd (exists_level_three_translate .snd)))))
    (exi_114 (exists_level_three_translate (snd (snd x))) (computable_polynomial_map (computable_polynomial_level_bound_1 (exists_level_three_translate (snd .fst))
      (exists_level_three_translate (exists_level_three_translate .snd))) (snd (exists_level_three_translate .snd)) (snd (snd (snd x))))), fun α δ n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c v w o => ?_⟩
  · rintro _ ⟨y, ⟨-, ⟨v, w⟩, l⟩, rfl⟩
    exact ⟨_, _, _, v, w, compatible_presentation_of_gap_basis l v⟩
  · obtain ⟨y, p, rfl⟩ := exists_finset_encoder_decoder v fun z q => (s H z).2 (o.2 z q)
    have l := (ind_102.FieldCoordinates.mem_lists_of_length_1.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩, ⟨v, w⟩, l⟩,
      compatible_presentation_of_gap_basis l v⟩

end NumberFieldEmbeddings_1
