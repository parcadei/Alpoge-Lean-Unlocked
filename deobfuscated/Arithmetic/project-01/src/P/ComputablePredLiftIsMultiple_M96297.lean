import P.ThetaValueCompatibilityOfFamily_M87735
import P.ThetaTableReduction_M25865

namespace NumberFieldEmbeddings_1.polynomial_degree_condition

open ComplexArithmetic.K Matrix Eff_100 ind_102.val_166 IntermediateField

variable {α : Type} [Primcodable α] {g k m r s c q : α → ℕ}

theorem computable_pred_lift_is_multiple {x : α → ℕ} (hg : Computable g) (hr : Computable r) (hx : Computable x)
    (hc : Computable c) : ComputablePred fun a => ∃ t, lift (g a) (r a) (x a) = c a • t :=
  (computable_pred_lift_congruence hg hr hr hx hx hc (const 1)).of_eq fun a =>
    ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨t, h⟩ => ⟨t - lift (g a) (r a) (x a), by rwa [one_smul, add_sub_cancel]⟩⟩

variable [Primcodable Alg_100] [ComputableAlgebraicArithmetic] {β δ : α → Alg_100} {C : α → List ℕ} {W V F : α → List (List Alg_100)} {ν O : α → List Alg_100}
  (hg : Computable g) (hδ : Computable δ)
include hg hδ

attribute [local irreducible] equivariant_coordinate_condition algebraic_orbit_condition

theorem orbit_condition_of_divisibility (hν : Computable ν) (hr : Computable r) (hc : Computable c) (hq : Computable q) :
    ComputablePred fun a => ∀ x y : FiniteRelationWitnesses (Fin (g a)) (r a), (∃ t, AdjointGeneratingTriple.up x = c a • t) → (∃ t, AdjointGeneratingTriple.up y = c a • t) →
      algebraic_orbit_condition (δ a) (relative_differential_annulus_bound (relation_witness_equiv_fin (g a) (r a)) (ν a) x)
        (relative_differential_annulus_bound (relation_witness_equiv_fin (g a) (r a)) (ν a) '' {b' | ∃ t, AdjointGeneratingTriple.up b' = AdjointGeneratingTriple.up y + q a • t}) := by
  classical
  have n := computable_power_square_range hg hr
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := exists_level_three_translate .fst
  have p := computable_pred_lift_congruence (hg.comp π) (hr.comp π) (hr.comp π) .snd (snd .fst) (const 1) (hq.comp π)
  have L := computable_list_map_3 (computable_filter_of_computable_pred (n.comp .fst) p) (computable_list_get_default (hν.comp π) .snd (const 0))
  have d := comp_pow_eq_pow_comp computable_algebraic_orbit (exi_114 (hδ.comp π) (exi_114 (computable_list_get_default (hν.comp π) .snd (const 0)) (L.comp .fst)))
  refine (computable_pred_forall_mem (computable_pred_forall_mem (computable_pred_imp (computable_pred_lift_is_multiple (hg.comp π) (hr.comp π) .snd (hc.comp π)) (computable_pred_imp
    (computable_pred_lift_is_multiple (hg.comp π) (hr.comp π) (snd .fst) (hc.comp π)) d)) (n.comp .fst)) n).of_eq fun a => ?_
  simp only [← forall_equiv_range (relation_witness_equiv_fin _ _), ← exists_fin_iff_mem_range (relation_witness_equiv_fin _ _), ← polarized_period_transport, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

theorem theta_table_reduction_over_adjoin (hW : Computable W) (hk : Computable k) (hm : Computable m) (hβ : Computable β)
    (hC : Computable C) (hV : Computable V) : ComputablePred fun a =>
      (theta_table_of_lists (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).ThetaTableReduction ℚ⟮β a⟯ (δ a) := by
  have N := mul (const 16) hk
  have T := mul N (computable_extension_degree_bound_1 hg hk)
  refine (eventually_mono (computable_pred_forall_mem (computable_pred_imp (computable_lift_eq_zero (hg.comp .fst) (T.comp .fst) .snd)
    (orbit_condition_of_divisibility (hg.comp .fst) (hδ.comp .fst) (computable_list_get_default (hW.comp .fst) .snd (const [])) (N.comp .fst)
      ((hol_100 N (const 9)).comp .fst) ((hol_100 N (const 3)).comp .fst))) (computable_power_square_range hg T))
        (computable_relation_witness_predicate hg hδ hk hm (hol_100 (mul (const 16) (computable_extension_degree_bound_1 hg hk)) (const 3)) T hβ hC
          hV)).of_eq fun a => ?_
  simp only [← forall_equiv_range (relation_witness_equiv_fin _ _), ← polarized_period_transport]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.eventual_prime_sum_estimate, h.fixed⟩⟩

end polynomial_degree_condition

open polynomial_degree_condition Eff_100 ind_102.val_166 IntermediateField

theorem computable_lists_of_decidable_algebraic_tables (h : ∀ [Primcodable Alg_100], algebraic_numbers_coding_condition → DecidableAlgebraicTables) : intermediate_field_condition_38 := by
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
      (prime_level_slice x.1.2.1 x.2).ThetaValueCompatibility ℚ⟮x.1.1.1.1⟯ (2 * x.1.1.1.2) :=
    theta_value_compatibility_of_family (exists_level_three_translate (snd .fst)) (normalized_inverse_mul (const 2) (snd (exists_level_three_translate (exists_level_three_translate .fst)))) (exists_level_three_translate (exists_level_three_translate .snd)) (snd (exists_level_three_translate .snd))
      (exists_level_three_translate (exists_level_three_translate (exists_level_three_translate .fst))) (exists_level_three_translate (exists_level_three_translate x)) (exists_level_three_translate (snd x)) (snd (snd (exists_level_three_translate x)))
  have u : ComputablePred fun x : (((Alg_100 × Alg_100) × ℕ) × ℕ × ℕ) × Sea_100 =>
      (prime_level_slice x.1.2.1 x.2).ThetaTableReduction ℚ⟮x.1.1.1.1⟯ (3 * x.1.1.1.2) :=
    theta_table_reduction_over_adjoin (exists_level_three_translate (snd .fst)) (normalized_inverse_mul (const 3) (snd (exists_level_three_translate (exists_level_three_translate .fst)))) (exists_level_three_translate (snd (exists_level_three_translate x)))
      (exists_level_three_translate (exists_level_three_translate .snd)) (snd (exists_level_three_translate .snd)) (exists_level_three_translate (exists_level_three_translate (exists_level_three_translate .fst))) (exists_level_three_translate (exists_level_three_translate x)) (exists_level_three_translate (snd x))
  refine ⟨_, computable_list_map_3 (computable_filter_of_computable_pred L (eventually_mono (eventually_mono (pow_dvd_of_integral_evaluations (const 9) (exists_level_three_translate (exists_level_three_translate .snd))) (eventually_mono v (eventually_mono w u)))
    (computable_pred_eq (tuple_height (exists_level_three_translate (snd (snd x)))) (snd (exists_level_three_translate .snd)))))
    (exi_114 (exists_level_three_translate (snd (snd x))) (computable_polynomial_map (computable_polynomial_level_bound_1 (exists_level_three_translate (snd .fst))
      (exists_level_three_translate (exists_level_three_translate .snd))) (snd (exists_level_three_translate .snd)) (snd (snd (snd x))))), fun α δ n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c d v w u o => ?_⟩
  · rintro _ ⟨y, ⟨-, ⟨d, v, w, u⟩, l⟩, rfl⟩
    exact ⟨_, _, _, d, v, w, u, compatible_presentation_of_gap_basis l v⟩
  · obtain ⟨y, p, rfl⟩ := exists_finset_encoder_decoder v fun z q => (s H z).2 (o.2 z q)
    have l := (ind_102.FieldCoordinates.mem_lists_of_length_1.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩,
      ⟨d, v, w, u⟩, l⟩, compatible_presentation_of_gap_basis l v⟩

end NumberFieldEmbeddings_1
