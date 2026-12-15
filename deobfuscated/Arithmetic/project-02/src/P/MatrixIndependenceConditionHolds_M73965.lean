import P.DisjointAverageNormDistBounds_M26994
import P.ExistsFiniteFiberOffExceptionalSet_M85140
import P.FgAdjoinAndIsTranscendenceBasis_M40265

namespace w_arith.IntermediateFieldIndependence_2.SubmoduleSystem

open Module uniform_ideal_estimate
open scoped Classical NNReal

theorem matrix_independence_condition_holds_1 : corrected_weight_of_matrix_independence := by
  intro cl k F _ _ _ _ E Z γ c hγ hd
  have reg : ∀ P ∈ Z, ∀ q : galois_double_theta_translate k E, P.finrank_le_sum_local_contributions 0 (q.1 * γ P) := fun P h q => by
    simpa using P.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 ((cl.algebraic_extension_condition_1 _ _ _ _).1 q.2 P) (Or.inr (hγ P h).2.ge)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : galois_double_theta_translate k E →ₗ[k] Z → k, ∀ q P, Φ q P = P.1.val (q * γ P) := ⟨
    { toFun := fun q P => P.1.val (q * γ P)
      map_add' := fun q q' => funext fun P => by
        simpa [add_mul] using P.1.has_value_at_add cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 cl.field_algebra_condition cl.field_extension_condition_31 (reg P P.2 q) (reg P P.2 q')
      map_smul' := fun a q => funext fun P => by simpa using P.1.exists_integral_fraction_of_valuation_le_one cl a (reg P P.2 q) }, fun _ _ => rfl⟩
  have dg : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (E - ∑ x ∈ Z, Finsupp.single x 1) = E.finrank_adjoin_le_card_of_galois_labels - Z.card := by
    rw [CartierDivisor.total_degree_aeval_le_of_affine_1, CartierDivisor.finrank_adjoin_le_card_of_galois_labels.eq_1 (∑ x ∈ Z, _), Finsupp.sum_finsetSum_index (by simp) (by simp) |>.symm]
    simp
  have := cl.field_algebra_condition_18 k F E
  have := cl.field_algebra_condition_18 k F (E - ∑ x ∈ Z, Finsupp.single x 1)
  have e1 := Φ.finrank_range_add_finrank_ker
  have e2 := Submodule.finrank_mono (show (LinearMap.ker Φ).map (galois_double_theta_translate k E).subtype ≤
      galois_double_theta_translate k (E - ∑ x ∈ Z, Finsupp.single x 1) by
    rintro _ ⟨q, hq, rfl⟩
    refine (cl.algebraic_extension_condition_1 _ _ _ _).2 fun P => ?_
    rw [Finsupp.sub_apply, divisor_sum_single_apply]
    split_ifs with h
    · refine (eq_or_ne q.1 0).imp_right fun q0 => ?_
      have := (P.place_val_eq_zero_iff cl (reg P h q)).1 ((hΦ q ⟨P, h⟩).symm.trans (congrFun (LinearMap.mem_ker.1 hq) _))
      rw [P.filtration_iff_le_valuation (mul_ne_zero q0 (hγ P h).1), cl.intermediate_field_polynomial_condition_holds_6 k F P _ _ q0 (hγ P h).1, (hγ P h).2] at this
      change _ ≤ P.valuation_pow_degree_le_of_total_degree_le q.1
      omega
    · simpa using (cl.algebraic_extension_condition_1 _ _ _ _).1 q.2 P)
  rw [Submodule.finrank_map_subtype_eq] at e2
  have spe_100 := cl.field_algebra_condition_16 k F E (by omega)
  have finite_prime_condition_of_max_valuation_diff := cl.field_algebra_condition_16 k F (E - ∑ x ∈ Z, Finsupp.single x 1) (by omega)
  have integral_polynomial_hypothesis_of_aux_conditions := (LinearMap.range Φ).finrank_le
  obtain ⟨q, hq⟩ := LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range Φ) (by
    rw [finrank_pi, Fintype.card_coe] at integral_polynomial_hypothesis_of_aux_conditions ⊢
    omega)) fun P => c P
  exact ⟨q, q.2, fun P h => (hΦ q ⟨P, h⟩).symm.trans (congrFun hq _)⟩

end w_arith.IntermediateFieldIndependence_2.SubmoduleSystem
