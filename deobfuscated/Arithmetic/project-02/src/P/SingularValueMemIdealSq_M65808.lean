import P.ModelLiftingPrinciples_M83199
import P.ValueMapOfDerivationCompatibility_M61102
import P.ExistsArithmeticThreshold_M01441
import P.FderivTangentFieldIdentity_M83316

noncomputable section

open MvPolynomial

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1

open PolynomialExpansion_10 PolynomialEvaluation SecondDerivativeLinearity

theorem singular_value_mem_ideal_sq : intermediate_field_valuation_extension_condition := by
  intro δ Δ hδ hΔ R _ G x i I hG hx h_loc_14348
  obtain ⟨a, b, hD, hb⟩ := exists_singular_chart_relation hδ hΔ i
  have is_unit_of_matrix_base_change : map (specialize G x) (singular_chart δ) = G := specialize_singular_chart x hG
  have com_102 : value_1 Δ G = (specialize G x) (value_1 Δ (singular_chart δ)) := by rw [← value_map_of_derivation_compatibility, is_unit_of_matrix_base_change]
  have h_loc_8439 : (specialize G x) (eval (sum_variables_witt_coordinate_lift i) (singular_chart δ)) = eval x G := by
    rw [specialize_eval_lift G hx, is_unit_of_matrix_base_change]
  have hz : ∀ j, (specialize G x) (eval (sum_variables_witt_coordinate_lift i) (pderiv j (singular_chart δ))) = prime_factors_at_chart G x j := by
    intro j
    rw [specialize_eval_lift G hx, ← pderiv_map, is_unit_of_matrix_base_change]
    simp [prime_factors_at_chart]
  have hh : ∀ m j, (specialize G x) (eval (sum_variables_witt_coordinate_lift i) (pderiv m (pderiv j (singular_chart δ)))) =
      eval x (pderiv m (pderiv j G)) := by
    intro m j
    rw [specialize_eval_lift G hx, ← pderiv_map, ← pderiv_map, is_unit_of_matrix_base_change]
  have hI : eval x G ∈ I → ∀ p ∈ indexed_equation_ideal i δ, (specialize G x) p ∈ I := by
    intro h0 p hp
    have hle : indexed_equation_ideal i δ ≤ I.comap (specialize G x) := by
      refine Ideal.span_le.2 ?_
      rintro _ (rfl | ⟨j, rfl⟩)
      · simpa [h_loc_8439] using h0
      · simpa [hz j] using h_loc_14348 j
    exact hle hp
  have hsq : eval x G * (specialize G x) a ∈ I ^ 2 → value_1 Δ G ∈ I ^ 2 := by
    intro h0
    rw [com_102, hD, map_add, map_mul, h_loc_8439, map_sum]
    refine Ideal.add_mem _ h0 (Ideal.sum_mem _ fun j _ => ?_)
    rw [map_sum]
    refine Ideal.sum_mem _ fun k _ => ?_
    rw [map_mul, map_mul, hz j, hz k, pow_two]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (h_loc_14348 j) (h_loc_14348 k))
  refine ⟨fun h0 => hsq (by rw [h0, zero_mul]; exact Ideal.zero_mem _), ?_⟩
  intro y k h0 hyi hyk h_loc_16081
  by_cases hki : k = i
  · subst hki
    have hlo_156 : (1 : R) = 0 := hyk.symm.trans hyi
    have szp_100 : ∀ r : R, r ∈ I ^ 2 := fun r => by
      rw [← mul_one r, hlo_156, mul_zero]; exact Ideal.zero_mem _
    exact szp_100 _
  have h_mem_907 : k ∈ ({i}ᶜ : Finset (Fin 3)) := by simpa using hki
  set c : Fin 3 → R := fun j => (specialize G x) (b k j + b j k) with hc
  set e : Fin 3 → Fin 3 → R := fun m j => eval x (pderiv m (pderiv j G)) with he
  have hT : ∀ m ∈ ({i}ᶜ : Finset (Fin 3)),
      (if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j ∈ I := by
    intro m hm
    have h1 := hI h0 _ (hb k h_mem_907 m hm)
    rw [map_add, map_sum, apply_ite (specialize G x), map_zero] at h1
    simpa only [map_mul, hh, hc, he] using h1
  have hsum : ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), y m *
      ((if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j) ∈ I :=
    Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _ (hT m hm)
  have h_mem_588 : ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * ∑ m, e m j * y m ∈ I :=
    Ideal.sum_mem _ fun j hj => Ideal.mul_mem_left _ _ (h_loc_16081 j (by simpa using hj))
  have intertwine_transformed_operator : ∀ j, ∑ m, e m j * y m = ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), e m j * y m := by
    intro j
    rw [← Finset.sum_add_sum_compl {i}, Finset.sum_singleton, hyi, mul_zero, zero_add]
  have he1 : ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), y m *
      ((if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j) =
      (specialize G x) a + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * ∑ m, e m j * y m := by
    simp only [intertwine_transformed_operator, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mul_sum]
    simp only [h_mem_907, ↓reduceIte]
    rw [hyk, one_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have ha : (specialize G x) a ∈ I := by
    have := I.sub_mem hsum h_mem_588
    rwa [he1, add_sub_cancel_right] at this
  exact hsq (by rw [pow_two]; exact Ideal.mul_mem_mul h0 ha)

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
