module

public import P.AevalSmulOfIsHomogeneous_M64898
public import P.AlgOfSizeMapOfInjective_M79960

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10

open MvPolynomial w_arith.V.EffectiveForm_1 Fintype number_field_absolute_value_condition_33.IntegralSpecialization invariant_pair_family

public theorem derivation_minor_term : invariant_pair_family := by
  intro hW G hG hT E s ρ n ι α β L _ _ _ _ _ _ w θ u Z hw hcard hX cone
  classical
  obtain ⟨⟨⟨h_mem_1466, h_loc_22492, -, -, har_101, h_arg_14177, -, -, -, -, -, -⟩, -⟩, -, -, -, -, -⟩ := id hT
  obtain ⟨c0, hc0⟩ := hW E.K L s ρ n ι α β w θ u Z hX cone
  let E' : FinitelyIndexedField := FinitelyIndexedField.mk L (Option E.τ) (fun o => o.elim Z fun i => algebraMap E.K L (E.y i))
    (local_bound_of_relation_and_growth.integral_polynomial_condition_holds_2 E L Z hX).1
  set lt : Option ι → L := local_bound_of_relation_and_growth.derivation_minor_term Z w with hlt
  set d := cone.F.natDegree with hd
  have hs : 2 ≤ s := by have := cone.size.1; have := cone.ne_zero.1; have := cone.ne_zero.2.1; omega
  have hds : d ≤ s := cone.size.2.1.1
  have hns : n ≤ s := by have := cone.size.1; omega
  have h_le_3485 : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
  have h_loc_15211 : (s + 2) ^ 3 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_loc_14487 : (s + 2) ^ 3 = s * (s * s) + 6 * (s * s) + 12 * s + 8 := by ring
  have h0 : Alg_102 s E'.y 0 := by
    refine ⟨X none, fun h => ?_, bounded_of_lift (by omega) (degree_coeff_bound_variable none), by simp⟩
    have h1 := congrArg (MvPolynomial.eval fun _ => (1 : ℤ)) h
    simp at h1
  have hy1 : ∀ i, Alg_102 (G s) E'.y (E'.y i) := (h_mem_1466 E' s 0 0 h0 h0).2.2.2.2.1
  have h_loc_24867 : ∀ o, Alg_102 (G s) E'.y (lt o) := by
    rintro (_ | l)
    · exact hy1 none
    · exact alg_of_size_mono (hG.weight_lt_of_boundary_bound s).le (aeval_option_algebra_map Z (hw.2.2 l))
  have complex_function_pairing : ∀ j, Alg_102 (G (G s)) E'.y (cone_coordinates_1 cone j) := by
    intro j
    have h_loc_8607 : ∀ q, Bounded_1 (ρ + 3) (exists_homogeneous_tensor_poly ρ θ u
        (X : Option ι → MvPolynomial (Option ι) ℤ) q) := fun q => by
      simp only [exists_homogeneous_tensor_poly]
      exact bounded_of_lift (by omega)
        (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (degree_coeff_bound_variable _) (degree_coeff_bound_variable _)) (bounded_pow_1 (degree_coeff_bound_variable _) ρ))
          (degree_coeff_bound_variable _))
    have h_loc_5629 : ∀ q, Bounded_1 (s + (ρ + 3)) (C (cone.ℓ j q) * exists_homogeneous_tensor_poly ρ θ u
        (X : Option ι → MvPolynomial (Option ι) ℤ) q) := fun q =>
      mv_polynomial_mul_bounded_add (bounded_int_const _ (by have := cone.size.2.2.1 j q; have := @Nat.lt_two_pow_self s; omega)) (h_loc_8607 q)
    have hsum := ((bombieri_lang_height_conjecture_holds_1 (Option ι) (β × α × α) (s + (ρ + 3)) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ _ fun q _ => h_loc_5629 q).1
    refine (h_loc_22492 E' (G s) (Option ι)).1 lt _ h_loc_24867 ⟨_, 1, bounded_of_lift ?_ hsum, ?_, by simp, ?_⟩
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
      have hc3 : Fintype.card β * (Fintype.card α * Fintype.card α) ≤ s * (s * s) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      nlinarith [hc3, h_loc_15211, h_loc_14487, h_le_3485]
    · simpa using bounded_int_const (σ := Option ι) (g := G s) 1 (by simp [Nat.one_le_two_pow])
    · simp [cone_coordinates_1, local_bound_of_relation_and_growth.filtered_piece_le_homogeneous_image, exists_homogeneous_tensor_poly, hlt]
  have hden : aeval lt (rename some cone.den) = algebraMap E.K L (aeval w cone.den) := by
    rw [aeval_rename, show lt ∘ some = algebraMap E.K L ∘ w from rfl, aeval_algebraMap_apply]
  have ten_101 : ∀ i ≤ s, Alg_102 (G (G s)) E'.y (cone.y ^ i) := by
    intro i hi
    have his : i * s ≤ G s := by
      have : i * s ≤ s * s := Nat.mul_le_mul_right s hi
      nlinarith [h_loc_15211, h_loc_14487, h_le_3485]
    refine (h_loc_22492 E' (G s) (Option ι)).1 lt _ h_loc_24867 ⟨cone.Y ^ i, (rename some cone.den) ^ i,
      bounded_of_lift his (bounded_pow_1 cone.size.2.2.2.1 i), bounded_of_lift his (bounded_pow_1
        ((bombieri_lang_height_conjecture_holds_1 ι (Option ι) s s cone.den cone.den).2.2.2.2.2.2.2.2.2.1 cone.size.2.2.2.2 some) i), ?_, ?_⟩
    · rw [map_pow, hden]
      exact pow_ne_zero _ ((map_ne_zero _).2 cone.ne_zero.2.2)
    · rw [map_pow, map_pow, hden, ← mul_pow, cone.exists_relation_nonzero_mod_residue.1]
  set g2 := G (G s) with hg2
  have det_eq_weight_two_minor : s + 2 ≤ g2 := hG.add_le_iterate_succ_of_le_iterate_2 2 s
  have hτ : Fintype.card E'.τ ≤ g2 := by
    change Fintype.card (Option E.τ) ≤ g2
    rw [Fintype.card_option]
    have := hw.1
    omega
  have hFc : E'.Inv_100 g2 (cone_coordinates_1 cone) := ⟨hτ, by rw [Fintype.card_fin]; omega, complex_function_pairing⟩
  have h_loc_4150 : E'.Inv_100 g2 (fun i : Fin d => cone.y ^ (i : ℕ)) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun i => ten_101 i (by have := i.2; omega)⟩
  have h_loc_12626 : ∀ o, Alg_102 g2 E'.y (lt o) := fun o => alg_of_size_mono (hG.weight_lt_of_boundary_bound _).le (h_loc_24867 o)
  obtain ⟨F', h_arg_1412, h_arg_10262, h_arg_812⟩ := exists_monic_relation_over_cone_coordinates cone
  have hmem : ∀ o, lt o ∈ Submodule.span (gen (cone_coordinates_1 cone)) (Set.range fun i : Fin d => cone.y ^ (i : ℕ)) :=
    fun o => integral_relation_of_scaled_root _ h_arg_1412 h_arg_10262 h_arg_812 (cone.exists_relation_nonzero_mod_residue.2 o)
  choose a ha hx using fun o =>
    h_arg_14177 E' g2 (Fin (n + 2)) (Fin d) (cone_coordinates_1 cone) _ (lt o) hFc h_loc_4150 (h_loc_12626 o) (hmem o)
  have h_cont_7 : E'.Inv_100 (G g2) (cone_coordinates_1 cone) := ⟨hFc.1.trans (hG.weight_lt_of_boundary_bound _).le, hFc.2.1.trans (hG.weight_lt_of_boundary_bound _).le,
    fun j => alg_of_size_mono (hG.weight_lt_of_boundary_bound _).le (hFc.2.2 j)⟩
  choose p q hp hq tan_101 hpq using fun o j =>
    har_101 E' (G g2) (Fin (n + 2)) (cone_coordinates_1 cone) (a o j) h_cont_7 (ha o j).2 (ha o j).1
  obtain ⟨D₀, h_arg_4796, h_arg_13677, h_arg_6995, h_loc_8654, local_valuation_transfer_of_variable_family⟩ := exists_common_number_field_extension (cone_coordinates_1 cone) cone.y lt a p q hp hq tan_101 hpq hx
  have hN : Fintype.card (Option ι) * d + 1 ≤ G^[4] s := by
    have h1 : Fintype.card (Option ι) * d + 1 ≤ G s := by
      rw [Fintype.card_option]
      have := hw.2.1
      have : (Fintype.card ι + 1) * d ≤ (s + 1) * s := Nat.mul_le_mul (by omega) hds
      nlinarith [h_loc_15211, h_loc_14487, h_le_3485]
    exact h1.trans (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl)
  have h_le_4488 : G (G g2) = G^[4] s := rfl
  have h_loc_15676 : (Fintype.card (Option ι) * d + 1) * G (G g2) + d ≤ G^[2000] s := by
    rw [h_le_4488]
    exact hG.up (hG.lev_100 (hG.up (hG.mat_101 hN le_rfl) (by norm_num : 5 ≤ 6))
      (hds.trans (hG.le_iterate_of_growth 6 s))) (by norm_num)
  set m := D₀.totalDegree with hm
  have h_loc_14352 : homogeneousComponent m D₀ ≠ 0 := top_homogeneous_component_nonzero h_loc_8654
  have h_loc_17854 : (homogeneousComponent m D₀).IsHomogeneous m := homogeneousComponent_isHomogeneous m D₀
  have h_loc_9617 : (homogeneousComponent m D₀).totalDegree = m := h_loc_17854.totalDegree h_loc_14352
  set κ : Fin (n + 2) → E.K := fun j => local_bound_of_relation_and_growth.filtered_piece_le_homogeneous_image cone.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
    with hκ
  have period_pairing_add_left_1 : cone_coordinates_1 cone = fun j => Z * algebraMap E.K L (κ j) := funext (homogeneous_image_coordinate cone)
  refine ⟨homogeneousComponent m D₀, fun o => translated_frame_estimate_of_separation cone.wt (m + o.elim 1 fun _ => 0) (h_arg_4796 o),
    bounded_of_lift h_loc_15676 (bounded_homogeneous_component h_arg_13677 m), fun o => ?_, h_loc_14352, by rw [h_loc_9617]; exact h_loc_17854,
    fun o i => ?_, fun o => ?_⟩
  · have h1 := height_bound_translated_frame (wt := cone.wt) (j := m + o.elim 1 fun _ => 0) (h_arg_6995 o)
    exact ⟨h1.1.trans h_loc_15676, fun k => bounded_of_lift h_loc_15676 (h1.2 k)⟩
  · rw [coeff_weighted_homogeneous_component]
    split_ifs with hi
    · right
      exact ⟨_, by rw [h_loc_9617, mul_comm i, Nat.sub_add_cancel hi], homogeneousComponent_isHomogeneous _ _⟩
    · left; rfl
  · have homogeneous_pred : lt o = Z ^ (o.elim 1 fun _ => 0) * algebraMap E.K L (o.elim 1 w) := by
      cases o <;> simp [hlt, local_bound_of_relation_and_growth.derivation_minor_term]
    have h1 := local_valuation_transfer_of_variable_family o
    rw [period_pairing_add_left_1, hc0, homogeneous_pred] at h1
    have h2 := weighted_component_eval_eq_zero hX κ c0 (o.elim 1 w) cone.wt (o.elim 1 fun _ => 0) m D₀ (h_arg_4796 o) h1
    rw [eval_nested_mv_polynomial, period_pairing_add_left_1, hc0, homogeneous_pred]
    exact h2

end w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10
