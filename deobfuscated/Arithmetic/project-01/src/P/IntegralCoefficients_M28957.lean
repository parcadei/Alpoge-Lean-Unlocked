module

public import P.BoundedRenameOfLe_M48396

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10.integral_polynomial_condition

open MvPolynomial w_arith.V.EffectiveForm_1 Fintype w_arith.number_field_absolute_value_condition_33 IntegralSpecialization integral_coefficient_condition_9

public theorem integral_coefficients : integral_coefficient_condition_9 := by
  intro G hG hT E s F Y κ _ x hτ hκ h_monic_9 h_ne_zero_193 hF hx
  classical
  obtain ⟨⟨⟨-, h_loc_22492, -, -, har_101, h_arg_14177, -, -, -, -, hInt, -⟩, -⟩, -, -, -, -, h_loc_14536⟩ := hT
  have hbv : (projective_image_of_principal_kernel s F Y hτ h_monic_9 h_ne_zero_193 hF).multiindex_weight = sign_order_data_of_scale_and_function E := presentation_weight_eq hτ h_monic_9 h_ne_zero_193 hF
  have h_loc_17970 : (projective_image_of_principal_kernel s F Y hτ h_monic_9 h_ne_zero_193 hF).distinguished_field_element = Y := presentation_generator_eq hτ h_monic_9 h_ne_zero_193 hF
  have hdisc := presentation_resultant_eq hτ h_monic_9 h_ne_zero_193 hF
  set Res := F.resultant F.derivative F.natDegree (F.natDegree - 1)
  have hms : (F.map (rename_to_fin E)).natDegree ≤ s := Polynomial.natDegree_map_le.trans h_ne_zero_193.1
  have hindep : AlgebraicIndependent ℚ (sign_order_data_of_scale_and_function E) := E.indep.comp _ (equivFin E.τ).symm.injective
  have h_ne_zero_563 : Res ≠ 0 := fun h => (projective_image_of_principal_kernel s F Y hτ h_monic_9 h_ne_zero_193 hF).aeval_ne_zero_of_invariant_specialization (by rw [hdisc, h]; exact map_zero _)
  have h_loc_14595 : aeval (sign_order_data_of_scale_and_function E) (map (algebraMap ℤ ℚ) (rename_to_fin E Res)) = aeval E.y Res := by
    rw [aeval_map_algebraMap, aeval_rename_to_fin]
  have hRK : aeval E.y Res ≠ 0 := by
    rw [← h_loc_14595]
    intro h
    apply h_ne_zero_563
    have h0 : map (algebraMap ℤ ℚ) (rename_to_fin E Res) = 0 := hindep (by rw [h, map_zero])
    have h1 : rename_to_fin E Res = 0 :=
      MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h0, map_zero])
    rw [← rename_fin_inverse Res, h1, map_zero]
  have hg : (s + 1) ≤ G s := hG.weight_lt_of_boundary_bound s
  have fin : ∀ {k y : ℕ}, k ≤ 39 → y ≤ G^[k] (s + 1) → y ≤ G^[40] s := fun hk hy =>
    hy.trans ((hG.iterate_le_size_add_mul hk hg).trans (le_of_eq (Function.iterate_succ_apply G 39 s).symm))
  have map_one_intertwine_iff : 1 ≤ G^[1] (s + 1) := (show 1 ≤ (s + 1) by omega).trans (hG.le_iterate_of_growth 1 (s + 1))
  have h2g : 2 * (s + 1) + 1 ≤ G^[2] (s + 1) := by
    have a1 : (s + 1) + (s + 1) ≤ G^[1] (s + 1) := hG.lev_100 (i := 0) le_rfl le_rfl
    have a2 : (s + 1) + (s + 1) + 1 ≤ G^[2] (s + 1) := hG.lev_100 (i := 1) a1 map_one_intertwine_iff
    omega
  have hg1 : G (2 * (s + 1) + 1) ≤ G^[3] (s + 1) := hG.apply_le_iterate_succ h2g
  have hg2 : G (G (G (2 * (s + 1) + 1))) ≤ G^[5] (s + 1) := hG.apply_le_iterate_succ (hG.apply_le_iterate_succ hg1)
  have h_le_8442 : (s + 1) ≤ G (2 * (s + 1) + 1) := (show (s + 1) ≤ 2 * (s + 1) + 1 by omega).trans (hG.weight_lt_of_boundary_bound _).le
  have h_loc_9582 : 8 * (s + 1) ^ 2 ≤ G^[3] (s + 1) := by
    have hsq : (s + 1) ^ 2 ≤ G^[2] (s + 1) := by rw [sq]; exact hG.up (hG.mat_101 (i := 0) le_rfl le_rfl) (by norm_num)
    exact hG.mat_101 (le_trans (by norm_num) (hG.thousand_le_majorant (s + 1)) : 8 ≤ G^[2] (s + 1)) hsq
  have h_loc_6138 : E.Inv_100 (s + 1) (sign_order_data_of_scale_and_function E) :=
    ⟨hτ.trans (Nat.le_succ s), by rw [Fintype.card_fin]; exact hτ.trans (Nat.le_succ s),
      fun k => alg_of_size_mono (show 1 ≤ s + 1 by omega) (alg_106 E.y _)⟩
  have hxi : ∀ l, IsIntegral (rat_adjoin_range (sign_order_data_of_scale_and_function E)) (x l) := fun l => by
    have h := (projective_image_of_principal_kernel s F Y hτ h_monic_9 h_ne_zero_193 hF).integral_over_weight_adjoin_1 (hx l).2.1
    rwa [hbv] at h
  obtain ⟨exists_symplectic_action_with_shift, singleton_height_bound_iff, hN1, h_arg_10990, polynomial_condition_6⟩ := siegel_family_bound_of_prime_window hG hInt har_101 E (s + 1) (card E.τ) (sign_order_data_of_scale_and_function E) h_loc_6138 x
    (hκ.trans (Nat.le_succ s)) (fun l => alg_of_size_mono (Nat.le_succ s) (hx l).2.2)
    (fun l => integral_over_generated_algebra _ (hxi l))
  have h_loc_18213 : ∀ l, ∃ c : Fin (F.map (rename_to_fin E)).natDegree → MvPolynomial (Fin (card E.τ)) ℚ,
      aeval E.y Res * x l = ∑ j, aeval (sign_order_data_of_scale_and_function E) (c j) * Y ^ (j : ℕ) := fun l => by
    obtain ⟨c, hc⟩ := resultant_mul_eq_sum (projective_image_of_principal_kernel s F Y hτ h_monic_9 h_ne_zero_193 hF) ⟨x l, (hx l).1⟩
      ((projective_image_of_principal_kernel s F Y hτ h_monic_9 h_ne_zero_193 hF).integral_over_weight_adjoin_1 (hx l).2.1)
    rw [hbv, h_loc_17970, hdisc] at hc
    exact ⟨c, by rw [← h_loc_14595]; exact hc⟩
  choose c hc using h_loc_18213
  have h_mem_1290 : Alg_102 (2 * s + 1) E.y Y := monic_root_height_bound E.y F h_monic_9 h_ne_zero_193 ((hF F).mpr dvd_rfl)
  have h_loc_4833 : ∀ j : Fin (F.map (rename_to_fin E)).natDegree, Alg_102 (G (2 * s + 1)) E.y (Y ^ (j : ℕ)) := fun j => by
    have hq : Quo_100 (2 * s + 1) (fun _ : Unit => Y) (Y ^ (j : ℕ)) := by
      refine ⟨X () ^ (j : ℕ), 1, bounded_of_lift (by have := j.2; omega) (bounded_pow_1 (degree_coeff_bound_variable ()) _), ?_,
        by simp, by simp⟩
      rw [← C_1]; exact bounded_int_const 1 Nat.one_le_two_pow
    exact (h_loc_22492 E (2 * s + 1) Unit).1 (fun _ => Y) _ (fun _ => h_mem_1290) hq
  have h_le_8156 : s + 1 ≤ G (2 * s + 1) := (show s + 1 ≤ 2 * s + 1 by omega).trans (hG.weight_lt_of_boundary_bound _).le
  have hg1 : G (2 * s + 1) ≤ G^[3] (s + 1) := hG.apply_le_iterate_succ (by omega)
  have hθ : E.Inv_100 (G (2 * s + 1)) (fun j : Fin (F.map (rename_to_fin E)).natDegree => Y ^ (j : ℕ)) :=
    ⟨by omega, by rw [Fintype.card_fin]; omega, h_loc_4833⟩
  have hy : E.Inv_100 (G (2 * s + 1)) E.y :=
    ⟨by omega, by omega, fun i => alg_of_size_mono (by omega) (alg_106 E.y i)⟩
  have hgen : gen (sign_order_data_of_scale_and_function E) = gen E.y := by
    show IntermediateField.adjoin ℚ (Set.range (E.y ∘ (equivFin E.τ).symm)) = _
    rw [(equivFin E.τ).symm.surjective.range_comp]
  have hmem : ∀ l, x l ∈ Submodule.span (gen E.y) (Set.range fun j : Fin (F.map (rename_to_fin E)).natDegree => Y ^ (j : ℕ)) := fun l => by
    have hx' : x l = ∑ j, (aeval E.y Res)⁻¹ * aeval (sign_order_data_of_scale_and_function E) (c l j) * Y ^ (j : ℕ) := by
      have h0 : x l = (aeval E.y Res)⁻¹ * (aeval E.y Res * x l) := by
        rw [← mul_assoc, inv_mul_cancel₀ hRK, one_mul]
      rw [h0, hc l, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => ?_
    have combine_arithmetic_bounds : (aeval E.y Res)⁻¹ * aeval (sign_order_data_of_scale_and_function E) (c l j) ∈ gen E.y := by
      rw [← hgen, ← h_loc_14595]
      exact mul_mem (inv_mem (adjoin_root_elim_eq _ _)) (adjoin_root_elim_eq _ _)
    exact Submodule.smul_mem _ (⟨_, combine_arithmetic_bounds⟩ : gen E.y) (Submodule.subset_span ⟨j, rfl⟩)
  have co_mul_vec_eq_map_of_real_mul_vec := fun l => exists_residue_approximation hG h_arg_14177 har_101 E (G (2 * s + 1)) _ Y (x l) hθ hy
    (alg_of_size_mono (by omega) (hx l).2.2) (hmem l)
  choose a p q hxa hpq using co_mul_vec_eq_map_of_real_mul_vec
  have hden : ∀ l j, ∃ not_countable_image_ball : ℕ, not_countable_image_ball ≠ 0 ∧ ∃ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : MvPolynomial (Fin (card E.τ)) ℤ,
      map (algebraMap ℤ ℚ) prime_dvd_of_deriv_eq_zero_of_residue_eq_zero = (not_countable_image_ball : MvPolynomial (Fin (card E.τ)) ℚ) * c l j :=
    fun l j => exists_integral_multiple_mv_polynomial _
  choose not_countable_image_ball hnc prime_dvd_of_deriv_eq_zero_of_residue_eq_zero hcz using hden
  have h_loc_21100 : ∀ l j, aeval (sign_order_data_of_scale_and_function E) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero l j) = not_countable_image_ball l j * aeval (sign_order_data_of_scale_and_function E) (c l j) := fun l j => by
    rw [← aeval_map_algebraMap ℚ, hcz, map_mul, map_natCast]
  have huniq : ∀ l j, aeval E.y Res * a l j = aeval (sign_order_data_of_scale_and_function E) (c l j) := by
    intro l
    have h := monic_relation_power_basis (sign_order_data_of_scale_and_function E) (F.map (rename_to_fin E)) (h_monic_9.map _) Y (eval_nested_sign_coordinates hF)
      (fun j => aeval E.y Res * a l j - aeval (sign_order_data_of_scale_and_function E) (c l j))
      (fun j => C ((not_countable_image_ball l j : ℕ) : ℤ) * (rename_to_fin E Res * rename_to_fin E (p l j)) - rename_to_fin E (q l j) * prime_dvd_of_deriv_eq_zero_of_residue_eq_zero l j)
      (fun j => C ((not_countable_image_ball l j : ℕ) : ℤ) * rename_to_fin E (q l j))
      (fun j => by
        rw [map_mul, aeval_C, aeval_rename_to_fin]
        exact mul_ne_zero (by simpa using hnc l j) (hpq l j).2.2.2.1)
      (fun j => by
        have e1 : aeval (sign_order_data_of_scale_and_function E) (C ((not_countable_image_ball l j : ℕ) : ℤ) * rename_to_fin E (q l j)) = (not_countable_image_ball l j : E.K) * aeval E.y (q l j) := by
          rw [map_mul, aeval_C, aeval_rename_to_fin]; simp
        have e2 : aeval (sign_order_data_of_scale_and_function E) (C ((not_countable_image_ball l j : ℕ) : ℤ) * (rename_to_fin E Res * rename_to_fin E (p l j)) - rename_to_fin E (q l j) * prime_dvd_of_deriv_eq_zero_of_residue_eq_zero l j) =
            (not_countable_image_ball l j : E.K) * (aeval E.y Res * aeval E.y (p l j)) -
              aeval E.y (q l j) * ((not_countable_image_ball l j : E.K) * aeval (sign_order_data_of_scale_and_function E) (c l j)) := by
          rw [map_sub, map_mul, map_mul, map_mul, aeval_C, aeval_rename_to_fin, aeval_rename_to_fin, aeval_rename_to_fin, h_loc_21100]
          simp
        rw [e1, e2, ← (hpq l j).2.2.2.2]
        ring)
      (by
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← hc l, show ∑ j, aeval E.y Res * a l j * Y ^ (j : ℕ) = aeval E.y Res * ∑ j, a l j * Y ^ (j : ℕ) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, ← hxa l, sub_self])
    exact fun j => sub_eq_zero.mp (h j)
  have hrel : ∀ l j, map (algebraMap ℤ ℚ) (rename_to_fin E (q l j)) * c l j =
      map (algebraMap ℤ ℚ) (rename_to_fin E Res * rename_to_fin E (p l j)) := fun l j => hindep (by
    simp only [map_mul, aeval_map_algebraMap, aeval_rename_to_fin, ← huniq l j, ← (hpq l j).2.2.2.2]
    ring)
  have h_loc_17349 : ∀ l j, ∃ h_loc_11212 : ℕ, 0 < h_loc_11212 ∧ h_loc_11212 ≤ 2 ^ G (G (G (2 * s + 1))) ∧
      ∃ d : MvPolynomial (Fin (card E.τ)) ℤ, map (algebraMap ℤ ℚ) d = (h_loc_11212 : MvPolynomial (Fin (card E.τ)) ℚ) * c l j :=
    fun l j => by
      have h_ne_zero_449 : rename_to_fin E (q l j) ≠ 0 := fun h => (hpq l j).2.2.2.1 (by rw [← aeval_rename_to_fin, h, map_zero])
      obtain ⟨m0, hm0⟩ := exists_coeff_ne_zero h_ne_zero_449
      obtain ⟨h_loc_11212, h_loc_8813, h_arg_14389, d, hd⟩ := exists_bounded_multiplier_of_map_mul_eq _ _ (c l j) (hrel l j) hm0
      refine ⟨h_loc_11212, h_loc_8813, h_arg_14389.trans ?_, d, hd⟩
      exact (Finset.single_le_sum (fun a _ => Nat.zero_le _) (mem_support_iff.mpr hm0)).trans
        (bounded_rename_of_le _ (hpq l j).2.2.1).2
  choose UnitRatioConditions h_le_2560 h_arg_1816 d hd using h_loc_17349
  set N2 : ℕ := ∏ t : κ × Fin (F.map (rename_to_fin E)).natDegree, UnitRatioConditions t.1 t.2 with hN2
  have h_lt_1134 : 0 < N2 := Finset.prod_pos fun t _ => h_le_2560 t.1 t.2
  set admissible_parameter_pair : κ → Fin (F.map (rename_to_fin E)).natDegree → ℕ := fun l j => ∏ t ∈ Finset.univ.erase (l, j), UnitRatioConditions t.1 t.2
  have h_loc_16950 : ∀ l j, N2 = UnitRatioConditions l j * admissible_parameter_pair l j := fun l j =>
    (Finset.mul_prod_erase _ (fun t : κ × Fin (F.map (rename_to_fin E)).natDegree => UnitRatioConditions t.1 t.2) (Finset.mem_univ (l, j))).symm
  set D : κ → Fin (F.map (rename_to_fin E)).natDegree → MvPolynomial (Fin (card E.τ)) ℤ := fun l j => C ((exists_symplectic_action_with_shift * admissible_parameter_pair l j : ℕ) : ℤ) * d l j with hD
  have h_loc_1026 : ∀ l j, aeval (sign_order_data_of_scale_and_function E) (d l j) = UnitRatioConditions l j * aeval (sign_order_data_of_scale_and_function E) (c l j) := fun l j =>
    aeval_eq_nat_mul_of_map _ (hd l j)
  have h_loc_18421 : ∀ l j, aeval E.y (rename_finite_coordinates E (D l j)) = ((exists_symplectic_action_with_shift * N2 : ℕ) : E.K) * aeval (sign_order_data_of_scale_and_function E) (c l j) := fun l j => by
    have e1 : aeval (sign_order_data_of_scale_and_function E) (D l j) = ((exists_symplectic_action_with_shift * admissible_parameter_pair l j : ℕ) : E.K) * aeval (sign_order_data_of_scale_and_function E) (d l j) := by
      simp only [hD]
      rw [map_mul, aeval_C]
      simp
    rw [aeval_sign_substitution, e1, h_loc_1026, h_loc_16950 l j]
    push_cast
    ring
  have h_loc_1546 : exists_symplectic_action_with_shift ≤ G^[9] (s + 1) := h_arg_10990
  have h_le_7364 : ∀ l j, UnitRatioConditions l j ≤ G^[6] (s + 1) := fun l j =>
    (h_arg_1816 l j).trans (hG.two_pow_succ_le_of_scale_separation (hG.apply_le_iterate_succ (hG.apply_le_iterate_succ hg1)))
  have h_le_2946 : card (κ × Fin (F.map (rename_to_fin E)).natDegree) ≤ G^[6] (s + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact hG.up (hG.mat_101 (i := 0) (show card κ ≤ s + 1 by omega) (show (F.map (rename_to_fin E)).natDegree ≤ s + 1 by omega))
      (by norm_num)
  have h_lt_931 : 0 < G^[6] (s + 1) := lt_of_lt_of_le (Nat.succ_pos s) (hG.le_iterate_of_growth 6 _)
  have h_le_8015 : N2 ≤ G^[7] (s + 1) := by
    have h1 : N2 ≤ G^[6] (s + 1) ^ card (κ × Fin (F.map (rename_to_fin E)).natDegree) := by
      rw [hN2]
      have := Finset.prod_le_pow_card Finset.univ (fun t : κ × Fin (F.map (rename_to_fin E)).natDegree => UnitRatioConditions t.1 t.2) (G^[6] (s + 1))
        fun t _ => h_le_7364 t.1 t.2
      simpa using this
    exact h1.trans ((Nat.pow_le_pow_right h_lt_931 h_le_2946).trans (hG.pow_le_span_bounded_monomials le_rfl le_rfl))
  have hN : exists_symplectic_action_with_shift * N2 ≤ G^[10] (s + 1) := hG.mat_101 h_loc_1546 (hG.up h_le_8015 (by norm_num))
  have h_le_5760 : exists_symplectic_action_with_shift * N2 ≤ 2 ^ G^[10] (s + 1) := hN.trans Nat.lt_two_pow_self.le
  have h_loc_10846 : Bounded_1 (8 * (s + 1) ^ 2) Res := by
    have h := (projective_image_of_principal_kernel s F Y hτ h_monic_9 h_ne_zero_193 hF).order_scale_bounded
    rw [hdisc] at h
    have h2 := bounded_rename_of_le (equivFin E.τ).symm h
    rwa [show rename (equivFin E.τ).symm (rename_to_fin E Res) = Res from rename_fin_inverse Res] at h2
  have h_loc_20842 : ∀ l j, Bounded_1 (G^[14] (s + 1)) (rename_finite_coordinates E (D l j)) := fun l j => by
    have h_monic_25 : Bounded_1 (G^[5] (s + 1)) (p l j) := bounded_of_lift (hG.apply_le_iterate_succ (hG.apply_le_iterate_succ hg1)) (hpq l j).2.1
    have h_loc_18040 : Bounded_1 (G^[5] (s + 1)) (q l j) := bounded_of_lift (hG.apply_le_iterate_succ (hG.apply_le_iterate_succ hg1)) (hpq l j).2.2.1
    have h_lt_297 : Bounded_1 (G^[12] (s + 1)) (C ((exists_symplectic_action_with_shift * N2 : ℕ) : ℤ) * (Res * p l j)) := by
      have h1 : Bounded_1 (G^[10] (s + 1)) (C ((exists_symplectic_action_with_shift * N2 : ℕ) : ℤ) : MvPolynomial E.τ ℤ) :=
        bounded_int_const _ (by rw [Int.natAbs_natCast]; exact h_le_5760)
      have h2 := mv_polynomial_mul_bounded_add h1 (mv_polynomial_mul_bounded_add h_loc_10846 h_monic_25)
      refine bounded_of_lift ?_ h2
      have e1 : 8 * (s + 1) ^ 2 + G^[5] (s + 1) ≤ G^[11] (s + 1) :=
        hG.lev_100 (hG.up h_loc_9582 (by norm_num)) (hG.up le_rfl (by norm_num))
      exact hG.lev_100 (hG.up le_rfl (by norm_num)) e1
    have wed_100 : aeval E.y (q l j) * aeval E.y (rename_finite_coordinates E (D l j)) =
        aeval E.y (C ((exists_symplectic_action_with_shift * N2 : ℕ) : ℤ) * (Res * p l j)) := by
      rw [h_loc_18421, map_mul, map_mul, aeval_C, ← huniq l j, ← (hpq l j).2.2.2.2]
      simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast]
      ring
    have hquot : Quo_100 (G^[12] (s + 1)) E.y (aeval E.y (rename_finite_coordinates E (D l j))) :=
      ⟨_, _, h_lt_297, bounded_of_lift (hG.up le_rfl (by norm_num)) h_loc_18040, (hpq l j).2.2.2.1, wed_100⟩
    have log_height_le_of_size_bound := (h_loc_22492 E (G^[12] (s + 1)) E.τ).1 E.y _
      (fun i => alg_of_size_mono ((show 1 ≤ s + 1 by omega).trans (hG.le_iterate_of_growth 12 _)) (alg_106 E.y i)) hquot
    have hb := h_loc_14536 E (G (G^[12] (s + 1))) (rename_finite_coordinates E (D l j))
      (hτ.trans ((Nat.le_succ s).trans ((hG.le_iterate_of_growth 12 _).trans (hG.weight_lt_of_boundary_bound _).le))) log_height_le_of_size_bound
    rwa [← Function.iterate_succ_apply' G 12, ← Function.iterate_succ_apply' G 13] at hb
  refine ⟨exists_symplectic_action_with_shift * N2, fun l => ∑ j, Polynomial.C (rename_finite_coordinates E (D l j)) * Polynomial.X ^ (j : ℕ),
    fun l => ((singleton_height_bound_iff l).scaleRoots (C (N2 : ℤ))).map (rename_finite_coordinates E), Nat.mul_pos hN1 h_lt_1134, fin (k := 10) (by norm_num) hN,
    h_ne_zero_563, fun l => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact height_bound_mono_2 (fin (k := 14) (by norm_num) le_rfl) (height_bound_sum_monomials _ (h_loc_20842 l)
      (hms.trans ((Nat.le_succ s).trans (hG.le_iterate_of_growth 14 _))))
  · have hn : ∀ k ≤ (singleton_height_bound_iff l).natDegree, N2 ^ k ≤ 2 ^ G^[10] (s + 1) := fun k hk =>
      ((Nat.pow_le_pow_right h_lt_1134 (hk.trans (polynomial_condition_6 l).2.1.1)).trans
        ((Nat.pow_le_pow_left (h_le_8015.trans (hG.up le_rfl (by norm_num))) _).trans
          (hG.pow_le_span_bounded_monomials le_rfl le_rfl))).trans Nat.lt_two_pow_self.le
    have aev_102 := height_bound_scale_roots (singleton_height_bound_iff l) N2 (polynomial_condition_6 l).2.1 hn
    have hle : G^[9] (s + 1) + G^[10] (s + 1) ≤ G^[40] s :=
      fin (k := 11) (by norm_num) (hG.lev_100 (hG.up le_rfl (by norm_num)) le_rfl)
    exact height_bound_mono_2 hle (height_polynomial_bound_rename _ aev_102)
  · exact ((Polynomial.monic_scaleRoots_iff _).mpr (polynomial_condition_6 l).1).map _
  · simp only [Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h_loc_18421]
    rw [mul_assoc, hc l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [eval_map_sign_substitution]
    have h := Polynomial.scaleRoots_eval₂_eq_zero (aeval (sign_order_data_of_scale_and_function E)).toRingHom (s := C (N2 : ℤ)) (polynomial_condition_6 l).2.2
    have e : ((exists_symplectic_action_with_shift * N2 : ℕ) : E.K) * x l = (aeval (sign_order_data_of_scale_and_function E)).toRingHom (C (N2 : ℤ)) * ((exists_symplectic_action_with_shift : E.K) * x l) := by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [show (algebraMap ℤ E.K) (N2 : ℤ) = (N2 : E.K) by simp]
      push_cast
      ring
    rw [e]
    exact h

end w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10.integral_polynomial_condition
