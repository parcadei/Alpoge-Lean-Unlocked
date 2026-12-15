import P.PolynomialTransformConstant_M18780

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith PolynomialRelations_9

private theorem exists_uniform_place_bound (h_arg_8497 : exists_weighted_witt_auxiliary_polynomial) {N q : ℕ} (d t : ℕ) (hN : 2 ≤ N) (p : ℕ)
    [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (ChainMatrixConditions : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)) :
    ∃ (P₀ : Pol_101 K fun _ : Fin N => packing_count N q t + 1) (γ : ℝ), P₀ ≠ 0 ∧ P₀ ∈ weighted_polynomial_subspace p _ K 1 γ ∧ γ ≤
        polynomial_family_index_bound N q d t ∧ ∀ f i,
      ev K _ (matrix_witt_coordinates p K (packing_count N q t) N (ChainMatrixConditions f)) P₀ ∈ weighted_polynomial_submodule_1 p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {i})
          ((kappa9_1 N q t + 1) * packing_degree_bound_1 N q d t) := by
  have adj_101 : (0 : ℝ) ≤ packing_degree_bound_1 N q d t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ packing_count N q t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ lie_representation_prod N q t := Nat.cast_nonneg _
  have h_le_6568 : (4 * packing_count N q t + 4) * (packing_count N q t + 1) * (lie_representation_prod N q t + 1) ≤ packing_degree_bound_1 N q d t := by
    unfold packing_degree_bound_1; omega
  have hTm : ((4 * packing_count N q t + 4) * (packing_count N q t + 1) * (lie_representation_prod N q t + 1) : ℝ) ≤ packing_degree_bound_1 N q d t := by
    exact_mod_cast h_le_6568
  have hb : 8 * (q + 1) * N ≤ 2 ^ kappa6_1 N q := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hX : 16 ≤ packing_poly_bound N t := by unfold packing_poly_bound; nlinarith
  have hm : packing_count N q t + 1 = packing_poly_bound N t ^ 2 * (2 * kappa6_1 N q) :=
    Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by omega) 2) (by unfold kappa6_1; omega))
  have h_loc_24704 : (16 : ℝ) ≤ packing_poly_bound N t := by exact_mod_cast hX
  have hx : (0 : ℝ) < 1 - 1 / packing_poly_bound N t := sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))
  have hlo_200 : (0 : ℝ) ≤ kappa9_1 N q t := Nat.cast_nonneg _
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, (packing_count N q t + 1) * (1 - 1 / packing_poly_bound N t) * θ =
      (kappa9_1 N q t + 1) * packing_degree_bound_1 N q d t :=
    ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  have h_loc_21225 : 8 * (N : ℝ) ≤ θ := by
    have h₁ : (N : ℝ) * 2 ≤ lie_representation_prod N q t := by
      have : 48 * N ≤ lie_representation_prod N q t := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
          (Nat.le_mul_of_pos_right _ t.succ_pos)
      exact_mod_cast (by omega : N * 2 ≤ lie_representation_prod N q t)
    refine le_of_mul_le_mul_left ?_ (show 0 <
        (packing_count N q t + 1 : ℝ) * (1 - 1 / packing_poly_bound N t) by positivity)
    calc _ ≤ (packing_count N q t + 1 : ℝ) * 1 * ((4 * packing_count N q t + 4) * (lie_representation_prod N q t + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
            (by nlinarith only [h₁, hm0, hr0]) (by positivity) (by positivity)
      _ ≤ _ := by rw [hθ]; linarith only [mul_nonneg hlo_200 adj_101, hTm]
  obtain ⟨P₀, γ, h₀, h₁, h₂, h₃⟩ := h_arg_8497 p K N q (kappa6_1 N q) (packing_poly_bound N t) (packing_count N q t) θ ChainMatrixConditions
      (by omega) hb hX hm h_loc_21225
  refine ⟨P₀, γ, h₀, h₁, h₂.trans (le_of_mul_le_mul_left ?_ hx), hθ ▸ h₃⟩
  have hs : 8 ≤ kappa8_1 N q := by unfold kappa8_1 kappa7_1; omega
  have key : (kappa9_1 N q t + 1) * (packing_poly_bound N t + 2) + (kappa9_1 N q t + kappa8_1 N q) ≤
      (kappa9_1 N q t + kappa8_1 N q) * packing_poly_bound N t := by
    have y2 : 2 ≤ N * (t + 1) := hN.trans (Nat.le_mul_of_pos_right _ t.succ_pos)
    rw [kappa9_1, packing_poly_bound, mul_assoc 64, mul_right_comm _ (kappa8_1 N q), mul_assoc 16]
    generalize N * (t + 1) = y at y2
    nlinarith only [Nat.mul_le_mul_left y hs, Nat.mul_le_mul_right (kappa8_1 N q) y2, hs]
  have commutator_of_weight_vector : ((kappa9_1 N q t : ℝ) + 1) * (1 + 2 / packing_poly_bound N t) ≤
      (1 - 1 / packing_poly_bound N t) * (kappa9_1 N q t + kappa8_1 N q) := by
    have : ((kappa9_1 N q t : ℝ) + 1) * (packing_poly_bound N t + 2) + (kappa9_1 N q t + kappa8_1 N q) ≤
        (kappa9_1 N q t + kappa8_1 N q) * packing_poly_bound N t := by
      exact_mod_cast key
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < packing_poly_bound N t by linarith)
    field_simp
    linarith
  calc _ = N * (1 + 2 / packing_poly_bound N t) * ((packing_count N q t + 1) * (1 - 1 / packing_poly_bound N t) * θ) := by ring
    _ = N * packing_degree_bound_1 N q d t * ((kappa9_1 N q t + 1) * (1 + 2 / packing_poly_bound N t)) := by rw [hθ]; ring
    _ ≤ N * packing_degree_bound_1 N q d t * ((1 - 1 / packing_poly_bound N t) * (kappa9_1 N q t + kappa8_1 N q)) :=
        mul_le_mul_of_nonneg_left commutator_of_weight_vector (by positivity)
    _ = _ := by simp only [polynomial_family_index_bound]; push_cast; ring

theorem polynomial_packing_estimate : polynomial_packing_condition := by
  intro h_arg_8497 exists_chart_for_parameter_fiber h_finite_24 h_arg_7891 h_loc_22355 h_loc_7044 hDiv
  intro N q d t u hN hd p _ hp R _ σ B h_loc_13883 M M₀ sec_103 j₁ j₂ h_loc_15441 hj hM h_loc_3537 dif_105 c h' hc hh'
  classical
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, h_le_6674, galois_valuation_estimate, h_arg_10087⟩ := scaled_polynomial_degree_estimate (N := N) (q := q) (d := d) (t := t)
      (u := u) hN hd
  have adj_101 : (0 : ℝ) ≤ packing_degree_bound_1 N q d t := Nat.cast_nonneg _
  have h_le_6568 : (4 * packing_count N q t + 4) * (packing_count N q t + 1) * (lie_representation_prod N q t + 1) ≤ packing_degree_bound_1 N q d t := by
    unfold packing_degree_bound_1; omega
  have integral_base_eq : (4 * packing_count N q t + 4 : ℝ) ≤ packing_degree_bound_1 N q d t := by
    have h1 : 4 * packing_count N q t + 4 ≤ (4 * packing_count N q t + 4) * ((packing_count N q t + 1) * (lie_representation_prod N q t + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at h1
    exact_mod_cast h1.trans h_le_6568
  choose P0 γ h_loc_25138 h_arg_8292 hds h_arg_14399 using fun i : Fin d =>
    exists_uniform_place_bound h_arg_8497 d t hN p (PrimeLocalAnalysis.padic_matrix_set_transform p) (map_matrix_witt p N q d σ B i)
  have h_le_8212 : ∀ I : Mat_100 fun _ : Fin N => packing_count N q t + 1, 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I :=
    fun I => degree_nonneg_of_effective (fun _ => zero_le_one) I
  have hframe : ∀ i f (I : Mat_100 fun _ : Fin N => packing_count N q t + 1), finrank_adjoin_le_card_of_galois_labels p 1 I ≤
      4 * (packing_count N q t : ℝ) + 3 → ∀ j,
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1)
          (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t) N (map_matrix_witt p N q d σ B i f))
          (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I (P0 i)) ∈ weighted_polynomial_submodule_1 p (fun _ : Fin N => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
              (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {j})
        (kappa9_1 N q t * packing_degree_bound_1 N q d t + 1) := by
    intro i f I hI j
    exact weighted_polynomial_submodule_antitone (h_finite_24 p (PrimeLocalAnalysis.padic_matrix_set_transform p) N _ _ (P0 i) _ _ (determinant_coeff_nonzero σ B i f (dif_105 i f))
        (h_arg_14399 i f) I hI j) (by linarith)
  have h_mem_832 : ∀ i (I : Mat_100 fun _ : Fin N => packing_count N q t + 1)
      (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)),
      finrank_adjoin_le_card_of_galois_labels p 1 I ≤ 4 * (packing_count N q t : ℝ) + 3 →
      (∃ R' : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1,
          R' ∈ weight_filtration_1 p _ _ 1 (witt_degree_bound N q d t) ∧
        R' ∈ weight_filtration_1 p _ _ (fun x => auxiliary_variable_weight_2 N q d t c h' x.1) (recursive_packing_degree_estimate N q d t u h' 0 / d) ∧
        witt_polynomial_substitution p N q d t (packing_count N q t + 1) i a (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I (P0 i)) - R' ∈ associated_submodule_2 p
            (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
          (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)) * weight_filtration_1 p _ _ 1 (witt_degree_bound N q d t)) ∧
      witt_polynomial_substitution p N q d t (packing_count N q t + 1) i a (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I (P0 i)) ∈
        (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.exists_scaled_comparison_maps, i)) ^ packing_degree_bound_1 N q d t} ⊔
            associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
          (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1))) * weight_filtration_1 p _ _ 1 (witt_degree_bound N q d t) ∧
      witt_polynomial_substitution p N q d t (packing_count N q t + 1) i a (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I (P0 i)) ∈
        weight_filtration_1 p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
                (packing_degree_bound_1 N q d t + (polynomial_family_index_bound N q d t : ℝ)) := by
    intro i I a hI
    have h_loc_5482 := derivative_mem_weighted_subspace I (h_arg_8292 i)
    have hγ' : γ i - finrank_adjoin_le_card_of_galois_labels p 1 I ≤ polynomial_family_index_bound N q d t := by linarith [hds i, h_le_8212 I]
    exact ⟨h_loc_7044 N q d t u hN hd p hp R σ B h_loc_13883 M M₀ sec_103 j₁ j₂ dif_105 c h' hc hh' i a _ _ h_loc_5482 hγ'
        (fun f j => weighted_polynomial_submodule_antitone (hframe i f I hI j) (le_add_of_nonneg_right zero_le_one)),
      hDiv exists_chart_for_parameter_fiber h_finite_24 N q d t u hN hd p hp R σ B h_loc_13883 M M₀ sec_103 j₁ j₂ hM dif_105 i a _ _ h_loc_5482 hγ'
        (fun f j => hframe i f I hI j),
      meb_100 (witt_substitution_mem_weighted_submodule i a h_loc_5482) (by linarith [h_le_8212 I])⟩
  choose R' hR1 h_le_389 h_loc_21996 using fun i I a hI => (h_mem_832 i I a hI).1
  have h_loc_5511 : (d : ℝ) * witt_degree_bound N q d t ≤ self_pairing_eq_one_of_not_isomorphic N q d t u := by exact_mod_cast n1
  have h_loc_10060 : (d : ℝ) * (packing_degree_bound_1 N q d t + witt_degree_bound N q d t) ≤ self_pairing_eq_one_of_not_isomorphic N q d t u := by exact_mod_cast power_growth_estimate_of_le_pow
  have exists_square_parameter_configuration : ∀ ch : Fin d → (Mat_100 (fun _ : Fin N => packing_count N q t + 1) ×
      (Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))),
      (∀ i, finrank_adjoin_le_card_of_galois_labels p 1 (ch i).1 ≤ 4 * (packing_count N q t : ℝ) + 3) →
      ∏ i, witt_polynomial_substitution p N q d t (packing_count N q t + 1) i (ch i).2 (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) (ch i).1 (P0 i)) ∈
        (auxiliary_polynomial_weight p N q d σ (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u) (auxiliary_matrix_entry_polynomial N q d t R B h_loc_13883 M M₀ sec_103 j₁ j₂)
          (auxiliary_variable_weight_2 N q d t c h') (recursive_packing_degree_estimate N q d t u h') (iterated_packing_bound N q d t u) 1 ⊔ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p)
              (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
          (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1))) * weight_filtration_1 p
          (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
              (d * (packing_degree_bound_1 N q d t + (polynomial_family_index_bound N q d t : ℝ) + witt_degree_bound N q d t)) := by
    intro ch hch
    exact weighted_matrix_height_estimate hd σ B h_loc_13883 M M₀ sec_103 j₁ j₂ c h' (Nat.cast_nonneg _) h_loc_5511 h_loc_10060 _
      (fun i => R' i (ch i).1 (ch i).2 (hch i)) (fun i => hR1 _ _ _ _) (fun i => h_le_389 _ _ _ _)
      (fun i => h_loc_21996 _ _ _ _) (fun i => (h_mem_832 i _ _ (hch i)).2.1)
          (fun i => (h_mem_832 i _ _ (hch i)).2.2)
  have hinj : ∀ i : Fin d,
      Function.Injective (fun x : Fin (N - 1) × Fin N => ((auxiliary_variable_index_1.y x.1 x.2 : auxiliary_variable_index_1 N q d), i)) := by
    intro i x y hxy
    have h1 := congrArg Prod.fst hxy
    simp only [auxiliary_variable_index_1.y, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  obtain ⟨h, hG, hlo_102⟩ := binary_form_submodule_condition (p := p)
      (dep := (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)) (K := (PrimeLocalAnalysis.padic_matrix_set_transform p))
          (auxiliary_polynomial_weight p N q d σ (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u) (auxiliary_matrix_entry_polynomial N q d t R B h_loc_13883 M M₀ sec_103 j₁ j₂)
          (auxiliary_variable_weight_2 N q d t c h') (recursive_packing_degree_estimate N q d t u h') (iterated_packing_bound N q d t u) 1 ⊔ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p)
              (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
          (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)))
    (fun ch : Mat_100 (fun _ : Fin N => packing_count N q t + 1) × (Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) =>
      finrank_adjoin_le_card_of_galois_labels p 1 ch.1 ≤ 4 * (packing_count N q t : ℝ) + 3)
    (fun i => disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (X (auxiliary_variable_index_1.exists_bounded_degree_map, i)) ^ packing_degree_bound_1 N q d t)
    (fun i ch => ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1)
        (auxiliary_witt_lift p N q d (packing_count N q t + 1) i ch.2)
      (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) ch.1 (P0 i)))
    (fun _ => {h | h ≠ 0 ∧ ∃ δ, h.IsHomogeneous δ ∧ δ ≤ packing_polynomial_dimension_bound N q d t})
    (fun i h => disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (aeval ![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁,
            column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₂] h))
    (δ₀ := d * (packing_degree_bound_1 N q d t + (polynomial_family_index_bound N q d t : ℝ) + witt_degree_bound N q d t))
        (b := decomposition_bound N (packing_count N q t) (polynomial_family_index_bound N q d t))
    (fun ch hch => exists_square_parameter_configuration ch hch)
        ⟨(0, 0), by
            simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.support_zero, Finset.sum_empty, Finsupp.sum_zero_index,
                map_zero]; positivity⟩
    (fun i coordinate_linear_map_2 hNN => by
      obtain ⟨hb, h_arg_5566, hne_101, h_loc_13085, h_loc_11299, dedekind_bound_of_eliminant⟩ :=
          h_arg_7891 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1 N q d × Fin d) N (packing_count N q t)
        (polynomial_family_index_bound N q d t) (fun b j => ((auxiliary_variable_index_1.y b j : auxiliary_variable_index_1 N q d), i)) hN (hinj i)
        (lt_of_le_of_lt h_le_6674 hp) (P0 i) (γ i) (h_loc_25138 i) (h_arg_8292 i) (hds i) coordinate_linear_map_2
        (fun a I hI => hNN (I, a) hI) j₁ j₂ hj
      exact ⟨hb, ⟨hne_101, h_arg_5566, h_loc_13085, h_loc_11299⟩, dedekind_bound_of_eliminant⟩)
  choose δ h_le_7123 h_le_5794 using fun i => (hG i).2
  refine ⟨fun i => binary_polynomial_component (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) (h i), δ,
    fun i => ⟨binary_component_ne_zero _ (hG i).1, binary_polynomial_component_is_homogeneous _ (h_le_7123 i), h_le_5794 i⟩, ?_⟩
  have key := auxiliary_matrix_estimate hN σ B h_loc_13883 M M₀ sec_103 j₁ j₂ c h' h_loc_22355 h_arg_10087 h δ h_le_7123 h_le_5794 hlo_102
  refine mem_mul_weight_filtration_mono_1 _ key ?_
  have hn3 : ((d * (packing_degree_bound_1 N q d t + polynomial_family_index_bound N q d t + witt_degree_bound N q d t) + d * decomposition_bound N (packing_count N q t)
      (polynomial_family_index_bound N q d t) +
      d * packing_polynomial_dimension_bound N q d t : ℕ) : ℝ) ≤ half_auxiliary_pairing_bound N q d t u := by exact_mod_cast polynomial_bound_by_sixth_power
  have h_le_4618 : ((d * ((N + 1) * packing_polynomial_dimension_bound N q d t) + d * (packing_degree_bound_1 N q d t + packing_polynomial_dimension_bound N q d t) : ℕ) : ℝ) ≤
      half_auxiliary_pairing_bound N q d t u := by
    exact_mod_cast eight_mul_sq_le_add_three_cube
  push_cast at hn3 h_le_4618
  exact max_le (by linarith) (by linarith)

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
