import P.FiniteListCondition_M08194

noncomputable section
namespace w_arith.E.PrimeListAlgorithms
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

theorem modular_bound_of_interpolation (hR : list_support_condition) (h_loc_4634 : list_enumeration_condition) (int_109 : finite_list_uniform_bound) (polynomial_condition_6 : list_computability_condition_2) (hD : computable_prime_condition)
    (h_prime_5 : prime_computability_1) (h5 : list_computability_1) (h_mem_380 : finite_list_bound_1) (hE : list_selection_condition) : finite_list_selection_condition := by
  intro F hF T s m hT hτ global_bound_of_local_estimates_1 hA hε hN hmN J blo_104 M hM h_loc_9014
  have hH : CubicSplittingHeightData T s m := ⟨hT, hτ, global_bound_of_local_estimates_1, hA, hε, hN, hmN⟩
  have h_loc_16021 : 0 ≤ J := le_trans (Nat.cast_nonneg _) blo_104
  obtain ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, h_loc_14388⟩ := hF T s m hT hτ global_bound_of_local_estimates_1 hA hε hN hmN J blo_104 M hM h_loc_9014
  have h_loc_7132 : 0 < J := h_prime_5 q J hq h_loc_16021 rat_norm_inv_two_le_one
  refine ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := h_loc_14388 y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_arg_894, h_loc_4299, hU, h_loc_23584, h_le_1770, h_loc_10644⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, h_arg_894, h_loc_4299, hU, h_loc_23584, h_le_1770, fun y' hy' => ?_⟩
  have h0 := int_109 T _ J q y e p y' hT hV hy'
  have hrd := h_loc_4634 T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (h_loc_10644 y' hy')
  have factorial_smul_divided_power := hD T _ J q y e hT h_loc_7132 hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have h_loc_17530 := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, h_ne_zero_669, h_loc_9386, hlen, mat_106⟩ := polynomial_condition_6 T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g ∧ w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h_loc_21736 := factorial_smul_divided_power r hr f hf
    have h2' := mat_106 f hf
    refine ⟨mul_nonneg h_loc_21736.1 h2'.1, ?_⟩
    have := mul_le_mul h_loc_21736.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨analytic_geometry, hC⟩ := h5 r.pl (fun f => w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, rea_104⟩ := hrd r hr
  have ht := h_mem_380 r.pl (fun f => w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g)
    (fun f => Con_101.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => Con_101.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' f.P))
    (fun f => Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (Con_101.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 rea_104 h_loc_17530
  have he := hE T.k m _ r.γ s.N hk global_bound_of_local_estimates_1 hmN analytic_geometry hC h_ne_zero_669 h_loc_9386
  exact ht.trans (add_le_add le_rfl he)

theorem modular_bound_of_local_conditions (h_le_8729 : finite_list_condition) (h1b : list_support_condition_1) (h_loc_13632 : finite_list_hypothesis) (h2b : finite_enumeration_condition) (h_lt_1297 : list_partition_condition) (h_loc_17252 : finite_list_condition_3)
    (h_loc_809 : finite_list_reduction) (h2f : lifted_relation_eval_bounds) (h3a : list_cover_condition) (h_le_2024 : finite_list_cover_condition) (h_loc_20182 : finite_list_extension_condition) (h_loc_1004 : finite_list_condition_of_partition_and_support) (h_lt_978 : finite_list_condition_1) (h_le_377 : list_membership_condition)
    (h_le_5644 : finite_list_uniform_bound) (h_loc_9234 : finset_list_condition) (h_le_3014 : finite_list_bound) (h_le_5256 : list_enumeration_of_selection_and_bound_1) (h_arg_4728 : finite_list_bound_1) (h_arg_11196 : list_selection_condition)
    (polynomial_condition_6 : list_computability_condition_2) (hD : computable_prime_condition) (h_prime_5 : prime_computability_1) (h5 : list_computability_1) : finite_list_selection_condition :=
  have h_loc_4259 := h_le_2024 h3a
  have h_loc_10714 := h_loc_20182 h_loc_4259 h_loc_13632 h_lt_1297 h2b h_le_8729 h1b polynomial_condition_6
  have hPl := h_loc_1004 h_loc_4259 h_loc_10714 h2b h_lt_1297 h_le_8729 h1b polynomial_condition_6 h2f
  have h_loc_22970 := h_loc_9234 h_le_8729 h2b h_lt_1297 h1b polynomial_condition_6
  modular_bound_of_interpolation (h_lt_978 hPl h3a h2b h_lt_1297 h_le_8729 h_loc_17252 h_loc_809 h1b polynomial_condition_6 h2f) (h_le_5256 h_le_377 h_loc_22970 h_le_3014) h_le_5644 polynomial_condition_6 hD h_prime_5 h5 h_arg_4728 h_arg_11196

end w_arith.E.PrimeListAlgorithms
