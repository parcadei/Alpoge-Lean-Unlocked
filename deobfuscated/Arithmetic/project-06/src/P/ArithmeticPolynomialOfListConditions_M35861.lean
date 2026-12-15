import P.PrimeComputability_M57821

namespace w_arith.E.PrimeListAlgorithms
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

theorem arithmetic_polynomial_of_list_conditions (h1 : list_computability_condition_2) (h2 : computable_prime_condition) (h3 : prime_computability_1) (h4 : list_computation_condition) (h5 : list_computability_1)
    (abv_100 : list_computability_condition_1) (h7 : list_algorithm_condition) (h_loc_9582 : list_complexity_condition) : w_arith.E.constant_m_growth_of_packing := by
  intro BoundedIntegralSolution FP hD hP T hT hτ
  have hk : 1 ≤ T.k := hT.card.2.2
  have h_le_8537 : T.k + 1 ≤ 20 * T.k ^ 4 := (h7 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, h_lt_263, hsN, h_loc_13112, hs⟩ := hD T.dep T.n (20 * T.k ^ 4) hT.ne hT.dep (by have := hT.card.1; omega)
    (by have := hT.card.2.1; omega)
  obtain ⟨-, global_bound_of_local_estimates_1, h_measurable_7, hmN⟩ := h7 T.k (BoundedIntegralSolution (20 * T.k ^ 4)) (2 * T.k * BoundedIntegralSolution (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN h_loc_13112
  intro J blo_104 M hM h_loc_9014
  have hJ1 : ((FP (2 * T.k * BoundedIntegralSolution (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := blo_104
  have h_loc_16021 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have h_monic_27 : w_arith.derivation_finset_prod M ≤ ((2 * T.k * BoundedIntegralSolution (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    h_loc_9014.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast global_bound_of_local_estimates_1) h_loc_16021)
  obtain ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, hy⟩ := hP T s (2 * T.k * BoundedIntegralSolution (20 * T.k ^ 4)) hT hτ global_bound_of_local_estimates_1 h_measurable_7 h_lt_263 hsN hmN J hJ1 M hM h_monic_27
  have h_loc_7132 : 0 < J := h3 q J hq h_loc_16021 rat_norm_inv_two_le_one
  refine ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_arg_894, h_loc_4299, hU, h_loc_23584, h_le_1770, hR⟩ := hy y e hV
  obtain ⟨h_loc_21313, size_le_theta_pow, hkp, h_mem_1913⟩ :=
    h_loc_9582 T.k (BoundedIntegralSolution (20 * T.k ^ 4)) (2 * T.k * BoundedIntegralSolution (20 * T.k ^ 4)) p s.N σ hk rfl h_loc_13112 hsN h_loc_23584 h_le_1770
  refine ⟨p, hp, s.N * σ, h_arg_894, hkp, h_loc_21313, size_le_theta_pow, fun y' hy' => ?_⟩
  obtain ⟨hlo_200, h_arg_10075⟩ := hs p W ζ σ E y' h_loc_4299 hU h_mem_1913 h_le_1770
  have h_loc_21359 := hR y' hy'
  have factorial_smul_divided_power := h2 T _ J q y e hT h_loc_7132 hV
  intro r hr
  obtain ⟨hS, hK, h_le_2107, h_ne_zero_669, h_loc_9386, hlen, mat_106⟩ := h1 T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g ∧ w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h_loc_21736 := factorial_smul_divided_power r hr f hf
    have h2' := mat_106 f hf
    refine ⟨mul_nonneg h_loc_21736.1 h2'.1, ?_⟩
    have := mul_le_mul h_loc_21736.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨analytic_geometry, hC⟩ := h5 r.pl (fun f => w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have hlo_101 := abv_100 T.k (BoundedIntegralSolution (20 * T.k ^ 4)) (2 * T.k * BoundedIntegralSolution (20 * T.k ^ 4)) _ r.γ _ hk rfl hlo_200 analytic_geometry hC h_ne_zero_669 h_loc_9386
  have h_lt_537 : 0 < G.weighted_residue_sum s ζ E σ := by
    by_contra h
    push_neg at h
    have : (BoundedIntegralSolution (20 * T.k ^ 4) : ℝ) * G.weighted_residue_sum s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_le_6557 : matrix_list_prod_bound r.S = 1 := rfl
  have ht := h4 r.pl (fun f => w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g)
    (fun f => Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' f.P))
    (fun f => Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => w_arith.bounded_complexity_of_uniform_implication p T.dep (s.N * σ) y' r.S f.P)
    (fun f => w_arith.bounded_complexity_of_uniform_implication p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' (r.K T.o)))
    (w_arith.bounded_complexity_of_uniform_implication p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.weighted_residue_sum s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * BoundedIntegralSolution (20 * T.k ^ 4) : ℕ) : ℝ)) h_lt_537 (by positivity) (fun f hf => (hc f hf).1)
    (h_arg_10075 _ _ hS hK (by rw [h_le_6557]; omega))
    (fun f hf => ⟨h_arg_10075 _ _ hS (mat_106 f hf).2.2.1 (by have := (mat_106 f hf).2.2.2.1; rw [h_le_6557]; omega),
      h_arg_10075 _ _ hS (mat_106 f hf).2.2.2.2 (by rw [h_le_6557]; show 1 + 1 ≤ _; omega)⟩)
    (h_loc_21359 r hr)
  exact ht.trans (add_le_add le_rfl hlo_101)

end w_arith.E.PrimeListAlgorithms
