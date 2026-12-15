import P.SpecialLinearLogScaleBound_M00914
import P.ExistsBoundedUltrascale_M88792
import P.ModelLiftingPrinciples_M94494

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.triple_place_condition
open Ari_102 Ari_102.number_field_zeta_condition MvPolynomial E E.RationalUltrascale E.PrimePowerResidues
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

theorem exists_period_endomorphism {Q J : ℝ} {K : ℕ} (hQ : 2 ≤ Q) (hK : 0 < K) (h_le_4909 : K ≤ Q ^ 6) (blo_104 : Q ^ (200 * K) ≤ J) :
    ∃ t : ℝ, Q ^ 200 ≤ t ∧ t ^ K ≤ J ∧ Real.log J ≤ t := by
  have entry_condition : 0 < Q := by linarith
  have complex_block_matrix : 0 < J := (pow_pos entry_condition _).trans_le blo_104
  have K0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hL : 200 * (K : ℝ) * Real.log Q ≤ Real.log J := by
    have := Real.log_le_log (pow_pos entry_condition _) blo_104
    rw [Real.log_pow] at this
    exact_mod_cast this
  obtain ⟨x, hx⟩ : ∃ x, Real.log J = K * (x + x) := ⟨Real.log J / K / 2, by field_simp; ring⟩
  have hQx : Q ^ 100 ≤ Real.exp x := by
    rw [← Real.exp_log (pow_pos entry_condition 100), Real.exp_le_exp, Real.log_pow]
    push_cast
    refine le_of_mul_le_mul_left ?_ K0
    linarith
  refine ⟨Real.exp (x + x), ?_, ?_, ?_⟩
  · rw [Real.exp_add, show 200 = 100 + 100 from rfl, pow_add]
    exact mul_le_mul hQx hQx (pow_pos entry_condition _).le (Real.exp_pos _).le
  · rw [← Real.exp_nat_mul, ← hx, Real.exp_log complex_block_matrix]
  · have h₁ : 2 * (K : ℝ) ≤ Real.exp x :=
      calc 2 * (K : ℝ) ≤ Q * Q ^ 6 := mul_le_mul hQ h_le_4909 K0.le entry_condition.le
        _ = Q ^ 7 := by ring
        _ ≤ Q ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ ≤ _ := hQx
    have h₂ : x ≤ Real.exp x := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)
    rw [hx, Real.exp_add]
    calc (K : ℝ) * (x + x) = 2 * K * x := by ring
      _ ≤ 2 * K * Real.exp x := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le

theorem log_bound_le_pow_six {n Q : ℕ} (hQ : 100 ≤ Q) (hn : n ≤ Q) : logarithmic_growth_index_1 n ≤ Q ^ 6 := by
  have q : 100 * Q ≤ Q * Q := Nat.mul_le_mul_right Q hQ
  have hb : logarithmic_scale n ≤ 220 * (Q * Q) := by
    have h₁ : (108 * n + 72) * (n + 1) ≤ 109 * Q * (2 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h₂ : mem_sup_multiples_iff 2000 n ≤ 20 * Q := by unfold mem_sup_multiples_iff; omega
    have h₃ : 109 * Q * (2 * Q) = 218 * (Q * Q) := by ring
    unfold logarithmic_scale
    omega
  have hc : log_growth_index n ≤ 230 * Q := by unfold log_growth_index; omega
  have h₁ : logarithmic_scale n * log_growth_index n ≤ 50600 * (Q * Q * Q) := (Nat.mul_le_mul hb hc).trans_eq (by ring)
  have h₂ : Q * Q ≤ Q * Q * Q := Nat.le_mul_of_pos_right _ (by omega)
  have h₃ : 100 * 100 * 100 * (Q * Q * Q) ≤ Q ^ 6 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hQ hQ) hQ)).trans_eq (by ring)
  unfold logarithmic_growth_index_1
  omega

theorem log_bound_mono {n a : ℕ} (h : n ≤ a) : logarithmic_growth_index_1 n ≤ logarithmic_growth_index_1 a := by
  unfold logarithmic_growth_index_1 log_growth_index logarithmic_scale mem_sup_multiples_iff
  gcongr

theorem prime_list_log_estimate (hL : logarithmic_sum_condition) {T : FiniteVariableData} {s : Pri_101.RationalUltrascale} {m a : ℕ} {J : ℝ}
    (hyp : PrimeListAlgorithms.CubicSplittingHeightData T s m) (hn : T.n ≤ a) (blo_104 : (logarithmic_partition_size a m : ℝ) ≤ J) :
    PrimeListAlgorithms.ultrascale_prime_bound T s m (logarithmic_partition_size a m) J := by
  obtain ⟨local_congruence_of_intertwining⟩ := G.exponent_growth
  obtain ⟨A⟩ := nonempty_dense_rational_places local_congruence_of_intertwining
  obtain ⟨d⟩ := nonempty_subspace_degree A
  obtain ⟨-, n0, hQ, h_loc_20795⟩ := cubic_splitting_size_bounds hyp
  have mono := log_bound_mono hn
  have shifted_commutator_sandwich_eq_zero : 0 < logarithmic_growth_index_1 T.n := by unfold logarithmic_growth_index_1; omega
  have low : (100 * m ^ 3) ^ (200 * logarithmic_growth_index_1 T.n) ≤ logarithmic_partition_size a m := Nat.pow_le_pow_right (by omega) (by omega)
  have mem_of_coordinate_extension : 10 ^ 6 * (mem_sup_multiples_iff 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ h_loc_20795
    have h₁ : mem_sup_multiples_iff 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold mem_sup_multiples_iff; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (mem_sup_multiples_iff 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, h_loc_18107, hK, exh_100⟩ := exists_period_endomorphism (Q := ((100 * m ^ 3 : ℕ) : ℝ)) (J := J)
    (by exact_mod_cast le_trans (by norm_num) hQ) shifted_commutator_sandwich_eq_zero
    ((Nat.cast_le.2 (log_bound_le_pow_six hQ h_loc_20795)).trans_eq (Nat.cast_pow _ _))
    ((Nat.cast_pow _ _).symm.trans_le ((Nat.cast_le.2 low).trans blo_104))
  have hT : 10 ^ 6 * ((mem_sup_multiples_iff 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ h_loc_18107
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 mem_of_coordinate_extension)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := model_lifting_principles_1.finite_set_bound_5 logarithmic_bound_data T.n _ _ _ _ J t (special_linear_log_scale_bound hT hK exh_100) hQ h_loc_20795 h_loc_18107
  obtain ⟨S, num, exi_138, sizes⟩ := hL d (RealEstimates_1.uniform_box_bounds d) T.n J t _ n0 hT hK exh_100 s₁ s₂
  exact cubic_splitting_height_bound logarithmic_bound_data model_lifting_principles_1 ⟨num, exi_138, hQ, n0, h_loc_20795, h_loc_18107, sizes⟩ hyp
    (Nat.pow_le_pow_right (by omega) (by omega))

open PrimeListAlgorithms in
theorem prime_list_bound_of_estimate {T : FiniteVariableData} {s : Pri_101.RationalUltrascale} {m Q : ℕ} {J : ℝ} (hH : CubicSplittingHeightData T s m) (h_loc_16021 : 0 ≤ J)
    (hF : ultrascale_prime_bound T s m Q J) : ultrascale_variable_condition T s m Q J := by
  have h_loc_4259 := InseparableResidueComparison.finite_list_cover_condition_holds InseparableResidueComparison.list_cover_condition_holds
  have h_loc_10714 := prime_modular_nat h_loc_4259 prime_modular_finset finite_configuration_criterion prime_residue_principle finite_residue_principle_1 modular_counting_principle InseparableResidueComparison.finite_list_computation
  have hPl := finite_list_condition_of_enumeration h_loc_4259 h_loc_10714 prime_residue_principle finite_configuration_criterion finite_residue_principle_1 modular_counting_principle InseparableResidueComparison.finite_list_computation InseparableResidueComparison.prime_residue_list_theorem
  have hR : list_support_condition := prime_list_residue_theorem hPl InseparableResidueComparison.list_cover_condition_holds prime_residue_principle finite_configuration_criterion finite_residue_principle_1 InseparableResidueComparison.finite_list_residue_theorem InseparableResidueComparison.prime_modular_list modular_counting_principle
    InseparableResidueComparison.finite_list_computation InseparableResidueComparison.prime_residue_list_theorem
  have h_loc_4634 : list_enumeration_condition := InseparableResidueComparison.list_enumeration_of_selection_and_bound list_membership_condition_holds logarithmic_bound_data.differential_membership_iff prime_cyclic_bound_holds
  have hT := hH.wf
  intro M hM h_loc_9014
  obtain ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, h_loc_14388⟩ := hF M hM h_loc_9014
  have h_loc_7132 : 0 < J := prime_computability_holds q J hq h_loc_16021 rat_norm_inv_two_le_one
  refine ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := h_loc_14388 y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_arg_894, h_loc_4299, hU, h_loc_23584, h_le_1770, h_loc_10644⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, h_arg_894, h_loc_4299, hU, h_loc_23584, h_le_1770, fun y' hy' => ?_⟩
  have h0 := weighted_congruence_component_compatibility T _ J q y e p y' hT hV hy'
  have hrd := h_loc_4634 T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (h_loc_10644 y' hy')
  have factorial_smul_divided_power := prime_computability T _ J q y e hT h_loc_7132 hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have h_loc_17530 := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, h_ne_zero_669, h_loc_9386, hlen, mat_106⟩ := InseparableResidueComparison.finite_list_computation T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g ∧ w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h_loc_21736 := factorial_smul_divided_power r hr f hf
    have h2' := mat_106 f hf
    refine ⟨mul_nonneg h_loc_21736.1 h2'.1, ?_⟩
    have := mul_le_mul h_loc_21736.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨analytic_geometry, hC⟩ := list_condition_holds r.pl (fun f => w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, rea_104⟩ := hrd r hr
  have ht := list_criterion r.pl (fun f => w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g)
    (fun f => Con_101.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => Con_101.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' f.P))
    (fun f => Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (Con_101.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 rea_104 h_loc_17530
  have he := prime_measure_bound_2 T.k m _ r.γ s.N hk hH.k hH.index_mem analytic_geometry hC h_ne_zero_669 h_loc_9386
  exact ht.trans (add_le_add le_rfl he)

open PrimeListAlgorithms in
theorem finite_log_bound_holds_2 : finite_log_bound_2 := by
  intro hL T a hT hτ hι hn
  have hk : 1 ≤ T.k := hT.card.2.2
  have h_le_8537 : T.k + 1 ≤ 20 * T.k ^ 4 := (computable_list_bound_2 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, h_lt_263, hsN, h_loc_13112, hs⟩ := exists_bounded_ultrascale T.dep T.n a (20 * T.k ^ 4) hT.ne hT.dep hι hn (by omega)
  obtain ⟨-, global_bound_of_local_estimates_1, h_measurable_7, hmN⟩ := computable_list_bound_2 T.k (ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN h_loc_13112
  intro J blo_104 M hM h_loc_9014
  have hJ1 : ((logarithmic_partition_size a (2 * T.k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := blo_104
  have h_loc_16021 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have h_monic_27 : w_arith.derivation_finset_prod M ≤ ((2 * T.k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    h_loc_9014.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast global_bound_of_local_estimates_1) h_loc_16021)
  obtain ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, hy⟩ := prime_list_bound_of_estimate ⟨hT, hτ, global_bound_of_local_estimates_1, h_measurable_7, h_lt_263, hsN, hmN⟩ h_loc_16021
    (prime_list_log_estimate hL ⟨hT, hτ, global_bound_of_local_estimates_1, h_measurable_7, h_lt_263, hsN, hmN⟩ hn hJ1) M hM h_monic_27
  have h_loc_7132 : 0 < J := prime_computability_holds q J hq h_loc_16021 rat_norm_inv_two_le_one
  refine ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_arg_894, h_loc_4299, hU, h_loc_23584, h_le_1770, hR⟩ := hy y e hV
  obtain ⟨h_loc_21313, size_le_theta_pow, hkp, h_mem_1913⟩ :=
    list_enumeration_computable T.k (ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl h_loc_13112 hsN h_loc_23584 h_le_1770
  refine ⟨p, hp, s.N * σ, h_arg_894, hkp, h_loc_21313, size_le_theta_pow, fun y' hy' => ?_⟩
  obtain ⟨hlo_200, h_arg_10075⟩ := hs p W ζ σ E y' h_loc_4299 hU h_mem_1913 h_le_1770
  have h_loc_21359 := hR y' hy'
  have factorial_smul_divided_power := prime_computability T _ J q y e hT h_loc_7132 hV
  intro r hr
  obtain ⟨hS, hK, h_le_2107, h_ne_zero_669, h_loc_9386, hlen, mat_106⟩ := InseparableResidueComparison.finite_list_computation T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g ∧ w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h_loc_21736 := factorial_smul_divided_power r hr f hf
    have h2' := mat_106 f hf
    refine ⟨mul_nonneg h_loc_21736.1 h2'.1, ?_⟩
    have := mul_le_mul h_loc_21736.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨analytic_geometry, hC⟩ := list_condition_holds r.pl (fun f => w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have hlo_101 := list_computability T.k (ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl hlo_200 analytic_geometry hC h_ne_zero_669 h_loc_9386
  have h_lt_537 : 0 < G.weighted_residue_sum s ζ E σ := by
    by_contra h
    push_neg at h
    have : (ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4) : ℝ) * G.weighted_residue_sum s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_le_6557 : matrix_list_prod_bound r.S = 1 := rfl
  have ht := InseparableResidueComparison.list_decomposition r.pl (fun f => w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g)
    (fun f => Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' f.P))
    (fun f => Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => w_arith.bounded_complexity_of_uniform_implication p T.dep (s.N * σ) y' r.S f.P)
    (fun f => w_arith.bounded_complexity_of_uniform_implication p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' (r.K T.o)))
    (w_arith.bounded_complexity_of_uniform_implication p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.weighted_residue_sum s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) h_lt_537 (by positivity) (fun f hf => (hc f hf).1)
    (h_arg_10075 _ _ hS hK (by rw [h_le_6557]; omega))
    (fun f hf => ⟨h_arg_10075 _ _ hS (mat_106 f hf).2.2.1 (by have := (mat_106 f hf).2.2.2.1; rw [h_le_6557]; omega),
      h_arg_10075 _ _ hS (mat_106 f hf).2.2.2.2 (by rw [h_le_6557]; show 1 + 1 ≤ _; omega)⟩)
    (h_loc_21359 r hr)
  exact ht.trans (add_le_add le_rfl hlo_101)

end w_arith.triple_place_condition
