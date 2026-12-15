import P.FiniteLogBoundHolds_M26648
import P.FiniteConditionOfCore_M59375
import P.AlmostSuperadditiveObservable_M23577

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.LieFactorIsomorphism
open Ari_102 Ari_102.number_field_zeta_condition NumberField w_arith.E w_arith.E.PrimeListAlgorithms
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

theorem finite_polynomial_height_estimate_1 (h_arg_365 : AlmostSuperadditiveObservable) {n a : ℕ} (hna : n ≤ a) :
    iteration_bound_condition (polynomial_height_bound_2 n) n a (polynomial_degree_bound_22 n a) := by
  rintro F _ _ T J h_le_1248 h1 hτ rfl hι blo_104
  have hk : 1 ≤ T.k := h_le_1248.card.2.2
  have h_le_8537 : T.k + 1 ≤ 20 * T.k ^ 4 := (computable_list_bound_2 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, h_lt_263, hsN, h_loc_13112, hs⟩ := exists_bounded_ultrascale T.dep T.n a (20 * T.k ^ 4) h_le_1248.ne h_le_1248.dep hι hna (by omega)
  obtain ⟨-, global_bound_of_local_estimates_1, h_measurable_7, hmN⟩ :=
    computable_list_bound_2 T.k (ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN h_loc_13112
  have hH : CubicSplittingHeightData T s (2 * T.k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) := ⟨h_le_1248, hτ, global_bound_of_local_estimates_1, h_measurable_7, h_lt_263, hsN, hmN⟩
  intro M hM h_loc_9014
  have h_loc_16021 : 0 ≤ J := by
    by_contra h
    have h := not_le.mp h
    have matrix_comparison_of_local_data : (0 : ℝ) < T.k := by exact_mod_cast hk
    have := mul_neg_of_pos_of_neg matrix_comparison_of_local_data h
    linarith [log_residue_norm_nonneg M]
  have h_monic_27 : log_residue_norm M ≤ ((2 * T.k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    h_loc_9014.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast global_bound_of_local_estimates_1) h_loc_16021)
  obtain ⟨q, hq, rat_norm_inv_two_le_one, hy⟩ := h_arg_365 F T s (2 * T.k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) J hH h1 blo_104 M hM h_monic_27
  have h_loc_7132 : 0 < J := prime_computability_holds q J hq h_loc_16021 rat_norm_inv_two_le_one
  refine ⟨q, hq, rat_norm_inv_two_le_one, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, hp0, W, ζ, ξ, σ, l, τ, A, hA, hA', Z, w, hpq, h_loc_15601, h_arg_9446, hU, h_le_5518, h_loc_23584, h_le_1770, hR⟩ :=
    hy y e hV
  obtain ⟨h_loc_21313, size_le_theta_pow, hkp, h_mem_1913⟩ :=
    list_enumeration_computable T.k (ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl h_loc_13112 hsN h_loc_23584 h_le_1770
  refine ⟨p, hp, witt_hom_iterate p T.n τ, s.N * σ, hpq, witt_transform_is_unit h_loc_15601, hkp, h_loc_21313, size_le_theta_pow, fun y' hy' => ?_⟩
  have h_loc_4191 : ∀ v l', (q : witt_vector_ring p) ^ e v l' * (WittVector.frobenius)^[T.dep l' - 1] (y' v l') = τ (y v l') :=
    fun v l' => frobenius_iteration_identity (h_le_1248.dep l').1 (h_le_1248.dep l').2 τ q (e v l') (y v l') (y' v l')
      (hy' v l')
  have h_mem_1528 : (fun v l' => (WittVector.frobenius)^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := h_loc_4191 T.o l'
    rw [hV.zero, hV.small T.o h_le_1248.zero] at h
    simpa using h
  have h_loc_10180 := valued_lattice_splitting_estimate L hH (admissible_labels_satisfy_rules hτ h_loc_7132 hV) ξ Z w σ _ h_mem_1528 (hR _ h_loc_4191)
  obtain ⟨hlo_200, h_arg_10075⟩ := hs p W ζ ξ σ l Z w y' h_arg_9446 hU h_le_5518 h_mem_1913 h_le_1770
  intro r hr
  obtain ⟨hS, hK, h_le_2107, h_ne_zero_669, h_loc_9386, hlen, mat_106⟩ := InseparableResidueComparison.finite_list_computation T h_le_1248 (20 * T.k ^ 4) (by omega) r hr
  have factorial_smul_divided_power := admissible_labels_satisfy_rules hτ h_loc_7132 hV r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ log_residue_norm (y r.z f.ϖ) / J * f.g ∧ log_residue_norm (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h_loc_21736 := factorial_smul_divided_power f hf
    have h2' := mat_106 f hf
    refine ⟨mul_nonneg h_loc_21736.1 h2'.1, ?_⟩
    have := mul_le_mul h_loc_21736.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨analytic_geometry, hC⟩ := list_condition_holds r.pl (fun f => log_residue_norm (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have hlo_101 := list_computability T.k (ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl hlo_200 analytic_geometry hC h_ne_zero_669 h_loc_9386
  have h_lt_537 : 0 < ultrascale_value ξ Z w σ s := by
    by_contra h
    have h := not_lt.mp h
    have : (ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4) : ℝ) * ultrascale_value ξ Z w σ s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_le_6557 : matrix_list_prod_bound r.S = 1 := rfl
  have ht := InseparableResidueComparison.list_decomposition r.pl (fun f => log_residue_norm (y r.z f.ϖ) / J * f.g)
    (fun f => Con_101.rel (lattice_pair_element ξ Z w σ s _ r.S) (lattice_pair_element ξ Z w σ s _ f.P))
    (fun f => Con_101.rel (lattice_pair_element ξ Z w σ s _ r.S) (lattice_pair_element ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => lattice_pair_comparison p T.dep (s.N * σ) y' r.S f.P)
    (fun f => lattice_pair_comparison p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (Con_101.rel (lattice_pair_element ξ Z w σ s _ r.S) (lattice_pair_element ξ Z w σ s _ (r.K T.o)))
    (lattice_pair_comparison p T.dep (s.N * σ) y' r.S (r.K T.o)) (ultrascale_value ξ Z w σ s) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) h_lt_537 (by positivity) (fun f hf => (hc f hf).1)
    (h_arg_10075 _ _ hS hK (by rw [h_le_6557]; omega))
    (fun f hf => ⟨h_arg_10075 _ _ hS (mat_106 f hf).2.2.1 (by have := (mat_106 f hf).2.2.2.1; rw [h_le_6557]; omega),
      h_arg_10075 _ _ hS (mat_106 f hf).2.2.2.2 (by rw [h_le_6557]; show 1 + 1 ≤ _; omega)⟩)
    (h_loc_10180 r hr)
  exact ht.trans (add_le_add le_rfl hlo_101)

end w_arith.AllDegreesForm_1.LieFactorIsomorphism
