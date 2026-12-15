import P.ValuedLatticeSplittingEstimate_M03919
import P.WittTransformIsUnit_M11843
import P.LogResidueNormNonneg_M39754
import P.ComputableListBound_M24715
import P.ListDecomposition_M54510

namespace w_arith.AllDegreesForm_1
open Ari_102 w_arith.E w_arith.E.PrimeListAlgorithms
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

theorem finite_log_bound_holds_2 : finite_log_bound_2 := by
  intro D P hD hP F _ _ T J h_le_1248 h_loc_5752 hτ blo_104
  have hk : 1 ≤ T.k := h_le_1248.card.2.2
  have h_le_8537 : T.k + 1 ≤ 20 * T.k ^ 4 := by
    have := Nat.le_self_pow (n := 4) (by norm_num) T.k
    omega
  set k' := 20 * T.k ^ 4
  set m := 2 * T.k * D k'
  obtain ⟨s, hsA, h_lt_263, hsN, h_loc_13112, hs⟩ := hD T.dep T.n k' h_le_1248.ne h_le_1248.dep
    (by have := h_le_1248.card.1; omega) (by have := h_le_1248.card.2.1; omega)
  obtain ⟨-, global_bound_of_local_estimates_1, h_measurable_7, hmN⟩ := computable_list_bound_2 T.k (D k') m s.A s.N hk rfl hsA hsN h_loc_13112
  have hH : CubicSplittingHeightData T s m := ⟨h_le_1248, hτ, global_bound_of_local_estimates_1, h_measurable_7, h_lt_263, hsN, hmN⟩
  intro M hM h_loc_9014
  have h_loc_16021 : 0 ≤ J :=
    nonneg_of_mul_nonneg_right ((log_residue_norm_nonneg M).trans h_loc_9014) (by exact_mod_cast hk)
  have h_monic_27 : log_residue_norm M ≤ (m : ℝ) * J :=
    h_loc_9014.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast global_bound_of_local_estimates_1) h_loc_16021)
  obtain ⟨q, hq, rat_norm_inv_two_le_one, hy⟩ := hP F T s m J hH h_loc_5752 blo_104 M hM h_monic_27
  have h_loc_7132 : 0 < J := prime_computability_holds q J hq h_loc_16021 rat_norm_inv_two_le_one
  refine ⟨q, hq, rat_norm_inv_two_le_one, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, _, W, ζ, ξ, σ, l, τ, A, _, _, Z, w, hpq, h_loc_15601, h_arg_9446, hU, h_le_5518, h_loc_23584, h_le_1770,
    hR⟩ := hy y e hV
  obtain ⟨h_loc_21313, size_le_theta_pow, hkp, h_arg_7402⟩ := list_enumeration_computable T.k (D k') m p s.N σ hk rfl h_loc_13112 hsN h_loc_23584 h_le_1770
  refine ⟨p, hp, witt_hom_iterate p T.n τ, s.N * σ, hpq, witt_transform_is_unit h_loc_15601, hkp, h_loc_21313, size_le_theta_pow,
    fun y' hy' => ?_⟩
  have h_loc_4191 : ∀ v l', (q : witt_vector_ring p) ^ e v l' * WittVector.frobenius^[T.dep l' - 1] (y' v l') =
      τ (y v l') := fun v l' =>
    frobenius_iteration_identity (h_le_1248.dep l').1 (h_le_1248.dep l').2 τ q (e v l') (y v l')
      (y' v l') (hy' v l')
  have h_mem_1528 : (fun v l' => WittVector.frobenius^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := h_loc_4191 T.o l'
    rw [hV.zero, hV.small T.o h_le_1248.zero] at h
    simpa using h
  have h_loc_13610 := admissible_labels_satisfy_rules hτ h_loc_7132 hV
  have h_loc_10180 := valued_lattice_splitting_estimate L hH h_loc_13610 ξ Z w σ _ h_mem_1528 (hR _ h_loc_4191)
  obtain ⟨hlo_200, h_arg_10075⟩ := hs p W ζ ξ σ l Z w y' h_arg_9446 hU h_le_5518 h_arg_7402 h_le_1770
  have h_lt_537 : 0 < ultrascale_value ξ Z w σ s :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hlo_200) (Nat.cast_nonneg _)
  have hatom : ∀ a : SevenIndexConstraint T.ι T.V, matrix_list_prod_bound (BoundedLatticePairs.atom a) = 1 := fun _ => rfl
  intro r hr
  obtain ⟨hS, hK, h_le_2107, h_ne_zero_669, h_loc_9386, hlen, mat_106⟩ := InseparableResidueComparison.finite_list_computation T h_le_1248 k' (by omega) r hr
  have h_le_6557 : matrix_list_prod_bound r.S = 1 := rfl
  have hc : ∀ f ∈ r.pl, 0 ≤ log_residue_norm (y r.z f.ϖ) / J * f.g ∧
      log_residue_norm (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    obtain ⟨has_matrix_derivative_at_ratio, exists_normalized_moment_derivative⟩ := h_loc_13610 r hr f hf
    obtain ⟨hg0, hgk, -⟩ := mat_106 f hf
    have prime_measure_eq_4 : (T.k : ℝ) ≤ 3 * T.k := by linarith [(Nat.cast_nonneg T.k : (0 : ℝ) ≤ T.k)]
    exact ⟨mul_nonneg has_matrix_derivative_at_ratio hg0,
      ((mul_le_mul exists_normalized_moment_derivative hgk hg0 zero_le_one).trans_eq (one_mul _)).trans prime_measure_eq_4⟩
  obtain ⟨analytic_geometry, hC⟩ := list_condition_holds r.pl (fun f => log_residue_norm (y r.z f.ϖ) / J * f.g) T.k (3 * T.k)
    hlen (by positivity) hc
  have hlo_101 := list_computability T.k (D k') m _ r.γ _ hk rfl hlo_200 analytic_geometry hC h_ne_zero_669 h_loc_9386
  have ht := InseparableResidueComparison.list_decomposition r.pl (fun f => log_residue_norm (y r.z f.ϖ) / J * f.g)
    (fun f => Con_101.rel (lattice_pair_element ξ Z w σ s _ r.S) (lattice_pair_element ξ Z w σ s _ f.P))
    (fun f => Con_101.rel (lattice_pair_element ξ Z w σ s _ r.S)
      (lattice_pair_element ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => lattice_pair_comparison p T.dep (s.N * σ) y' r.S f.P)
    (fun f => lattice_pair_comparison p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (Con_101.rel (lattice_pair_element ξ Z w σ s _ r.S) (lattice_pair_element ξ Z w σ s _ (r.K T.o)))
    (lattice_pair_comparison p T.dep (s.N * σ) y' r.S (r.K T.o)) (ultrascale_value ξ Z w σ s)
    (1 / (k' : ℝ)) (1 / (m : ℝ)) h_lt_537 (by positivity) (fun f hf => (hc f hf).1)
    (h_arg_10075 _ _ hS hK (by rw [h_le_6557]; omega))
    (fun f hf => by
      obtain ⟨-, -, h_loc_8850, h_le_5327, h_arg_8245⟩ := mat_106 f hf
      exact ⟨h_arg_10075 _ _ hS h_loc_8850 (by rw [h_le_6557]; omega),
        h_arg_10075 _ _ hS h_arg_8245 (by rw [h_le_6557, hatom]; omega)⟩)
    (h_loc_10180 r hr)
  exact ht.trans (add_le_add le_rfl hlo_101)

end w_arith.AllDegreesForm_1
