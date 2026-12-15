module

public import P.ConstantFamilyConditionIff_M70655
public import P.ScaledPairSumEqIff_M89896
public import P.RenamingSymm_M08489

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteConfigurations_2
variable {ρ κ : Type} {E : Finset ℝ} {I I' J : Finset indexed_three_by_three_matrix} {j : ℕ} {L : ℝ}

private theorem scaled_pair_eq_smul_iff (Y : RelationTerm indexed_three_by_three_matrix) (g : Equiv.Perm (Fin (2 ^ j))) (ω ω' : CMFieldProperties_1 I j) :
    (g • ω).scaled_pair_sum Y = (g • ω').scaled_pair_sum Y ↔ ω.scaled_pair_sum Y = ω'.scaled_pair_sum Y := by
  rw [CMFieldProperties_1.scaled_pair_sum_smul, CMFieldProperties_1.scaled_pair_sum_smul]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (g i), fun h => by rw [h]⟩

private theorem permuted_filtration_comparison (h : I ⊆ J) (h' : I' ⊆ J) (blo_104 : J ⊆ I ∪ I') (hE : ∀ a ∈ E, 0 < a)
    {x : κ → configuration_space indexed_three_by_three_matrix} {x' : configuration_space indexed_three_by_three_matrix} (hx : ∀ i, (x i).FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I')
    (g g' : Equiv.Perm (Fin (2 ^ j))) (q : Option (κ × E)) (a b : CMFieldProperties_1 J j) :
    indexed_matrix_event_family (pair_sum_setoid x I E j) x' I' j q (g • a.exists_residue_specialization h, g' • a.exists_residue_specialization h') (g • b.exists_residue_specialization h, g' • b.exists_residue_specialization h') ↔
      pair_sum_setoid (fun i => (x i).add x') J E j q a b := by
  rcases q with _ | ⟨i, t, ht⟩
  · refine ⟨fun ⟨h1, h2⟩ => CMFieldProperties_1.split_injective h h' blo_104 (Prod.ext ?_ ?_), fun hab => ?_⟩
    · exact MulAction.injective g h1
    · exact MulAction.injective g' h2
    · rw [show a = b from hab]
  · have h0 := hE t ht
    refine ((scaled_pair_eq_smul_iff ..).and (scaled_pair_eq_smul_iff ..)).trans
      ((CMFieldProperties_1.scaled_pair_sum_specialization_eq h h' ((hx i).pos t h0) (hx'.pos t h0) a b).symm.trans ?_)
    rw [← show (x i).add x' t = x i t ⊓ x' t from ite_eq_right h0.not_ge]
    rfl

private theorem log_product_lower_bound {k m lo hi A B : ℝ} (hk : 2 ≤ k) (hm : 0 < m) (hhi : 0 < hi) (hA : 0 < A) (hB : 0 < B)
    (h1 : (1 - 1 / k) * m * A ≤ lo * B) (h2 : hi * B ≤ (1 + 1 / k) * m * A) :
    Real.log m + Real.log A - 2 / k ≤ Real.log lo + Real.log B ∧
      Real.log hi + Real.log B ≤ Real.log m + Real.log A + 2 / k := by
  have hu : 0 < 1 / k := by positivity
  have hu' : 1 / k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk
  have h_loc_4741 : 2 / k = 2 * (1 / k) := by ring
  have hp : 0 < (1 - 1 / k) * m * A := mul_pos (mul_pos (by linarith) hm) hA
  have hlo : 0 < lo := (mul_pos_iff_of_pos_right hB).1 (hp.trans_le h1)
  have h3 := Real.log_le_log hp h1
  have h4 := Real.log_le_log (mul_pos hhi hB) h2
  rw [Real.log_mul (by positivity) hA.ne', Real.log_mul (by positivity) hm.ne', Real.log_mul hhi.ne' hB.ne'] at h4
  rw [Real.log_mul (left_ne_zero_of_mul hp.ne') hA.ne', Real.log_mul (by linarith) hm.ne',
    Real.log_mul hlo.ne' hB.ne'] at h3
  have h5 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / k by positivity)
  have abv_100 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - 1 / k by linarith)
  have h7 : (1 - 1 / k)⁻¹ ≤ 1 + 2 * (1 / k) := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  constructor <;> linarith

private theorem filtration_of_disjoint_union (hd : Disjoint I I') {n : ℕ} {e : Fin (n + 1) → ℝ} (he : FiltrationBreakpoints E n e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j, #(I ∪ I') ≤ j → ∀ x x' : configuration_space indexed_three_by_three_matrix, Local_1 (I ∪ I') E x → Local_1 (I ∪ I') E x' →
      x.FiniteLeftContinuousFiltration I → x'.FiniteLeftContinuousFiltration I' → configuration_statistic (x.add x') (I ∪ I') j ≤ configuration_statistic x I j + configuration_statistic x' I' j ∧
        configuration_statistic x I j + configuration_statistic x' I' j ≤ configuration_statistic (x.add x') (I ∪ I') j + K * (det_scaled_evaluations_eq_smul j * (j + 1)) := by
  obtain ⟨C, hC⟩ := relation_term_bound_add I I' hd
  refine ⟨e (Fin.last n) * |C| / 2, by have := he.nonneg_of_invariant_approximation (Fin.last n); positivity, fun j hj x x' hx hx' h h' => ?_⟩
  have hsum {y : configuration_space indexed_three_by_three_matrix} (hy : Local_1 (I ∪ I') E y) := configuration_statistic_eq_half hy.1.1 e he.mono he.zero (he.image ▸ hy.2.2)
  have exists_square_parameter_configuration (α : Fin n) : 0 ≤ e α.succ - e α.castSucc := sub_nonneg.2 (he.mono.monotone α.castSucc_le_succ)
  have hpos (α : Fin n) : 0 < e α.succ := he.zero ▸ he.mono (Fin.succ_pos α)
  have outside_exceptional_primes (α : Fin n) := hC j hj _ _ (h.pos _ (hpos α)) (h'.pos _ (hpos α))
  have log_height_add_le_of_finrank_le (α : Fin n) : x.add x' (e α.succ) = x (e α.succ) ⊓ x' (e α.succ) := ite_eq_right (hpos α).not_ge
  have hw : 0 ≤ det_scaled_evaluations_eq_smul j / 2 := by have := linear_coeff_bound_nonneg j; positivity
  have hK : e (Fin.last n) * |C| / 2 * (det_scaled_evaluations_eq_smul j * (j + 1)) =
      det_scaled_evaluations_eq_smul j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (|C| * (j + 1)) := by
    rw [← sum_mul, he.bounded_filtration_square_formula]
    ring
  simp only [hsum (local_add hx hx'), hsum hx, hsum hx', hK, log_height_add_le_of_finrank_le, ← mul_add, ← sum_add_distrib]
  refine ⟨mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (outside_exceptional_primes α).1 (exists_square_parameter_configuration α)) hw,
    mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ((outside_exceptional_primes α).2.trans ?_) (exists_square_parameter_configuration α)) hw⟩
  gcongr
  exact le_abs_self C

theorem exists_common_filtration_refinement [Fintype ρ] [Fintype κ] (hd : Disjoint I I') {x : κ → configuration_space indexed_three_by_three_matrix} {x' : configuration_space indexed_three_by_three_matrix}
    (hx : ∀ i, Local_1 (I ∪ I') E (x i)) (hx' : Local_1 (I ∪ I') E x') (h : ∀ i, (x i).FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I') :
    ∃ K K' : ℝ, ∀ (j : ℕ) (L : ℝ) (C : BlockMatrixModel ρ κ E) (β : κ → ℝ), #(I ∪ I') + 1 ≤ j → 0 < L → tensor_moment_formula C.φ j L →
      |(C.relation_witness_row (pair_sum_setoid (fun i => (x i).add x') (I ∪ I') E j) fun i => β i - configuration_statistic ((x i).add x') (I ∪ I') j) -
        C.relation_witness_row (pair_sum_setoid x I E j) fun i => β i - configuration_statistic (x i) I j + L * (CompatibleLieEmbedding (I ∪ I') j - CompatibleLieEmbedding I j)| ≤
      L * (2 / 2 ^ j) + K * (det_scaled_evaluations_eq_smul j * (j + 1)) + K' / L := by
  classical
  obtain ⟨n, e, he⟩ := exists_additive_lp_isometry hx'.2.2.1
  obtain ⟨K, hK, h_loc_3002⟩ := filtration_of_disjoint_union hd he
  obtain ⟨c, hc⟩ := exists_bounded_permutation_pairs (subset_union_left (s₁ := I)) subset_union_right hd subset_rfl
  set Y := e (Fin.last n)
  have hY : 0 ≤ Y := he.nonneg_of_invariant_approximation _
  refine ⟨K + Y * c, Y ^ 2 * Real.log (Fintype.card (HomogeneousAdditionLaw I')), fun j L C β hj hL hC => ?_⟩
  obtain ⟨m, lo, hi, g, hlo, hm, h1, h2, h_loc_18314⟩ := hc j hj
  have hj' : #(I ∪ I') ≤ j := by omega
  have h_le_1637 : #I ≤ j := (card_le_card subset_union_left).trans hj'
  have h_le_4581 : #I' ≤ j := (card_le_card subset_union_right).trans hj'
  have := CMFieldProperties_1.nonempty_blowup_comparison hj'
  have := CMFieldProperties_1.nonempty_blowup_comparison h_le_1637
  have := CMFieldProperties_1.nonempty_blowup_comparison h_le_4581
  have hw := linear_coeff_bound_nonneg j
  have h_loc_22948 := h_loc_18314 (Classical.arbitrary _) (Classical.arbitrary _)
  have hm0 : 0 < m := (hlo.trans_le h_loc_22948.1).trans_le ((card_filter_le ..).trans_eq (by simp))
  have hhi : 0 < hi := hlo.trans_le (h_loc_22948.1.trans h_loc_22948.2)
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have hcard (I : Finset indexed_three_by_three_matrix) [Nonempty (CMFieldProperties_1 I j)] : (0 : ℝ) < Fintype.card (CMFieldProperties_1 I j) := by
    exact_mod_cast Fintype.card_pos
  have hk : (2 : ℝ) ≤ 2 ^ j := le_self_pow₀ one_le_two (by omega)
  obtain ⟨h_loc_22453, h_loc_4268⟩ := log_product_lower_bound hk (by exact_mod_cast hm0) (by exact_mod_cast hhi) (hcard _)
    (mul_pos (hcard _) (hcard _)) h1 h2
  rw [Real.log_mul (hcard _).ne' (hcard _).ne', ← CompatibleLieEmbedding, ← CompatibleLieEmbedding, ← CompatibleLieEmbedding] at h_loc_22453 h_loc_4268
  have h_le_1153 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have h_le_4430 : Real.log m ≤ c * (j + 1) := by
    refine (Real.log_le_log (by exact_mod_cast hm0) (Nat.cast_le.2 hm)).trans ?_
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    have : j * Real.log 2 ≤ j * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    gcongr
    linarith
  have h_le_4947 : Y * det_scaled_evaluations_eq_smul j * Real.log m ≤ Y * c * (det_scaled_evaluations_eq_smul j * (j + 1)) :=
    (mul_le_mul_of_nonneg_left h_le_4430 (by positivity)).trans_eq (by ring)
  have huniv := mul_le_mul_of_nonneg_right (hC.univ_bound_last_coordinate he hL) h_le_1153
  have hbase := mul_le_mul_of_nonneg_right (hC.auxiliary_power_bounds he) h_le_1153
  have h_loc_7522 := mul_le_mul_of_nonneg_left h_loc_22453 hL.le
  have h_loc_22843 := mul_le_mul_of_nonneg_left h_loc_4268 hL.le
  have hτ := fun c => permuted_filtration_comparison subset_union_left subset_union_right subset_rfl he.localized_indicator_weight_sub_eq h h' (g c).1 (g c).2
  have ht' (a b) (hab : indexed_matrix_event_family (pair_sum_setoid x I E j) x' I' j none a b) : a = b := Prod.ext hab.1 hab.2
  have hei_109 := C.relation_row_log_lower_bound _ hτ ht' hlo (fun p => by convert (h_loc_18314 p.1 p.2).1)
    fun i => β i - configuration_statistic ((x i).add x') (I ∪ I') j - C.φ.g univ * Real.log m
  have h_loc_8174 := C.relation_row_log_estimate _ hτ (fun _ _ hab => hab) ht' (fun p => by convert (h_loc_18314 p.1 p.2).2)
    fun i => β i - configuration_statistic ((x i).add x') (I ∪ I') j - C.φ.g (level_seven_fiber_relations E) * Real.log m
  obtain ⟨γ, hγ, h_loc_14981, h_loc_22332⟩ := C.exists_uniform_block_bound (pair_sum_setoid x I E j) hC he hL hx'.1 hx'.2.2 h_le_4581
  simp only [sub_add_cancel, hγ, hC.fiber_relations_eq_zero_level he hL] at hei_109 h_loc_8174
  have e1 : 0 ≤ L * (2 / 2 ^ j) := by positivity
  have e2 : 0 ≤ K * (det_scaled_evaluations_eq_smul j * (j + 1)) := by positivity
  have spe_100 : 0 ≤ Y * c * (det_scaled_evaluations_eq_smul j * (j + 1)) := by positivity
  have finite_prime_condition_of_max_valuation_diff : 0 ≤ Y ^ 2 * Real.log (Fintype.card (HomogeneousAdditionLaw I')) / L :=
    div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)) hL.le
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨h_loc_8174.trans (C.relation_witness_row_le_add _ (by linarith) fun i => ?_),
    (C.relation_witness_row_le_add _ (by linarith) fun i => ?_).trans (add_le_add_left hei_109 _)⟩
  · linarith [(h_loc_3002 j hj' _ _ (hx i) hx' (h i) h').2]
  · linarith [(h_loc_3002 j hj' _ _ (hx i) hx' (h i) h').1]

end Ari_102.FiniteConfigurations.FiniteConfigurations_2
