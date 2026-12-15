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
  simp only [CMFieldProperties_1.scaled_pair_sum_smul, funext_iff]
  exact ⟨fun e i => by simpa using e (g i), fun e i => e _⟩

private theorem permuted_filtration_comparison (h : I ⊆ J) (h' : I' ⊆ J) (blo_104 : J ⊆ I ∪ I')
    (hE : ∀ a ∈ E, 0 < a)
    {x : κ → configuration_space indexed_three_by_three_matrix} {x' : configuration_space indexed_three_by_three_matrix} (hx : ∀ i, (x i).FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I')
    (g g' : Equiv.Perm (Fin (2 ^ j))) (q : Option (κ × E)) (a b : CMFieldProperties_1 J j) :
    indexed_matrix_event_family (pair_sum_setoid x I E j) x' I' j q (g • a.exists_residue_specialization h, g' • a.exists_residue_specialization h') (g • b.exists_residue_specialization h, g' • b.exists_residue_specialization h') ↔
      pair_sum_setoid (fun i => (x i).add x') J E j q a b := by
  rcases q with _ | ⟨i, t⟩
  · exact ⟨fun e => CMFieldProperties_1.split_injective h h' blo_104
      (Prod.ext (smul_left_cancel _ e.1) (smul_left_cancel _ e.2)),
      fun e => Prod.ext_iff.1 (congrArg (fun ω => (g • ω.exists_residue_specialization h, g' • ω.exists_residue_specialization h')) e)⟩
  · have ht : 0 < (t : ℝ) := hE t t.2
    show ((g • a.exists_residue_specialization h).scaled_pair_sum (x i t) = (g • b.exists_residue_specialization h).scaled_pair_sum (x i t) ∧
        (g' • a.exists_residue_specialization h').scaled_pair_sum (x' t) = (g' • b.exists_residue_specialization h').scaled_pair_sum (x' t)) ↔
      a.scaled_pair_sum ((x i).add x' t) = b.scaled_pair_sum ((x i).add x' t)
    rw [scaled_pair_eq_smul_iff, scaled_pair_eq_smul_iff, show (x i).add x' t = x i t ⊓ x' t from if_neg ht.not_ge,
      CMFieldProperties_1.scaled_pair_sum_specialization_eq h h' ((hx i).pos t ht) (hx'.pos t ht)]

private theorem log_product_lower_bound {k m lo hi A B : ℝ} (hk : 2 ≤ k) (hm : 0 < m) (hhi : 0 < hi)
    (hA : 0 < A) (hB : 0 < B)
    (h1 : (1 - 1 / k) * m * A ≤ lo * B) (h2 : hi * B ≤ (1 + 1 / k) * m * A) :
    Real.log m + Real.log A - 2 / k ≤ Real.log lo + Real.log B ∧
      Real.log hi + Real.log B ≤ Real.log m + Real.log A + 2 / k := by
  have hu : 1 / k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk
  have hu0 : 0 < 1 / k := one_div_pos.2 (by linarith)
  have height_cons_one_le_sum : 0 < 1 - 1 / k := by linarith
  have hw0 : 0 < 1 + 1 / k := by linarith
  have hlo : 0 < lo * B := (mul_pos (mul_pos height_cons_one_le_sum hm) hA).trans_le h1
  have wed_100 : (1 - 1 / k)⁻¹ ≤ 1 + 2 * (1 / k) := by
    rw [← one_div, div_le_iff₀ height_cons_one_le_sum]
    nlinarith [mul_nonneg hu0.le (sub_nonneg.2 hu)]
  have l1 := Real.one_sub_inv_le_log_of_pos height_cons_one_le_sum
  have exists_square_decomposition_of_quartic := Real.log_le_sub_one_of_pos hw0
  have a1 := Real.log_le_log (mul_pos (mul_pos height_cons_one_le_sum hm) hA) h1
  have a2 := Real.log_le_log (mul_pos hhi hB) h2
  rw [Real.log_mul (by rintro rfl; simp at hlo) hB.ne', Real.log_mul (mul_pos height_cons_one_le_sum hm).ne' hA.ne',
    Real.log_mul height_cons_one_le_sum.ne' hm.ne'] at a1
  rw [Real.log_mul hhi.ne' hB.ne', Real.log_mul (mul_pos hw0 hm).ne' hA.ne',
    Real.log_mul hw0.ne' hm.ne'] at a2
  have e2 : (2 : ℝ) / k = 2 * (1 / k) := by ring
  constructor <;> linarith

private theorem filtration_of_disjoint_union (hd : Disjoint I I') {n : ℕ} {e : Fin (n + 1) → ℝ} (he : FiltrationBreakpoints E n e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j, #(I ∪ I') ≤ j → ∀ x x' : configuration_space indexed_three_by_three_matrix, Local_1 (I ∪ I') E x →
      Local_1 (I ∪ I') E x' → x.FiniteLeftContinuousFiltration I → x'.FiniteLeftContinuousFiltration I' →
        configuration_statistic (x.add x') (I ∪ I') j ≤ configuration_statistic x I j + configuration_statistic x' I' j ∧
        configuration_statistic x I j + configuration_statistic x' I' j ≤ configuration_statistic (x.add x') (I ∪ I') j + K * (det_scaled_evaluations_eq_smul j * (j + 1)) := by
  obtain ⟨C, hC⟩ := relation_term_bound_add I I' hd
  refine ⟨e (Fin.last n) * |C| / 2, by have := he.nonneg_of_invariant_approximation (Fin.last n); positivity,
    fun j hj x x' hx hx' hxI h_mem_1888 => ?_⟩
  have hS (y) (hy : Local_1 (I ∪ I') E y) :=
    configuration_statistic_eq_half hy.1.1 e he.mono he.zero (he.image ▸ hy.2.2)
  have hs (α : Fin n) := he.mono (Fin.castSucc_lt_succ (i := α))
  have hpos (α : Fin n) : 0 < e α.succ := (he.nonneg_of_invariant_approximation _).trans_lt (hs α)
  have := linear_coeff_bound_nonneg j
  have log_height_add_le_of_finrank_le (α : Fin n) : x.add x' (e α.succ) = x (e α.succ) ⊓ x' (e α.succ) :=
    if_neg (hpos α).not_ge
  have h_loc_2657 (α : Fin n) := hC j hj _ _ (hxI.pos _ (hpos α)) (h_mem_1888.pos _ (hpos α))
  rw [hS x hx, hS x' hx', hS _ (local_add hx hx'), ← mul_add, ← sum_add_distrib]
  constructor
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => ?_) (by positivity)
    rw [← mul_add, log_height_add_le_of_finrank_le α]
    exact mul_le_mul_of_nonneg_left (h_loc_2657 α).1 (sub_nonneg.2 (hs α).le)
  · have h3 : e (Fin.last n) * |C| / 2 * (det_scaled_evaluations_eq_smul j * (j + 1)) =
        det_scaled_evaluations_eq_smul j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (|C| * (j + 1)) := by
      rw [← sum_mul, he.bounded_filtration_square_formula]; ring
    rw [h3, ← mul_add, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => ?_) (by positivity)
    rw [← mul_add, ← mul_add, log_height_add_le_of_finrank_le α]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (hs α).le)
    have := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : (0 : ℝ) ≤ j + 1)
    linarith [(h_loc_2657 α).2]

theorem exists_common_filtration_refinement [Fintype ρ] [Fintype κ] (hd : Disjoint I I') {x : κ → configuration_space indexed_three_by_three_matrix}
    {x' : configuration_space indexed_three_by_three_matrix} (hx : ∀ i, Local_1 (I ∪ I') E (x i)) (hx' : Local_1 (I ∪ I') E x')
    (h : ∀ i, (x i).FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I') :
    ∃ K K' : ℝ, ∀ (j : ℕ) (L : ℝ) (C : BlockMatrixModel ρ κ E) (β : κ → ℝ), #(I ∪ I') + 1 ≤ j → 0 < L →
      tensor_moment_formula C.φ j L →
      |(C.relation_witness_row (pair_sum_setoid (fun i => (x i).add x') (I ∪ I') E j) fun i =>
          β i - configuration_statistic ((x i).add x') (I ∪ I') j) -
        C.relation_witness_row (pair_sum_setoid x I E j) fun i => β i - configuration_statistic (x i) I j + L * (CompatibleLieEmbedding (I ∪ I') j - CompatibleLieEmbedding I j)| ≤
      L * (2 / 2 ^ j) + K * (det_scaled_evaluations_eq_smul j * (j + 1)) + K' / L := by
  obtain ⟨n, e, he⟩ := exists_additive_lp_isometry hx'.2.2.1
  obtain ⟨K, hK0, hK⟩ := filtration_of_disjoint_union hd he
  obtain ⟨c, hc⟩ := exists_bounded_permutation_pairs subset_union_left subset_union_right hd Subset.rfl
  refine ⟨K + e (Fin.last n) * c, e (Fin.last n) ^ 2 * Real.log (Fintype.card (HomogeneousAdditionLaw I')),
    fun j L C β hj hL hC => ?_⟩
  have hj' : #(I ∪ I') ≤ j := by omega
  have h_le_4581 := (card_le_card subset_union_right).trans hj'
  haveI := CMFieldProperties_1.nonempty_blowup_comparison ((card_le_card subset_union_left).trans hj')
  haveI := CMFieldProperties_1.nonempty_blowup_comparison h_le_4581
  haveI := CMFieldProperties_1.nonempty_blowup_comparison hj'
  obtain ⟨m, lo, hi, g, hle_130, h_lt_825, h1, h2, h_loc_20465⟩ := hc j hj
  have hc0 := h_loc_20465 (Classical.arbitrary _) (Classical.arbitrary _)
  have hm : 0 < m := hle_130.trans_le (hc0.1.trans ((card_filter_le _ _).trans_eq (by simp)))
  haveI := Fin.pos_iff_nonempty.1 hm
  let τ := fun c (ω : CMFieldProperties_1 (I ∪ I') j) =>
    ((g c).1 • ω.exists_residue_specialization subset_union_left, (g c).2 • ω.exists_residue_specialization subset_union_right)
  have hτ := fun c =>
    permuted_filtration_comparison subset_union_left subset_union_right Subset.rfl hx'.2.2.1 h h' (g c).1 (g c).2
  obtain ⟨γ, hγ, h_arg_6375, h_arg_7340⟩ := C.exists_uniform_block_bound (pair_sum_setoid x I E j) hC he hL hx'.1 hx'.2.2 h_le_4581
  have lc := log_product_lower_bound (le_self_pow₀ (by norm_num) (by omega)) (by exact_mod_cast hm)
    (by exact_mod_cast hle_130.trans_le (hc0.1.trans hc0.2)) (by positivity) (by positivity) h1 h2
  rw [Real.log_mul (by positivity) (by positivity)] at lc
  have h_le_4430 : Real.log m ≤ c * (j + 1) := by
    have := Real.log_le_log (by exact_mod_cast hm) (Nat.cast_le.2 h_lt_825)
    push_cast [← pow_mul, Real.log_pow] at this
    nlinarith [Real.log_two_lt_d9, (by positivity : (0 : ℝ) ≤ j * c), (by positivity : (0 : ℝ) ≤ c)]
  have hY := he.nonneg_of_invariant_approximation (Fin.last n)
  have := linear_coeff_bound_nonneg j
  have := Real.log_natCast_nonneg (Fintype.card (HomogeneousAdditionLaw I'))
  have hKj := fun i => hK j hj' (x i) x' (hx i) hx' (h i) h'
  rw [abs_sub_le_iff]
  constructor
  · have up := C.relation_row_log_estimate τ hτ (fun _ _ => id) (fun _ _ => Prod.ext_iff.2)
      (fun ⟨a, a'⟩ => by convert (h_loc_20465 a a').2)
      (fun i => β i - configuration_statistic ((x i).add x') (I ∪ I') j - L * Real.log m)
    simp only [hC.fiber_relations_eq_zero_level he hL, sub_add_cancel, hγ] at up
    refine sub_le_iff_le_add'.2 (up.trans (C.relation_witness_row_le_add _ (by positivity) fun i => ?_))
    have := mul_le_mul (hC.auxiliary_power_bounds he) h_le_4430 (Real.log_natCast_nonneg m) (by positivity)
    simp only [CompatibleLieEmbedding] at *
    linarith [(hKj i).2, mul_le_mul_of_nonneg_left lc.2 hL.le]
  · have exi_145 := C.relation_row_log_lower_bound τ hτ (fun _ _ => Prod.ext_iff.2) hle_130
      (fun ⟨a, a'⟩ => by convert (h_loc_20465 a a').1)
      (fun i => β i - configuration_statistic (x i) I j + L * (CompatibleLieEmbedding (I ∪ I') j - CompatibleLieEmbedding I j) - γ - L * Real.log lo)
    simp only [hC.fiber_relations_eq_zero_level he hL, sub_add_cancel, hγ] at exi_145
    refine sub_le_iff_le_add'.2 (exi_145.trans (C.relation_witness_row_le_add _ (by positivity) fun i => ?_))
    have := mul_le_mul_of_nonneg_right (hC.univ_bound_last_coordinate he hL) (Real.log_natCast_nonneg m)
    have : 0 ≤ K * (det_scaled_evaluations_eq_smul j * (j + 1)) + e (Fin.last n) ^ 2 * Real.log (Fintype.card (HomogeneousAdditionLaw I')) / L :=
      by positivity
    simp only [CompatibleLieEmbedding] at *
    linarith [(hKj i).1, mul_le_mul_of_nonneg_left lc.1 hL.le,
      mul_le_mul_of_nonneg_left h_le_4430 (by positivity : 0 ≤ e (Fin.last n) * det_scaled_evaluations_eq_smul j)]

end Ari_102.FiniteConfigurations.FiniteConfigurations_2
