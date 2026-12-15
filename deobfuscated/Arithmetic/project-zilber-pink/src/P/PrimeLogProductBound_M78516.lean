import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.E.RationalUltrascale (is_profile_comparison)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

private theorem degree_difference_bound {A : MaskedCoefficientBounds} {c : ℝ} (hL : EquivariantRadialContraction A c) {q : Nat.Primes} {p : A.X q}
    (hp : (A.exi_101 q).compact_chart_density_gluing p = 0) {T T' : A.M.Sub Unit} (exists_weighted_homogeneous_monic_relation : A.finrank_adjoin_le_card_of_galois_labels T' = A.finrank_adjoin_le_card_of_galois_labels T) :
    A.projective_residue_value q p T - Real.log (q : ℕ) * (√(Con_101.is_term_conditional_prod T T') * dist p ProjectiveKobayashiChain.o) ≤ A.projective_residue_value q p T' := by
  have h := (hL.twist.exists_eval_growth_lipschitz q p p hp hp).2.2 T T'
  have exh_100 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 h).2 exh_100
  rw [mul_sub] at hb
  simp only [MaskedCoefficientBounds.projective_residue_value, exists_weighted_homogeneous_monic_relation]
  linarith

private theorem prime_log_product_bound {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n} (hN : K.ScaleSeparationBounds_1) {q : Nat.Primes}
    {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.eval_append_rename_right 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by have := hN.prime_pow_pos 15; positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hδ
  have exh_100 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have h_loc_9582 : (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q : ℝ) ^ 7 := by rw [← pow_add]
  have h_loc_20698 := (hN.prime_pow_pos 8).ne'
  have h_loc_9734 := (hN.prime_pow_pos 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lam * K.J) :=
        mul_le_mul hs hr (mul_nonneg exh_100 hr0) (by have := hN.prime_pow_pos 15; positivity)
    _ = K.eval_append_rename_right 7 * K.J := by
        rw [BlockMatrixModel.eval_append_rename_right, BlockMatrixModel.lam, h_loc_9582]
        field_simp

private theorem rank_one_comparison_bound (exists_ring_maps_with_nilpotent_images : specialization_number_field_matrix_condition) {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : PrimeTestData K dep τ) (hN : K.ScaleSeparationBounds_1)
    (hS : ValuativeRankOneBounds K dep τ) {T T' : A.M.Sub Unit} {U : place_system_index K dep}
    (h : a.weighted_residue_bound T U (1 / (K.Q : ℝ) ^ 32) 3) (h' : a.weighted_residue_bound T' U (1 / (K.Q : ℝ) ^ 32) 3) :
    Con_101.is_term_conditional_prod T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := hN.mul_pow_le_geometric_moment (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hd := (exists_ring_maps_with_nilpotent_images a hN hS).2 T T' U _ _ 3 3 h h' hc
  have h_le_2297 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    div_le_div_of_nonneg_left zero_le_one (hN.prime_pow_pos 32) (hN.base_pow_mono (by norm_num))
  have h31 : 100 * (1 / (K.Q : ℝ) ^ 32) ≤ 1 / (K.Q : ℝ) ^ 31 :=
    hN.scaled_div_pow_le zero_le_one (by norm_num)
  have h_le_6153 : 1 / (K.Q : ℝ) ^ 31 ≤ 1 / (K.Q : ℝ) ^ 30 :=
    div_le_div_of_nonneg_left zero_le_one (hN.prime_pow_pos 30) (hN.base_pow_mono (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := (one_div_pos.2 (hN.prime_pow_pos 32)).le
  linarith

private theorem sum_scaled_weights_le {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n} (hN : K.ScaleSeparationBounds_1) :
    K.eval_append_rename_right 4 * K.J + K.eval_append_rename_right 7 * K.J + K.eval_append_rename_right 10 * K.J ≤ K.eval_append_rename_right 2 * K.J := by
  have h1 := hN.weighted_valuation_bound (i := 4) (j := 7) (by norm_num)
  have h2 := hN.weighted_valuation_bound (i := 7) (j := 10) (by norm_num)
  have h3 := hN.hundred_mul_later_le_earlier (i := 2) (j := 4) (by norm_num)
  have h4 := hN.scale_function_pos 4
  have h := mul_le_mul_of_nonneg_right (show K.eval_append_rename_right 4 + K.eval_append_rename_right 7 + K.eval_append_rename_right 10 ≤ K.eval_append_rename_right 2 by linarith)
    hN.scale_j_pos.le
  rw [add_mul, add_mul] at h
  exact h

theorem prime_bound_holds_1 : index_block_core_hypothesis := by
  intro _ exists_ring_maps_with_nilpotent_images valuation_bound_weighted_family A n ι _ _ K dep τ a hN hS V z x hz hx h_mem_2233
  obtain ⟨hxa, hW⟩ := hx
  have hb : ∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1 := hW.1
  have hL := K.S.exists_bihomogeneous_coordinates
  set l := V.norm_kronecker_eq_mul x.s x.t x.β
  set T₀ := (V.x x.s x.t).step l
  have h_le_8740 : -(K.eval_append_rename_right 4 * K.J) ≤ A.projective_residue_value a.q a.Λ T₀ := V.eq_zero_of_mem_kernel _ _ _ hb
  have hadm : ∀ w, a.SmallRangeSequence w → embedding_exponent_bound K a.q a.InvolutionPreservingRepresentation 2 w := fun w hw l I => by
    have h1 := hw l I
    have hX : 0 ≤ ((a.q : ℕ) : ℝ) ^ a.InvolutionPreservingRepresentation l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by positivity
    push_cast at h1 ⊢
    linarith
  have h_loc_20785 : a.SmallRangeSequence 0 := fun i I => by
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨hv1, -⟩ := valuation_bound_weighted_family a hN hS V
  have bounded_field_representation_one : ∀ T, A.exists_bounded_metric_extension (a.mv 0) T = T := fun T => by
    rw [a.eventually_bounded_scaled_displacement]
    exact A.arithmeticAction_1.one Unit T
  have h_loc_15247 : A.GeneratedSublattice T₀ := by
    have := (hv1 (a.mv 0) 0 x.s x.t l hW (a.polynomial_comparison_5 0 (hadm 0 h_loc_20785))).1.1
    rwa [bounded_field_representation_one] at this
  have hinv : ∀ g : configuration_permutation_subgroup, A.projective_residue_value a.q (g • a.Λ) (A.exists_bounded_metric_extension g T₀) = A.projective_residue_value a.q a.Λ T₀ :=
    fun g => (hL.twist.inv a.q g a.Λ).1 T₀ h_loc_15247
  have exists_weighted_homogeneous_monic_relation : ∀ g : configuration_permutation_subgroup, A.finrank_adjoin_le_card_of_galois_labels (A.exists_bounded_metric_extension g T₀) = A.finrank_adjoin_le_card_of_galois_labels T₀ := fun g => A.rank_invariant_under_extension g h_loc_15247
  have hvol : ∀ g : configuration_permutation_subgroup, (A.exi_101 a.q).compact_chart_density_gluing (g • a.Λ) = 0 :=
    fun g => (A.density_smul a.q g a.Λ).1.trans a.compact_chart_density_gluing
  have hsum := sum_scaled_weights_le hN
  have blo_104 := hN.scale_j_pos
  have h_loc_18332 := hN.scale_function_pos 7
  have h_loc_12663 := hN.scale_function_pos 10
  have h_loc_12209 := mul_pos h_loc_12663 blo_104
  change -(K.eval_append_rename_right 2 * K.J) ≤ A.projective_residue_value a.q (a.mv z • a.Λ) (A.exists_bounded_metric_extension (a.mv x.y) T₀)
  rcases h_mem_2233 with hy | ⟨hy, hst⟩ | ⟨h_loc_8439, eval2_smul_of_is_homogeneous⟩
  · rw [hy, hinv]
    nlinarith
  · rw [hy, bounded_field_representation_one]
    have pol_110 := (hv1 (a.mv z) z x.s x.t l hW (a.polynomial_comparison_5 z (hadm z hz))).2 hst
    have adj_101 := (hv1 (a.mv 0) 0 x.s x.t l hW (a.polynomial_comparison_5 0 (hadm 0 h_loc_20785))).2 hst
    rw [bounded_field_representation_one] at adj_101
    have hd : Con_101.is_term_conditional_prod (A.exists_bounded_metric_extension (a.mv z) T₀) T₀ ≤ 1 / (K.Q : ℝ) ^ 30 :=
      rank_one_comparison_bound exists_ring_maps_with_nilpotent_images a hN hS pol_110 adj_101
    have hc := degree_difference_bound hL (hvol (a.mv z)) (T := A.exists_bounded_metric_extension (a.mv z) T₀) (T' := T₀)
      (exists_weighted_homogeneous_monic_relation (a.mv z)).symm
    rw [hinv] at hc
    have hdist : dist (a.mv z • a.Λ) ProjectiveKobayashiChain.o = dist a.Λ ProjectiveKobayashiChain.o := by
      calc dist (a.mv z • a.Λ) ProjectiveKobayashiChain.o = dist (a.mv z • a.Λ) (a.mv z • (ProjectiveKobayashiChain.o : A.X a.q)) := by
            rw [(A.density_smul a.q (a.mv z) ProjectiveKobayashiChain.o).2]
        _ = dist a.Λ ProjectiveKobayashiChain.o := dist_smul _ _ _
    have hlip : Real.log (a.q : ℕ) * dist (a.mv z • a.Λ) ProjectiveKobayashiChain.o ≤
        (K.Q : ℝ) ^ 8 * K.lam * K.J := by
      rw [hdist]
      exact a.exists_eval_growth_lipschitz
    have hm : Real.log (a.q : ℕ) * (√(Con_101.is_term_conditional_prod (A.exists_bounded_metric_extension (a.mv z) T₀) T₀) *
        dist (a.mv z • a.Λ) ProjectiveKobayashiChain.o) ≤ K.eval_append_rename_right 7 * K.J := prime_log_product_bound hN hd dist_nonneg hlip
    clear hv1 pol_110 adj_101 hlip hdist hinv exists_weighted_homogeneous_monic_relation hvol bounded_field_representation_one h_loc_15247
    linarith
  · rw [h_loc_8439, a.eventually_bounded_scaled_displacement, one_smul]
    obtain ⟨h, h_le_545, hoff⟩ := a.small x.y eval2_smul_of_is_homogeneous
    have h_loc_2794 := (hv1 h x.y x.s x.t l hW hoff).1
    have h_le_1198 := (hv1 (a.mv x.y) x.y x.s x.t l hW (a.polynomial_comparison_5 x.y (hadm _ hxa))).1
    have hd : Con_101.is_term_conditional_prod (A.exists_bounded_metric_extension h T₀) (A.exists_bounded_metric_extension (a.mv x.y) T₀) ≤ 1 / (K.Q : ℝ) ^ 30 :=
      rank_one_comparison_bound exists_ring_maps_with_nilpotent_images a hN hS h_loc_2794 h_le_1198
    have hc := degree_difference_bound hL a.compact_chart_density_gluing (T := A.exists_bounded_metric_extension h T₀) (T' := A.exists_bounded_metric_extension (a.mv x.y) T₀)
      ((exists_weighted_homogeneous_monic_relation (a.mv x.y)).trans (exists_weighted_homogeneous_monic_relation h).symm)
    have hm := prime_log_product_bound hN hd dist_nonneg a.exists_eval_growth_lipschitz
    have homogeneous_component_mem_move := (hL.twist.exists_eval_growth_lipschitz a.q a.Λ (h • a.Λ) a.compact_chart_density_gluing (hvol h)).1 (A.exists_bounded_metric_extension h T₀)
    rw [hinv, dist_comm] at homogeneous_component_mem_move
    have h_cont_63 := (abs_le.1 homogeneous_component_mem_move).1
    clear hv1 h_loc_2794 h_le_1198 hoff hinv exists_weighted_homogeneous_monic_relation hvol bounded_field_representation_one h_loc_15247 homogeneous_component_mem_move
    linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
