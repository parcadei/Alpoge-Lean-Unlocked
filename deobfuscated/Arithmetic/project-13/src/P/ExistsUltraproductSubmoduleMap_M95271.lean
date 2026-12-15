module

public import P.DifferentialEliminationBound_M75933

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
open weighted_atlas_transform
variable {K : Type} [Field K] {M N : Fin_101.{0} K}

theorem WeightedTransformCompatibility.exists_ultraproduct_submodule_map {V V' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {e : weighted_atlas_transform.CoreHypotheses M} (he : WeightedTransformCompatibility V V' κ θ R e)
    (hκ : κ ≠ 0) (d : Fin_101.MeasurePreservingSubmoduleMap M N) (hd : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit V) (d.adjoint_sub_eq_smul_imaginary_unit V')) :
    ∃ e' : weighted_atlas_transform.CoreHypotheses N, WeightedTransformCompatibility (d.adjoint_sub_eq_smul_imaginary_unit V) (d.adjoint_sub_eq_smul_imaginary_unit V') κ θ R e' ∧ e'.z = d.adjoint_sub_eq_smul_imaginary_unit e.z ∧ e'.z' = d.adjoint_sub_eq_smul_imaginary_unit e.z' := by
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := exists_compatible_weighted_transform hd hκ θ R
  have hz : e'.z = d.adjoint_sub_eq_smul_imaginary_unit e.z := by
    rw [lie_bracket_eq_zero_of_ne.z, he.z]
    exact (ultraproduct_order_transfer_scalar_action _ _ _ R κ θ V).symm
  obtain ⟨the_104, prod, -⟩ := transport_weighted_condition_and_pairings d hd he.local_derivation_defect_le.2
  refine ⟨e', lie_bracket_eq_zero_of_ne, hz, lie_bracket_eq_zero_of_ne.compatible_pair_unique (sum_eq_zero_of_pairing_le_neg_sq ?_ ?_) the_104⟩
  · rw [hz, norm_map_1, norm_map_1, (norm_pairing_dist_of_sum_eq_zero e.adj_100).1]
  · rw [hz, norm_map_1, ← (norm_pairing_dist_of_sum_eq_zero e.adj_100).2.1]
    exact (Mri_100.ultraproduct_preserves_pairing _ _ _ (by rw [matrix_family_pairing_comm, matrix_family_pairing_comm V]; exact prod.le) (he.step_trichotomy hκ)).le

theorem filtration_pair_compatible_adjoint {e : weighted_atlas_transform.CoreHypotheses M} {e' : weighted_atlas_transform.CoreHypotheses N} (d : Fin_101.MeasurePreservingSubmoduleMap M N) (hR : e'.R = e.R) (hz : e'.z = d.adjoint_sub_eq_smul_imaginary_unit e.z)
    (hz' : e'.z' = d.adjoint_sub_eq_smul_imaginary_unit e.z') {S : M.Sub Unit} (hS : Mri_100.filtration_pair_compatible_1 e.z e.z' S)
    (hS' : Mri_100.filtration_pair_compatible_1 e'.z e'.z' (d.transfer_invariant_valuation_predicate Unit S)) {m : ℤ} (hm : m ∈ mem_adjoin_iff_exists_preimage e') :
    d.transfer_invariant_valuation_predicate Unit S ⊓ local_sq_error_cutoff_estimate e' m = d.transfer_invariant_valuation_predicate Unit (S ⊓ local_sq_error_cutoff_estimate e m) := by
  have le : ∀ m, d.transfer_invariant_valuation_predicate Unit (S ⊓ local_sq_error_cutoff_estimate e m) ≤ d.transfer_invariant_valuation_predicate Unit S ⊓ local_sq_error_cutoff_estimate e' m := fun m => by
    rw [local_sq_error_cutoff_estimate, local_sq_error_cutoff_estimate, hz, hz']
    exact ((d.transfer_invariant_valuation_predicate Unit).monotone.map_inf_le _ _).trans (inf_le_inf_left _ ((d.transfer_invariant_valuation_predicate Unit).monotone.map_inf_le _ _))
  have sum : ∑ m ∈ mem_adjoin_iff_exists_preimage e', val (d.transfer_invariant_valuation_predicate Unit (S ⊓ local_sq_error_cutoff_estimate e m)) = ∑ m ∈ mem_adjoin_iff_exists_preimage e', val (d.transfer_invariant_valuation_predicate Unit S ⊓ local_sq_error_cutoff_estimate e' m) := by
    rw [← valuation_cutoff_decomposition hS', mem_adjoin_iff_exists_preimage, hR]
    simp only [Fin_101.val_eq_ratio_multiplier, d.rank_transport_eq]
    exact (valuation_cutoff_decomposition hS).symm
  exact (Con_101.eq_of_le_of_val_ge (le m)
    ((Finset.sum_eq_sum_iff_of_le fun m _ => Con_101.val_mono (le m)).1 sum m hm).ge).symm

theorem weighted_permutation_bound {ι : Type} [Fintype ι] {e : weighted_atlas_transform.CoreHypotheses M} {x y : ι → M.F} {z : M.F}
    (hx : ∀ i, Mri_100.weighted_witt_matrix_condition e.z e.z' (x i)) (hy : ∀ i, Mri_100.weighted_witt_matrix_condition e.z e.z' (y i)) (hz : Mri_100.weighted_witt_matrix_condition e.z e.z' z)
    {σ : ℤ → ι → ι} (hσ : ∀ m, Function.Bijective (σ m))
    (h : ∀ i, ∀ m ∈ mem_adjoin_iff_exists_preimage e, ∀ t, (x i).step t ⊓ local_sq_error_cutoff_estimate e m = (y (σ m i)).step t ⊓ local_sq_error_cutoff_estimate e m) :
    ∑ i, matrix_family_bilinear_form (x i) z = ∑ i, matrix_family_bilinear_form (y i) z := by
  rw [Finset.sum_congr rfl fun i _ => Mri_100.integrable_and_pairing_eq_integral (x i) z,
    Finset.sum_congr rfl fun i _ => Mri_100.integrable_and_pairing_eq_integral (y i) z,
    ← integral_finsetSum _ fun i _ => Mri_100.integrable_centered_weighted_tail _ z,
    ← integral_finsetSum _ fun i _ => Mri_100.integrable_centered_weighted_tail _ z]
  congr 1
  ext t
  simp only [Finset.sum_sub_distrib, residual_pairing_cutoff_estimate (hx _ t) hz, residual_pairing_cutoff_estimate (hy _ t) hz]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [h _ m hm]
  exact (hσ m).sum_comp fun i => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((y i).step t ⊓ local_sq_error_cutoff_estimate e m)) z

private theorem exists_perm_of_card_eq {J : ℕ} (blo_104 : 0 < J) (m : ℤ) : ∃ σ : Fin J → Fin J, Function.Bijective σ ∧
    ∀ i : Fin J, Int.fract ((((i : ℕ) : ℝ) - m) / J) = ((σ i : ℕ) : ℝ) / J := by
  have hJ' : (0 : ℤ) < J := Nat.cast_pos.2 blo_104
  have nonneg : ∀ k : ℤ, 0 ≤ k % J := fun k => Int.emod_nonneg k hJ'.ne'
  refine ⟨fun i => ⟨(((i : ℕ) - m) % J).toNat, (Int.toNat_lt (nonneg _)).2 (Int.emod_lt_of_pos _ hJ')⟩,
    Finite.injective_iff_bijective.1 fun i i' h => Fin.ext ?_, fun i => ?_⟩
  · have e : (((i : ℕ) : ℤ) - m) % J = ((i' : ℕ) - m) % J := by
      have := congrArg (fun k : Fin J => ((k : ℕ) : ℤ)) h
      simpa only [Int.toNat_of_nonneg (nonneg _)] using this
    have e' := Int.ModEq.add_right m e
    rw [sub_add_cancel, sub_add_cancel] at e'
    exact Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 e') i.2 i'.2
  · rw [← Int.cast_natCast (R := ℝ) (Int.toNat _), Int.toNat_of_nonneg (nonneg _),
      ← Int.fract_div_intCast_eq_div_intCast_mod]
    push_cast
    rfl

variable [Infinite K] {p : ℕ} [Fact p.Prime] {Λ : ThresholdIndexedPath K} {α α' β β' : M.F}
theorem compatible_filtration_measure_transfer (hM : M.paired_integrals_eq_diagonal = 1) (H : CompatibleFiltrationPairs α α' β β') (hβ : Mri_100.compatible_ring_filtrations β' β) (ξ : TranscendentalParameter Λ M)
    (hξ : ∀ t, Mri_100.weighted_witt_matrix_condition (α ⊞₂ β) (α' ⊞₂ β') (ξ.exi_113 t)) (s : OnePoint K) (d : Fin_101.MeasurePreservingSubmoduleMap M N)
    (hd : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit (α ⊞₂ β)) (d.adjoint_sub_eq_smul_imaginary_unit (α' ⊞₂ β'))) (z : N.F)
    (hz : Mri_100.weighted_witt_matrix_condition (d.adjoint_sub_eq_smul_imaginary_unit (α ⊞₂ β)) (d.adjoint_sub_eq_smul_imaginary_unit (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ h_loc_3802 : ℕ, ∀ ϱ ≥ h_loc_3802, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (ξ.matrix_action_value j s (core_of_compatible_pair p hβ j θ ϱ))) z - ε ≤ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (ξ.matrix_action_value j s (core_of_compatible_pair p H.sum_eq_zero_1 j θ ϱ))) z := by
  have hn := matrix_norm_nonneg z
  obtain ⟨h_loc_3802, J, blo_104, main⟩ := exists_projective_approximation_threshold (p := p) hM H hβ ξ hξ s (show 0 < ε / (isi_100 z + 1) by positivity)
  refine ⟨h_loc_3802, fun ϱ h_loc_1054 j => ?_⟩
  obtain ⟨e, c, κ, R, hκ, he, hc, mab_100⟩ := main ϱ h_loc_1054 j
  obtain ⟨e', lie_bracket_eq_zero_of_ne, specialize_integer_variables, h_loc_5276⟩ := he.exists_ultraproduct_submodule_map hκ d hd
  have h_loc_11991 : ∀ t, Mri_100.weighted_witt_matrix_condition e.z e.z' (ξ.exi_113 t) := fun t => he.the_104 (hξ t)
  have dot_product_ad_eq := fun i => ξ.weighted_condition_matrix_action j s (c i) e.adj_100 h_loc_11991 (hc i).the_104.1 (hc i).the_104.2
  have mem_level_three_of_related := fun θ => ξ.weighted_condition_matrix_action j s (core_of_compatible_pair p H.sum_eq_zero_1 j θ ϱ) e.adj_100 h_loc_11991 (H.compatible_pair_weight_estimate he j θ ϱ).1
    (H.compatible_pair_weight_estimate he j θ ϱ).2
  have down : ∀ {x : M.F}, Mri_100.weighted_witt_matrix_condition e.z e.z' x → Mri_100.weighted_witt_matrix_condition e'.z e'.z' (d.adjoint_sub_eq_smul_imaginary_unit x) := fun hx => by
    have adj_100 := e'.adj_100
    rw [specialize_integer_variables, h_loc_5276] at adj_100 ⊢
    exact (transport_weighted_condition_and_pairings d adj_100 hx).1
  choose σ hσ fract using exists_perm_of_card_eq blo_104
  have perm : ∑ i, matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (ξ.matrix_action_value j s (c i))) z =
      ∑ i : Fin J, matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (ξ.matrix_action_value j s (core_of_compatible_pair p H.sum_eq_zero_1 j ((i : ℕ) / J) ϱ))) z := by
    refine weighted_permutation_bound (fun i => down (dot_product_ad_eq i)) (fun i => down (mem_level_three_of_related _)) (lie_bracket_eq_zero_of_ne.the_104 hz) hσ fun i m hm t => ?_
    have hR := lie_bracket_eq_zero_of_ne.range.trans he.range.symm
    refine (filtration_pair_compatible_adjoint d hR specialize_integer_variables h_loc_5276 (dot_product_ad_eq i t) (down (dot_product_ad_eq i) t) hm).trans
      (Eq.trans ?_ (filtration_pair_compatible_adjoint d hR specialize_integer_variables h_loc_5276 (mem_level_three_of_related _ t) (down (mem_level_three_of_related _) t) hm).symm)
    rw [weighted_matrix_comparison j s ξ h_loc_11991 (hc i).the_104 (H.compatible_pair_weight_estimate he j _ ϱ) ((hc i).eq m), fract]
  have term : ∀ i : Fin J, matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (ξ.matrix_action_value j s (core_of_compatible_pair p hβ j ((i : ℕ) / J) ϱ))) z - matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (ξ.matrix_action_value j s (c i))) z ≤
      isi_100 z * dist (ξ.matrix_action_value j s (c i)) (ξ.matrix_action_value j s (core_of_compatible_pair p hβ j ((i : ℕ) / J) ϱ)) := fun i => by
    rw [matrix_family_pairing_comm _ z, matrix_family_pairing_comm _ z, dist_comm]
    refine (pairing_sub_le_dist_mul_norm _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hn)
    simpa using (adjoint_nonexpansive d).dist_le_mul _ _
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => term i
  rw [Finset.sum_sub_distrib, perm, ← Finset.mul_sum] at sum
  have small : isi_100 z * (J * (ε / (isi_100 z + 1))) ≤ J * ε := by
    rw [mul_left_comm, ← mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) ⟨⟨0, blo_104⟩, Finset.mem_univ _⟩
    (f := fun i : Fin J => matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (ξ.matrix_action_value j s (core_of_compatible_pair p hβ j ((i : ℕ) / J) ϱ))) z - ε)
    (g := fun i : Fin J => matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (ξ.matrix_action_value j s (core_of_compatible_pair p H.sum_eq_zero_1 j ((i : ℕ) / J) ϱ))) z) (by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left mab_100 hn])
  exact ⟨_, ⟨by positivity, (div_lt_one (Nat.cast_pos.2 blo_104)).2 (Nat.cast_lt.2 i.2)⟩, hi⟩

end Ari_102.PrimeLocalAnalysis
