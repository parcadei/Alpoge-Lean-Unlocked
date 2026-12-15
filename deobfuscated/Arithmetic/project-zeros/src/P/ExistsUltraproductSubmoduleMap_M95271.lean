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
theorem WeightedTransformCompatibility.exists_ultraproduct_submodule_map {V V' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {e : weighted_atlas_transform.CoreHypotheses M}
    (he : WeightedTransformCompatibility V V' κ θ R e) (hκ : κ ≠ 0) (d : Fin_101.MeasurePreservingSubmoduleMap M N)
    (hd : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit V) (d.adjoint_sub_eq_smul_imaginary_unit V')) : ∃ e' : weighted_atlas_transform.CoreHypotheses N, WeightedTransformCompatibility (d.adjoint_sub_eq_smul_imaginary_unit V) (d.adjoint_sub_eq_smul_imaginary_unit V') κ θ R e' ∧
      e'.z = d.adjoint_sub_eq_smul_imaginary_unit e.z ∧ e'.z' = d.adjoint_sub_eq_smul_imaginary_unit e.z' := by
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := exists_compatible_weighted_transform hd hκ θ R
  have hz : e'.z = d.adjoint_sub_eq_smul_imaginary_unit e.z := by rw [lie_bracket_eq_zero_of_ne.z, he.z]; exact (ultraproduct_order_transfer_scalar_action _ _ _ R κ θ V).symm
  have exists_unimodular_congr_lower_bound_of_diag := transport_weighted_condition_and_pairings d hd he.local_derivation_defect_le.2
  have hip : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit e.z) (d.adjoint_sub_eq_smul_imaginary_unit e.z') = matrix_family_bilinear_form e.z e.z' :=
    Mri_100.ultraproduct_preserves_pairing _ _ _ (by rw [matrix_family_pairing_comm]; exact (exists_unimodular_congr_lower_bound_of_diag.2.1.trans (matrix_family_pairing_comm _ _)).le)
      (he.step_trichotomy hκ)
  have adj_100 : Mri_100.compatible_ring_filtrations e'.z (d.adjoint_sub_eq_smul_imaginary_unit e.z') := by
    rw [hz]; exact (d.shadow_map_add_pair hip).symm.trans ((congrArg d.adjoint_sub_eq_smul_imaginary_unit e.adj_100).trans d.adjoint_difference_zero)
  exact ⟨e', lie_bracket_eq_zero_of_ne, hz, lie_bracket_eq_zero_of_ne.compatible_pair_unique adj_100 exists_unimodular_congr_lower_bound_of_diag.1⟩
theorem filtration_pair_compatible_adjoint {e : weighted_atlas_transform.CoreHypotheses M} {e' : weighted_atlas_transform.CoreHypotheses N} (d : Fin_101.MeasurePreservingSubmoduleMap M N) (hR : e'.R = e.R)
    (hz : e'.z = d.adjoint_sub_eq_smul_imaginary_unit e.z) (hz' : e'.z' = d.adjoint_sub_eq_smul_imaginary_unit e.z') {S : M.Sub Unit}
    (hS : Mri_100.filtration_pair_compatible_1 e.z e.z' S)
    (hS' : Mri_100.filtration_pair_compatible_1 e'.z e'.z' (d.transfer_invariant_valuation_predicate Unit S)) {m : ℤ} (hm : m ∈ mem_adjoin_iff_exists_preimage e') :
    d.transfer_invariant_valuation_predicate Unit S ⊓ local_sq_error_cutoff_estimate e' m = d.transfer_invariant_valuation_predicate Unit (S ⊓ local_sq_error_cutoff_estimate e m) := by
  have g := (d.transfer_invariant_valuation_predicate Unit).mono
  have le : ∀ m, d.transfer_invariant_valuation_predicate Unit (S ⊓ local_sq_error_cutoff_estimate e m) ≤ d.transfer_invariant_valuation_predicate Unit S ⊓ local_sq_error_cutoff_estimate e' m := fun m => by
    unfold local_sq_error_cutoff_estimate; rw [hz, hz']
    exact le_inf (g inf_le_left)
      (le_inf (g (inf_le_right.trans inf_le_left)) (g (inf_le_right.trans inf_le_right)))
  have hr : mem_adjoin_iff_exists_preimage e' = mem_adjoin_iff_exists_preimage e := by rw [mem_adjoin_iff_exists_preimage, mem_adjoin_iff_exists_preimage, hR]
  have sum : ∑ m ∈ mem_adjoin_iff_exists_preimage e, val (d.transfer_invariant_valuation_predicate Unit (S ⊓ local_sq_error_cutoff_estimate e m)) =
      ∑ m ∈ mem_adjoin_iff_exists_preimage e, val (d.transfer_invariant_valuation_predicate Unit S ⊓ local_sq_error_cutoff_estimate e' m) := by
    rw [← hr, ← valuation_cutoff_decomposition hS', hr, show val (d.transfer_invariant_valuation_predicate Unit S) = val S from d.rank_transport_eq Unit S,
      valuation_cutoff_decomposition hS]
    exact Finset.sum_congr rfl fun m _ => d.rank_transport_eq Unit _
  exact (Con_101.eq_of_le_of_val_ge (le m)
    ((Finset.sum_eq_sum_iff_of_le fun m _ => Con_101.val_mono (le m)).1 sum m (hr ▸ hm)).ge).symm
theorem weighted_permutation_bound {ι : Type} [Fintype ι] {e : weighted_atlas_transform.CoreHypotheses M} {x y : ι → M.F} {z : M.F}
    (hx : ∀ i, Mri_100.weighted_witt_matrix_condition e.z e.z' (x i)) (hy : ∀ i, Mri_100.weighted_witt_matrix_condition e.z e.z' (y i))
    (hz : Mri_100.weighted_witt_matrix_condition e.z e.z' z) {σ : ℤ → ι → ι} (hσ : ∀ m, Function.Bijective (σ m))
    (h : ∀ i, ∀ m ∈ mem_adjoin_iff_exists_preimage e, ∀ t, (x i).step t ⊓ local_sq_error_cutoff_estimate e m = (y (σ m i)).step t ⊓ local_sq_error_cutoff_estimate e m) :
    ∑ i, matrix_family_bilinear_form (x i) z = ∑ i, matrix_family_bilinear_form (y i) z := by
  have step : ∀ a, ∑ i, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((x i).step a)) z = ∑ i, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((y i).step a)) z :=
    fun a => by
    simp only [residual_pairing_cutoff_estimate (hx _ a) hz, residual_pairing_cutoff_estimate (hy _ a) hz]
    refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun m hm => ?_).trans Finset.sum_comm)
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      ((Equiv.ofBijective _ (hσ m)).sum_comp fun i => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((y i).step a ⊓ local_sq_error_cutoff_estimate e m)) z)
    rw [h i m hm a, Equiv.ofBijective_apply]
  simp only [Mri_100.integrable_and_pairing_eq_integral (x _), Mri_100.integrable_and_pairing_eq_integral (y _)]
  rw [← integral_finsetSum _ fun i _ => Mri_100.integrable_centered_weighted_tail _ _,
    ← integral_finsetSum _ fun i _ => Mri_100.integrable_centered_weighted_tail _ _]
  congr 1
  ext a
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, step]
private theorem exists_perm_of_card_eq {J : ℕ} (blo_104 : 0 < J) (m : ℤ) :
    ∃ σ : Fin J → Fin J, Function.Bijective σ ∧
    ∀ i : Fin J, Int.fract ((((i : ℕ) : ℝ) - m) / J) = ((σ i : ℕ) : ℝ) / J := by
  have hJ' : (0 : ℤ) < J := by exact_mod_cast blo_104
  have r : ∀ i : Fin J, 0 ≤ (((i : ℕ) : ℤ) - m) % J ∧ (((i : ℕ) : ℤ) - m) % J < J :=
    fun i => ⟨Int.emod_nonneg _ hJ'.ne', Int.emod_lt_of_pos _ hJ'⟩
  refine ⟨fun i => ⟨((((i : ℕ) : ℤ) - m) % J).toNat, by have := r i; omega⟩,
    Finite.injective_iff_bijective.1 fun i i' e => Fin.ext ?_, fun i => ?_⟩
  · have e' : Int.ModEq J (((i : ℕ) : ℤ) - m) (((i' : ℕ) : ℤ) - m) := by
      simp only [Fin.ext_iff] at e
      rw [Int.ModEq, ← Int.toNat_of_nonneg (r i).1, ← Int.toNat_of_nonneg (r i').1, e]
    have := e'.add_right m
    rw [sub_add_cancel, sub_add_cancel, Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at this
    exact_mod_cast this
  · rw [show ((i : ℕ) : ℝ) - m = ((((i : ℕ) : ℤ) - m : ℤ) : ℝ) by push_cast; ring,
      Int.fract_div_intCast_eq_div_intCast_mod]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg (r i).1).symm
variable [Infinite K] {p : ℕ} [Fact p.Prime] {Λ : ThresholdIndexedPath K} {α α' β β' : M.F}
theorem compatible_filtration_measure_transfer (hM : M.paired_integrals_eq_diagonal = 1) (H : CompatibleFiltrationPairs α α' β β') (hβ : Mri_100.compatible_ring_filtrations β' β)
    (ξ : TranscendentalParameter Λ M) (hξ : ∀ t, Mri_100.weighted_witt_matrix_condition (α ⊞₂ β) (α' ⊞₂ β') (ξ.exi_113 t)) (s : OnePoint K)
    (d : Fin_101.MeasurePreservingSubmoduleMap M N) (hd : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit (α ⊞₂ β)) (d.adjoint_sub_eq_smul_imaginary_unit (α' ⊞₂ β'))) (z : N.F)
    (hz : Mri_100.weighted_witt_matrix_condition (d.adjoint_sub_eq_smul_imaginary_unit (α ⊞₂ β)) (d.adjoint_sub_eq_smul_imaginary_unit (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ h_loc_3802 : ℕ, ∀ ϱ ≥ h_loc_3802, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (ξ.matrix_action_value j s (core_of_compatible_pair p hβ j θ ϱ))) z - ε ≤
        matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (ξ.matrix_action_value j s (core_of_compatible_pair p H.sum_eq_zero_1 j θ ϱ))) z := by
  have n0 := matrix_norm_nonneg z
  obtain ⟨h_loc_3802, J, blo_104, mab_100⟩ := exists_projective_approximation_threshold (p := p) hM H hβ ξ hξ s (ε := ε / (isi_100 z + 1))
    (div_pos hε (by linarith))
  refine ⟨h_loc_3802, fun ϱ h_loc_1054 j => ?_⟩
  obtain ⟨e, c, κ, R, hκ, he, exists_iterate_close_to_constant, hsum⟩ := mab_100 ϱ h_loc_1054 j
  obtain ⟨e', lie_bracket_eq_zero_of_ne, hz₁, hz₂⟩ := he.exists_ultraproduct_submodule_map hκ d hd
  have ke : ∀ {X}, Mri_100.weighted_witt_matrix_condition e.z e.z' X → Mri_100.weighted_witt_matrix_condition e'.z e'.z' (d.adjoint_sub_eq_smul_imaginary_unit X) := fun hX => by
    rw [hz₁, hz₂]; exact (transport_weighted_condition_and_pairings d (hz₁ ▸ hz₂ ▸ e'.adj_100) hX).1
  have h_loc_22751 : ∀ t, Mri_100.weighted_witt_matrix_condition e.z e.z' (ξ.exi_113 t) := fun t => he.the_104 (hξ t)
  have h_loc_18274 := fun τ => H.compatible_pair_weight_estimate (p := p) he j τ ϱ
  have group_preserves_bilinear_form := fun {c : weighted_atlas_transform.CoreHypotheses M} (hc : Mri_100.weighted_witt_matrix_condition e.z e.z' c.z ∧ Mri_100.weighted_witt_matrix_condition e.z e.z' c.z') =>
    ξ.weighted_condition_matrix_action j s c e.adj_100 h_loc_22751 hc.1 hc.2
  choose σ hσ hfr using exists_perm_of_card_eq blo_104
  have perm := weighted_permutation_bound (x := fun i => d.adjoint_sub_eq_smul_imaginary_unit (ξ.matrix_action_value j s (c i)))
    (y := fun k : Fin J => d.adjoint_sub_eq_smul_imaginary_unit (ξ.matrix_action_value j s (core_of_compatible_pair p H.sum_eq_zero_1 j ((k : ℕ) / J) ϱ)))
    (fun i => ke (group_preserves_bilinear_form (exists_iterate_close_to_constant i).the_104)) (fun k => ke (group_preserves_bilinear_form (h_loc_18274 _))) (lie_bracket_eq_zero_of_ne.the_104 hz) hσ fun i m hm t => by
      have gp := fun {c : weighted_atlas_transform.CoreHypotheses M} hc => filtration_pair_compatible_adjoint d (lie_bracket_eq_zero_of_ne.range.trans he.range.symm) hz₁ hz₂
        (group_preserves_bilinear_form (c := c) hc t) (ke (group_preserves_bilinear_form hc) t) hm
      rw [Fin_101.MeasurePreservingSubmoduleMap.step_eq_1, Fin_101.MeasurePreservingSubmoduleMap.step_eq_1, gp (exists_iterate_close_to_constant i).the_104, gp (h_loc_18274 _),
        weighted_matrix_comparison j s ξ h_loc_22751 (exists_iterate_close_to_constant i).the_104 (h_loc_18274 _)
          (fun t => by simpa only [hfr m i] using (exists_iterate_close_to_constant i).eq m t) t]
  have bound : ∀ x y, matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) z ≤ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit y) z + isi_100 z * dist y x := fun x y => by
    have := d.action_map_lipschitz.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at this
    rw [matrix_family_pairing_comm, matrix_family_pairing_comm (d.adjoint_sub_eq_smul_imaginary_unit y)]
    nlinarith [pairing_sub_le_dist_mul_norm z (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y), dist_comm x y]
  have q : isi_100 z * (J * (ε / (isi_100 z + 1))) ≤ J * ε := by
    rw [mul_left_comm, ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith)).2 (by nlinarith)) (by positivity)
  by_contra! hn
  have lt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, blo_104⟩, Finset.mem_univ _⟩ fun (i : Fin J) _ =>
    hn ((i : ℕ) / J) ⟨by positivity, (div_lt_one (by exact_mod_cast blo_104)).2 (by exact_mod_cast i.2)⟩
  have hs := Finset.sum_le_sum fun (i : Fin J) (_ : i ∈ Finset.univ) =>
    bound (ξ.matrix_action_value j s (core_of_compatible_pair p hβ j ((i : ℕ) / J) ϱ)) (ξ.matrix_action_value j s (c i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, perm] at hs
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at lt
  linarith [mul_le_mul_of_nonneg_left hsum n0]
end Ari_102.PrimeLocalAnalysis
