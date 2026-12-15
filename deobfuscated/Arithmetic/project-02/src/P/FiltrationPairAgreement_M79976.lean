module

public import P.ThetaCompatibilityOfEvenLevel_M96696

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
open weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} {A B : M.Sub Unit}

structure FiltrationPairAgreement (A : M.Sub Unit) (c c' : weighted_atlas_transform.CoreHypotheses M) : Prop where
  the_104 : Mri_100.filtration_pair_compatible_1 c.z c.z' A
  filtration_compatibility : Mri_100.filtration_pair_compatible_1 c'.z c'.z' A
  z : ∀ t, c.z.step t ⊓ A = c'.z.step t ⊓ A
  z' : ∀ t, c.z'.step t ⊓ A = c'.z'.step t ⊓ A

namespace FiltrationPairAgreement
variable {c c' : weighted_atlas_transform.CoreHypotheses M} (h : FiltrationPairAgreement A c c')
include h
theorem symm : FiltrationPairAgreement A c' c := ⟨h.filtration_compatibility, h.the_104, fun t => (h.z t).symm, fun t => (h.z' t).symm⟩

theorem smul {n : ℕ} (hn : n ≠ 0) : FiltrationPairAgreement A (c.smul n) (c'.smul n) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨h.the_104.smul _, h.filtration_compatibility.smul _, fun t => ?_, fun t => ?_⟩ <;> simp only [weighted_atlas_transform.CoreHypotheses.smul, Mri_100.smul_step_bounds hn']
  exacts [h.z _, h.z' _]

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {𝔟 : SaturatedSiegelFamilyData M} (h_loc_701 : 𝔟 ≤ SaturatedSiegelFamilyData.const A)
include hg h_loc_701
private theorem valuation_inf_eq (R j : ℕ) : 𝔟.one_le_valuation_of_integral_ratios g c.z R j ⊓ A = 𝔟.one_le_valuation_of_integral_ratios g c'.z R j ⊓ A := by
  have exists_glued_residue_data : 𝔟.exists_glued_residue_data g (2 * R + 1) ≤ deriv_eq_sum_of_weighted_sum fun _ => A := (SaturatedSiegelFamilyData.glued_residue_data_le h_loc_701 g _).trans_eq (SaturatedSiegelFamilyData.glue_const A hg _)
  have exists_kernel_vector_or_bounded_multiplier : ∀ (z : M.F) (a : Fin (2 * R + 1) → ℝ), 𝔟.exists_glued_residue_data g (2 * R + 1) ⊓ deriv_eq_sum_of_weighted_sum (fun i => z.step (a i)) =
      𝔟.exists_glued_residue_data g (2 * R + 1) ⊓ deriv_eq_sum_of_weighted_sum fun i => z.step (a i) ⊓ A := fun z a => by
    rw [← weighted_sum_inf, ← inf_assoc, eq_comm, inf_eq_left]
    exact inf_le_left.trans exists_glued_residue_data
  have lead : ∀ X : M.Sub (Fin (2 * R + 1)), (𝔟.exists_glued_residue_data g (2 * R + 1) ⊓ X).map (exists_geometric_bound_of_generators K _ j) ≤ A := fun X => by
    rintro _ ⟨x, hx, rfl⟩
    have : arithmeticAction_1 M.W (exists_geometric_bound_of_generators K _ j) x = ∑ i, exists_geometric_bound_of_generators K _ j () i • fun _ : Unit => x i := by
      funext u
      simp [binary_map_apply_eq_sum]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((mem_coordinate_product_iff _ x).1 (exists_glued_residue_data hx.1) i)
  rw [SaturatedSiegelFamilyData.one_le_valuation_of_integral_ratios, SaturatedSiegelFamilyData.one_le_valuation_of_integral_ratios, sup_inf_assoc_of_le _ (lead _), sup_inf_assoc_of_le _ (lead _), exists_kernel_vector_or_bounded_multiplier c.z, exists_kernel_vector_or_bounded_multiplier c'.z]
  simp only [h.z]

private theorem matrix_action_le_of_equal_radius (hR : c.R = c'.R) : 𝔟.matrix_action_value g c ≤ 𝔟.matrix_action_value g c' := by
  have le : 𝔟.matrix_action_value g c ≤ A :=
    (SaturatedSiegelFamilyData.matrix_action_value_le c h_loc_701).trans_eq ((SaturatedSiegelFamilyData.constant_model_value_of_det_ne_zero hg c A).trans (c.compatible_submodule_fixed h.the_104))
  refine iSup_le fun j => le_iSup_of_le (j.cast (by rw [hR])) ?_
  have le' : 𝔟.one_le_valuation_of_integral_ratios g c.z c.R j ⊓ c.z'.step (j - c.R) ≤ A :=
    (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.one_le_valuation_of_integral_ratios g c.z c.R j ⊓ c.z'.step (j - c.R)) j).trans le
  rw [← inf_eq_left.2 le', inf_inf_distrib_right, h.valuation_inf_eq hg h_loc_701, h.z', ← inf_inf_distrib_right, Fin.val_cast,
    ← hR]
  exact inf_le_left

theorem matrix_action_value_eq : 𝔟.matrix_action_value g c = 𝔟.matrix_action_value g c' := by
  let wide : weighted_atlas_transform.CoreHypotheses M → ℕ → weighted_atlas_transform.CoreHypotheses M := fun c n => ⟨c.z, c.z', c.R + n, c.adj_100, c.int.mono (Nat.le_add_right _ _)⟩
  have e : ∀ c n, 𝔟.matrix_action_value g (wide c n) = 𝔟.matrix_action_value g c := fun c n =>
    SaturatedSiegelFamilyData.matrix_action_shift_invariant hg 𝔟 c hg (a := 1) (one_smul _ _).symm _ 0 (by simp [wide]) (by simp [wide])
  have H : FiltrationPairAgreement A (wide c c'.R) (wide c' c.R) := ⟨h.the_104, h.filtration_compatibility, h.z, h.z'⟩
  rw [← e c c'.R, ← e c' c.R]
  exact le_antisymm (H.matrix_action_le_of_equal_radius hg h_loc_701 (add_comm _ _)) (H.symm.matrix_action_le_of_equal_radius hg h_loc_701 (add_comm _ _))
end FiltrationPairAgreement

private theorem interpolation_bound_of_height (s : OnePoint K) : (projective_point_matrix s).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero

variable [Infinite K] {Λ : ThresholdIndexedPath K} (j : ℕ) (s : OnePoint K)

private theorem exists_generator_approximation (x : IterateGrowthBounds Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ i 𝔟 h, Con_101.is_term_conditional_prod x (IterateGrowthBounds.gen Λ (j + i) 𝔟 h) ≤ ε := by
  obtain ⟨f, 𝔟, h, mab_100⟩ := x.2 ε hε
  have up : ∀ k, ∃ h_loc_9128 h', IterateGrowthBounds.gen Λ (k + f) h_loc_9128 h' = IterateGrowthBounds.gen Λ f 𝔟 h := fun k => by
    induction k with
    | zero => exact ⟨𝔟, h, by rw [zero_add]⟩
    | succ k ih =>
      obtain ⟨h_loc_9128, h', e⟩ := ih
      exact ⟨h_loc_9128.pull Λ, _, by rw [add_right_comm, IterateGrowthBounds.gen_pull_succ _ h', e]⟩
  obtain ⟨h_loc_9128, h', e⟩ := up j
  exact ⟨f, h_loc_9128, h', e ▸ (IterateGrowthBounds.product_bound_iff _ _ ε).2 mab_100⟩

private theorem specialization_eq_const_model (A : M.Sub Unit) (f : ℕ) : IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A = IterateGrowthBounds.gen Λ f (.const A) (SaturatedSiegelFamilyData.const_condition_and_bound A).1 :=
  IterateGrowthBounds.ext fun _ => (SaturatedSiegelFamilyData.const_fiber A _).symm

private theorem recover_algebraic_relation {c : weighted_atlas_transform.CoreHypotheses M} (h : Mri_100.filtration_pair_compatible_1 c.z c.z' A) : IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c (IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A) = A := by
  rw [specialization_eq_const_model A (j + 0), IterateGrowthBounds.projective_value_specialization, SaturatedSiegelFamilyData.constant_model_value_of_det_ne_zero (interpolation_bound_of_height _)]
  exact (c.smul (Λ.q ^ 0)).compatible_submodule_fixed (h.smul ((Λ.q ^ 0 : ℕ) : ℝ≥0))

theorem FiltrationPairAgreement.iterate_eq_of_filtration_agreement {c c' : weighted_atlas_transform.CoreHypotheses M} (h : FiltrationPairAgreement A c c') {y : IterateGrowthBounds Λ M} (hy : y ≤ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A) :
    IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c y = IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c' y := by
  refine Con_101.eq_of_rel_add_rel_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (Con_101.controlled_product_nonneg_1 _ _))
  obtain ⟨i, 𝔟, fin, mab_100⟩ := exists_generator_approximation j y (half_pos hε)
  have valuation_aeval_lt_one_iff_specialize : Con_101.is_term_conditional_prod y (IterateGrowthBounds.gen Λ (j + i) _ (fin.log_quadratic_bound (SaturatedSiegelFamilyData.const_condition_and_bound A).1)) ≤ ε / 2 := by
    rw [IterateGrowthBounds.gen_eq_inf _ fin (SaturatedSiegelFamilyData.const_condition_and_bound A).1, ← specialization_eq_const_model, ← inf_eq_left.2 hy]
    exact (Con_101.controlled_product_inf_le_1 _ _ _).trans mab_100
  have exists_eval_growth_lipschitz : ∀ c : weighted_atlas_transform.CoreHypotheses M, Con_101.is_term_conditional_prod (IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c y)
      (IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c (IterateGrowthBounds.gen Λ (j + i) _ (fin.log_quadratic_bound (SaturatedSiegelFamilyData.const_condition_and_bound A).1))) ≤ ε / 2 := fun c =>
    (Con_101.controlled_product_le_of_monotone_val_preserving (IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c).monotone (IterateGrowthBounds.val_iterate_eq j s c) _ _).trans valuation_aeval_lt_one_iff_specialize
  have h₁ := exists_eval_growth_lipschitz c
  have h₂ := exists_eval_growth_lipschitz c'
  rw [IterateGrowthBounds.projective_value_specialization] at h₁ h₂
  rw [(h.smul (pow_ne_zero i Λ.q_pos.ne')).matrix_action_value_eq (interpolation_bound_of_height _) fun _ => inf_le_right] at h₁
  rw [Con_101.controlled_product_with_indicator_comm] at h₂
  linarith [Con_101.symm_rel_triangle (IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c y) _ (IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c' y) |>.trans (add_le_add h₁ h₂)]

theorem iterate_inf_eq_of_agreement {c : weighted_atlas_transform.CoreHypotheses M} (hAB : A ⊓ B = ⊥) (hA : Mri_100.filtration_pair_compatible_1 c.z c.z' A) (hB : Mri_100.filtration_pair_compatible_1 c.z c.z' B)
    {x : IterateGrowthBounds Λ M} (hx : ∀ t, x.1 t = (x.1 t ⊓ A) ⊔ (x.1 t ⊓ B)) :
    IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c x ⊓ A = IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A) := by
  have add : ∀ {S T : M.Sub Unit}, S ≤ A → T ≤ B → val (S ⊔ T) = val S + val T := fun {S T} hS hT => by
    rw [← Con_101.sym_101, le_bot_iff.1 ((inf_le_inf hS hT).trans hAB.le), CompleteValuedLattice.val_bot, add_zero]
  have sum : val x = val (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A) + val (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ B) := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (((IterateGrowthBounds.tendsto_inf_1 x (IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A)).add (IterateGrowthBounds.tendsto_inf_1 x (IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ B))).congr fun t => ?_)
    rw [← IterateGrowthBounds.eval_aeval_eq t x, hx t, add inf_le_right inf_le_right, ← hx t]
    rfl
  have le : ∀ {A : M.Sub Unit}, Mri_100.filtration_pair_compatible_1 c.z c.z' A → IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A) ≤ A := fun hA =>
    ((IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c).monotone inf_le_right).trans_eq (recover_algebraic_relation j s hA)
  have split : IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A) ⊔ IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ B) = IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c x :=
    Con_101.eq_of_le_of_val_ge
      (sup_le ((IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c).monotone inf_le_left) ((IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c).monotone inf_le_left))
      (by rw [add (le hA) (le hB), IterateGrowthBounds.val_iterate_eq, IterateGrowthBounds.val_iterate_eq, IterateGrowthBounds.val_iterate_eq, sum])
  rw [← split, sup_inf_assoc_of_le _ (le hA), le_bot_iff.1 ((inf_le_inf_right A (le hB)).trans_eq
    ((inf_comm _ _).trans hAB)), sup_bot_eq]

theorem weighted_matrix_comparison {e c c' : weighted_atlas_transform.CoreHypotheses M} (ξ : TranscendentalParameter Λ M) (hξ : ∀ t, Mri_100.weighted_witt_matrix_condition e.z e.z' (ξ.exi_113 t))
    (hc : Mri_100.weighted_witt_matrix_condition e.z e.z' c.z ∧ Mri_100.weighted_witt_matrix_condition e.z e.z' c.z') (hc' : Mri_100.weighted_witt_matrix_condition e.z e.z' c'.z ∧ Mri_100.weighted_witt_matrix_condition e.z e.z' c'.z')
    {m : ℤ} (h : ∀ t, c.z.step t ⊓ local_sq_error_cutoff_estimate e m = c'.z.step t ⊓ local_sq_error_cutoff_estimate e m ∧
      c.z'.step t ⊓ local_sq_error_cutoff_estimate e m = c'.z'.step t ⊓ local_sq_error_cutoff_estimate e m) (t : ℝ) :
    (ξ.matrix_action_value j s c).step t ⊓ local_sq_error_cutoff_estimate e m = (ξ.matrix_action_value j s c').step t ⊓ local_sq_error_cutoff_estimate e m := by
  have k := c.adj_100.weighted_matrix_conditions_1 e.adj_100 hc.1 hc.2
  have k' := c'.adj_100.weighted_matrix_conditions_1 e.adj_100 hc'.1 hc'.2
  have H : FiltrationPairAgreement (local_sq_error_cutoff_estimate e m) c c' :=
    ⟨cutoff_pair_compatible c.adj_100 k.1 k.2 m, cutoff_pair_compatible c'.adj_100 k'.1 k'.2 m, fun t => (h t).1, fun t => (h t).2⟩
  have split : ∀ u, (ξ.step t).1 u = ((ξ.step t).1 u ⊓ local_sq_error_cutoff_estimate e m) ⊔ ((ξ.step t).1 u ⊓ com_108 e m) := fun u =>
    submodule_eq_sup_cutoff_parts (hξ u t) m
  exact (iterate_inf_eq_of_agreement j s (cutoff_inf_comap_eq_bot e m) H.the_104 (filtration_pair_compatible_comap c.adj_100 k.1 k.2 m) split).trans
    ((H.iterate_eq_of_filtration_agreement j s inf_le_right).trans
      (iterate_inf_eq_of_agreement j s (cutoff_inf_comap_eq_bot e m) H.filtration_compatibility (filtration_pair_compatible_comap c'.adj_100 k'.1 k'.2 m) split).symm)

theorem cutoff_filtration_comparison {e c c' : weighted_atlas_transform.CoreHypotheses M} {cs : ℤ → weighted_atlas_transform.CoreHypotheses M} {k : ℤ → ℤ} (hc : CutoffFiltrationCompatibility e c cs)
    (hc' : CutoffFiltrationCompatibility e c' fun m => shift_core_hypotheses (cs m) (k m)) (ξ : TranscendentalParameter Λ M) (hξ : ∀ t, Mri_100.weighted_witt_matrix_condition e.z e.z' (ξ.exi_113 t))
    (hk : ∀ m, Mri_100.weighted_witt_matrix_condition e.z e.z' (cs m).z ∧ Mri_100.weighted_witt_matrix_condition e.z e.z' (cs m).z') : ξ.matrix_action_value j s c' = ξ.matrix_action_value j s c := by
  refine Mri_100.ext (funext fun t => eq_of_inf_cutoffs_eq (ξ.weighted_condition_matrix_action j s c' e.adj_100 hξ hc'.the_104.1 hc'.the_104.2 t)
    (ξ.weighted_condition_matrix_action j s c e.adj_100 hξ hc.the_104.1 hc.the_104.2 t) fun m _ => ?_)
  rw [weighted_matrix_comparison j s ξ hξ hc'.the_104 (cutoff_matrix_conditions (hk m) _) (hc'.eq m),
    weighted_matrix_comparison j s ξ hξ hc.the_104 (hk m) (hc.eq m), ξ.matrix_action_shift_invariant j s (cs m) _ (k m) rfl rfl]

end Ari_102.PrimeLocalAnalysis
